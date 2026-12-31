"""Check a reviewed manuscript-to-declaration index. This does not infer mathematical implications."""
import argparse
import csv
import hashlib
import json
import re
import shutil
import subprocess
from collections import Counter
from pathlib import Path


def records(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inventory_digest(rows):
    keys = ("name", "kind", "file", "line", "visibility", "transitive_axioms")
    return digest(sorted([r[k] for k in keys] for r in rows))


def mapping_digest(claims, numbered, occurrences):
    # Freeze the reviewed associations, including the actual claims, scope and exceptions.
    return digest([claims, numbered, occurrences])


def int_set(spans):
    result = set()
    for token in spans.split(","):
        if token:
            a, _, b = token.partition("-")
            require(0 < int(a) <= int(b or a), f"Invalid range {token}")
            result.update(range(int(a), int(b or a) + 1))
    return result


def opening_pages(pdf):
    text = subprocess.check_output(["pdfinfo", "-dests", str(pdf)], encoding="utf-8")
    hits = re.findall(r'^\s*(\d+)\s+\[.*?\]\s+"((?:lemma|theorem|proposition|corollary)\.\d+\.\d+)"',
                      text, flags=re.MULTILINE)
    pages = {dest: int(page) for page, dest in hits}
    require(len(hits) == len(pages), "Repeated numbered PDF destination")
    return pages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", type=Path)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("compiled_declarations", type=Path,
                        help="declarations.csv produced by the pinned verifier")
    parser.add_argument("--records", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    directory = args.records
    revision = json.loads((directory / "coverage-revision.json").read_text(encoding="utf-8"))
    require(sha(args.tex) == revision["tex_sha256"], "TeX digest mismatch")
    require(sha(args.pdf) == revision["pdf_sha256"], "PDF digest mismatch")
    lines = args.tex.read_text(encoding="utf-8").splitlines()
    claims = records(directory / "claims.csv")
    occurrences = records(directory / "occurrences.csv")
    exceptions = records(directory / "exceptions.csv")
    numbered = records(directory / "numbered-results.csv")
    inventory = records(args.compiled_declarations)
    declared = {r["name"]: r for r in inventory}
    require(len(declared) == len(inventory), "Duplicate declaration")
    require(inventory_digest(inventory) == revision["declaration_inventory_sha256"],
            "Declaration inventory differs from reviewed build")
    groups = {r["id"]: r for r in claims}
    require(len(groups) == len(claims) == revision["total_groups"], "Claim count or duplicate ID")
    cited_names = set()
    for row in claims:
        names = row["current_Lean_declarations"].split()
        key = row["id"]
        require(names or row["current_status"] not in {"PROVED", "PARTIAL"}, f"No evidence for {key}")
        missing = set(names) - declared.keys()
        require(not missing, f"Missing checked declarations in {key}: {sorted(missing)}")
        require(all(declared[n]["visibility"] == "public" for n in names), f"Private reference in {key}")
        require({declared[n]["file"] for n in names} == set(row["modules"].split()),
                f"Declaration modules differ for {key}")
        cited_names.update(names)
    require(len(cited_names) == revision["scoped_declarations_used"], "Referenced name count")
    require(len({declared[n]["file"] for n in cited_names}) == revision["source_modules_used"],
            "Referenced module count")
    require(set(groups) == {r["id"] for r in records(directory / "historical-claims.csv")},
            "Historical ID inventory differs")
    expected = [row for row in claims if row["current_status"] in ("PARTIAL", "OPEN")]
    require(exceptions == expected and all(r["specific_remaining_obligation"].strip() for r in expected),
            "Exception ledger differs from open or partial claims")
    require(dict(Counter(r["current_status"] for r in claims)) == revision["current_status_counts"],
            "Claim status counts differ")
    first, last = revision["body_bounds_inclusive"]
    source_ids = [i for i in range(first, last + 1) if lines[i - 1].strip()]
    require(source_ids == [int(row["current_TeX_line"]) for row in occurrences]
            and len(source_ids) == revision["nonblank_body_lines"], "Incomplete TeX line index")
    require(len({row["occurrence_id"] for row in occurrences}) == len(occurrences),
            "Duplicate occurrence ID")
    for row in occurrences:
        i = int(row["current_TeX_line"])
        require(row["occurrence_id"] == f"LINE-{i:03d}", f"Occurrence ID at TeX {i}")
        require(row["source_text"] == lines[i - 1].strip(), f"Transcription at TeX {i}")
        require(bool(int_set(row["current_PDF_pages"])), f"Missing page for TeX {i}")
        linked = row["claim_group_ids"].split()
        require(len(linked) == len(set(linked)) and set(linked) <= groups.keys(), f"Claim IDs at TeX {i}")
        require(row["group_status_crosslinks"].split() == [
            g + "=" + groups[g]["current_status"] for g in linked], f"Status link at TeX {i}")
    for key, group in groups.items():
        links = [r for r in occurrences if key in r["claim_group_ids"].split()]
        indices = {int(r["current_TeX_line"]) for r in links}
        pages = set().union(*(int_set(r["current_PDF_pages"]) for r in links))
        require(indices == int_set(group["current_TeX_lines"]) == int_set(group["all_linked_TeX_lines"]),
                f"Line coverage for {key}")
        require(pages == int_set(group["current_PDF_pages"]) == int_set(group["all_linked_PDF_pages"]),
                f"Page coverage for {key}")
    require(len(numbered) == revision["numbered_results"], "Numbered result count")
    require(dict(Counter(r["numbered_statement_status"] for r in numbered)) == revision["numbered_result_counts"],
            "Numbered status counts differ")
    for key in ("printed_number", "tex_label", "current_TeX_line"):
        require(len({r[key] for r in numbered}) == len(numbered), f"Repeated numbered {key}")
    pages = revision["numbered_PDF_destinations"]
    if shutil.which("pdfinfo"):
        require(pages == opening_pages(args.pdf), "Named PDF destinations differ")
    require(len(pages) == len(numbered), "Numbered PDF destination count")
    for row in numbered:
        i = int(row["current_TeX_line"])
        number = row["printed_number"]
        source = lines[i - 1]
        env = re.search(r"\\begin\{(theorem|lemma|proposition|corollary)\}", source)
        require(env and "\\label{" + row["tex_label"] + "}" in source, f"TeX label for {number}")
        # Some hyperref versions use the shared theorem counter for all four environments.
        dest = [k for k in pages if k in {env[1] + "." + number, "theorem." + number}]
        require(len(dest) == 1 and pages[dest[0]] == int(row["opening_PDF_page"]), f"PDF page for {number}")
        ids = row["claim_ids"].split()
        require(ids and len(set(ids)) == len(ids) and set(ids) <= groups.keys(), f"Group IDs for {number}")
        require(row["numbered_statement_status"] == "PROVED" or row["remaining_or_ancillary"].strip(),
                f"Missing outstanding obligation for {number}")
    require(mapping_digest(claims, numbered, occurrences) == revision["reviewed_mapping_sha256"],
            "Reviewed statements or their evidence links changed")
    print(f"{len(groups)} claim groups, {len(occurrences)} body lines, {len(numbered)} numbered results, "
          f"{len(exceptions)} explicit exceptions, {len(cited_names)} distinct compiled declarations matched.")


if __name__ == "__main__":
    main()
