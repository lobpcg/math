"""Reconcile published claim tables, manuscript lines and compiled declaration names."""
import argparse
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path


def records(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", type=Path)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("compiled_declarations", type=Path,
                        help="compiler-replayed declaration CSV with name column")
    parser.add_argument("--records", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    directory = args.records
    revision = json.loads((directory / "coverage-revision.json").read_text())
    assert sha(args.tex) == revision["tex_sha256"]
    assert sha(args.pdf) == revision["pdf_sha256"]
    lines = args.tex.read_text().splitlines()
    claims = records(directory / "claims.csv")
    occurrences = records(directory / "occurrences.csv")
    exceptions = records(directory / "exceptions.csv")
    numbered = records(directory / "numbered-results.csv")
    declared = {r["name"] for r in records(args.compiled_declarations)}
    groups = {r["id"]: r for r in claims}
    assert len(groups) == len(claims) == revision["total_groups"]
    assert sum(len(row["current_Lean_declarations"].split()) == 0
               for row in claims if row["current_status"] == "PROVED") == 0
    cited_names = {n for row in claims for n in row["current_Lean_declarations"].split()}
    assert cited_names <= declared, f"Missing checked declarations: {sorted(cited_names - declared)}"
    assert len(cited_names) == revision["scoped_declarations_used"]
    assert set(groups) == {r["id"] for r in records(directory / "historical-claims.csv")}
    assert [r["id"] for r in exceptions] == [r["id"] for r in claims
                                             if r["current_status"] in ("PARTIAL", "OPEN")]
    assert all(r["specific_remaining_obligation"] for r in exceptions)
    assert dict(Counter(row["current_status"] for row in claims)) == revision["current_status_counts"]
    first, last = revision["body_bounds_inclusive"]
    source_ids = [i for i in range(first, last + 1) if lines[i - 1].strip()]
    assert source_ids == [int(row["current_TeX_line"]) for row in occurrences]
    for row in occurrences:
        i = int(row["current_TeX_line"])
        assert row["source_text"] == lines[i - 1].strip(), i
        linked = row["claim_group_ids"].split()
        assert row["group_status_crosslinks"].split() == [
            g + "=" + groups[g]["current_status"] for g in linked]
    def int_set(spans):
        result = set()
        for token in spans.split(","):
            if token:
                a, _, b = token.partition("-")
                result.update(range(int(a), int(b or a) + 1))
        return result

    for group in claims:
        linked = [r for r in occurrences if group["id"] in r["claim_group_ids"].split()]
        assert {int(r["current_TeX_line"]) for r in linked} == int_set(group["all_linked_TeX_lines"])
        assert set().union(*(int_set(r["current_PDF_pages"]) for r in linked)) == int_set(
            group["all_linked_PDF_pages"])
    assert len(numbered) == revision["numbered_results"]
    assert dict(Counter(row["numbered_statement_status"] for row in numbered)) == revision["numbered_result_counts"]
    for row in numbered:
        i = int(row["current_TeX_line"])
        assert "\\label{" + row["tex_label"] + "}" in lines[i - 1]
        assert set(row["claim_ids"].split()) <= set(groups)
    print(f"{len(groups)} claim groups, {len(occurrences)} body lines, {len(numbered)} numbered results, "
          f"{len(exceptions)} explicit exceptions, {len(cited_names)} distinct compiled declarations matched.")


if __name__ == "__main__":
    main()
