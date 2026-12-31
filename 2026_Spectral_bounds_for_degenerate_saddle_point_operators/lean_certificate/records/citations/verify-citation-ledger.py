"""Verify an already reviewed occurrence ledger against exact TeX and PDF revisions.

Usage: python verify-citation-ledger.py MANUSCRIPT.tex MANUSCRIPT.pdf [-r READING.zip]
Run with PyMuPDF installed. It checks inventory and version identity. Source fidelity
and applicability are the scholarly assessments stored in the CSV.
"""
from argparse import ArgumentParser
from collections import Counter
import csv, hashlib, json, re
from pathlib import Path
from zipfile import ZipFile
import fitz

def sha(data):
    return hashlib.sha256(data).hexdigest()

def occurrences(text):
    pattern = re.compile(r'\\cite(?:\[([^\]]+)\])?\{([^}]+)\}')
    for lineno, line in enumerate(text.splitlines(), 1):
        for match in pattern.finditer(line):
            for key in match.group(2).split(','):
                yield lineno, key, match.group(0), line

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('tex',type=Path)
    parser.add_argument('pdf',type=Path)
    parser.add_argument('-r','--reading-bundle',type=Path)
    args=parser.parse_args()
    folder=Path(__file__).parent
    manifest=json.loads((folder/'citation-revision.json').read_text())
    assert sha(args.tex.read_bytes())==manifest['tex_sha256'], 'unexpected manuscript source'
    assert sha(args.pdf.read_bytes())==manifest['pdf_sha256'], 'unexpected compiled PDF'
    text=args.tex.read_text()
    assert not re.search(r'\\(?:input|include)\s*\{',text),'additional TeX input requires review'
    assert len(re.findall(r'\\cite\b',text))==manifest['citation_commands']
    used=list(occurrences(text))
    rows=list(csv.DictReader((folder/'citation-occurrences.csv').open()))
    assert len(used)==len(rows)==manifest['individual_source_uses']
    with fitz.open(args.pdf) as doc:
        destinations=[(page.number+1,link['nameddest'][len('cite.'):])
                      for page in doc for link in sorted(page.get_links(),key=lambda item:item['xref'])
                      if link.get('nameddest','').startswith('cite.')]
    assert len(destinations)==len(used), 'PDF and TeX counts differ'
    keys=re.findall(r'\\bibitem\{([^}]+)\}',text)
    assert len(set(keys))==len(keys)==manifest['bibliography_entries']
    assert {key for _,key,_,_ in used}==set(keys)
    for number, ((line,key,command,source_line),link,row) in enumerate(zip(used,destinations,rows),1):
        assert (row['use_id'],row['TeX_line'],row['key'],row['printed_citation']) == (
            f'C{number:02}',str(line),key,command)
        assert (str(link[0]),link[1])==(row['printed_page'],key)
        assert sha(source_line.encode())==row['source_line_sha256']
    print(f"{len(used)} cited-source uses, {len(keys)} distinct sources, and all PDF page anchors matched.")
    print(dict(Counter(row['status'] for row in rows)))
    if args.reading_bundle:
        with ZipFile(args.reading_bundle) as z:
            for row in csv.DictReader((folder/'citation-source-inventory.csv').open()):
                path=row['source_inside_reading_zip_or_URL']
                if not path.startswith('papers/'):
                    continue
                assert sha(z.read(path))==row['SHA256_of_inspected_PDF_or_local_record'],path
        print('Verified the full-text PDF versions against the private reading archive.')
if __name__=='__main__':
    main()
