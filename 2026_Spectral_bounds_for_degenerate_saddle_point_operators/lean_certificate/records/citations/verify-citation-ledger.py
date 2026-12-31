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

def require(condition, message):
    if not condition:
        raise ValueError(message)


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
    require(sha(args.tex.read_bytes())==manifest['tex_sha256'], 'unexpected manuscript source')
    require(sha(args.pdf.read_bytes())==manifest['pdf_sha256'], 'unexpected compiled PDF')
    ledger=folder/'citation-occurrences.csv'
    require(sha(ledger.read_bytes())==manifest['ledger_sha256'], 'unexpected occurrence ledger')
    text=args.tex.read_text(encoding='utf-8')
    require(not re.search(r'\\(?:input|include)\s*\{',text), 'additional TeX input requires review')
    require(len(re.findall(r'\\cite\b',text))==manifest['citation_commands'], 'unexpected citation command count')
    used=list(occurrences(text))
    with ledger.open(encoding='utf-8',newline='') as f:
        rows=list(csv.DictReader(f))
    counts=dict(Counter(row['status'] for row in rows))
    require(counts==manifest['status_counts'], 'unexpected status counts')
    require(len(used)==len(rows)==manifest['individual_source_uses'], 'unexpected source-use count')
    with fitz.open(args.pdf) as doc:
        destinations=[(page.number+1,link['nameddest'][len('cite.'):])
                      for page in doc for link in sorted(page.get_links(),key=lambda item:item['xref'])
                      if link.get('nameddest','').startswith('cite.')]
    require(len(destinations)==len(used), 'PDF and TeX counts differ')
    keys=re.findall(r'\\bibitem\{([^}]+)\}',text)
    require(len(set(keys))==len(keys)==manifest['bibliography_entries'], 'unexpected or duplicate bibliography entries')
    require({key for _,key,_,_ in used}==set(keys), 'bibliography and citation keys differ')
    for number, ((line,key,command,source_line),link,row) in enumerate(zip(used,destinations,rows),1):
        require((row['use_id'],row['TeX_line'],row['key'],row['printed_citation']) == (
            f'C{number:02}',str(line),key,command), 'citation ID, line, key or command mismatch')
        require((str(link[0]),link[1])==(row['printed_page'],key), 'PDF page or destination mismatch')
        require(sha(source_line.encode())==row['source_line_sha256'], 'cited source line mismatch')
    print(f"{len(used)} cited-source uses, {len(keys)} distinct sources, and all PDF page anchors matched.")
    print(counts)
    if args.reading_bundle:
        matched=0
        with ZipFile(args.reading_bundle) as z, (folder/'citation-source-inventory.csv').open(encoding='utf-8',newline='') as f:
            for row in csv.DictReader(f):
                path=row['source_inside_reading_zip_or_URL']
                if not path.startswith('papers/'):
                    continue
                require(sha(z.read(path))==row['SHA256_of_inspected_PDF_or_local_record'], path)
                matched+=1
        require(matched==10, 'expected ten papers/ inventory entries')
        print(f'Matched {matched} reading-archive entries under papers/. Other records excluded.')
if __name__=='__main__':
    main()
