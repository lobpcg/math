"""Structural checks of the revised documents and supplied results.

When --previous-ga is supplied, also verify every prior NPZ byte against that
archive. This complements (does not replace) the numerical test commands.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse,hashlib,json,re,zipfile
import xml.etree.ElementTree as ET
try: import fitz
except ImportError: fitz=None
import numpy as np
ROOT=Path(__file__).resolve().parent

def inspect_pdf(path):
    """Parse PDF structure; never infer pages or images from raw byte patterns.

    Image resources and displayed images are both checked: the latter also
    catches inline images, which need not appear in the resource dictionary.
    Counts describe occurrences and resources, not unique image files.
    """
    if fitz is None:
        raise RuntimeError(
            'PDF validation requires PyMuPDF; run '
            '`python -m pip install -r requirements.txt` and retry. '
            'No PDF validation has been performed.'
        )
    outside=[];resources=0;displayed=0
    with fitz.open(path) as doc:
        pages=len(doc)
        if not doc.is_pdf or pages==0:
            raise ValueError(f'Expected a nonempty PDF: {path}')
        for i,page in enumerate(doc):
            for word in page.get_text('words'):
                if word[0]<0 or word[1]<0 or word[2]>page.rect.width+1 or word[3]>page.rect.height+1:
                    outside.append((i+1,word[4]))
            resources+=len(page.get_images(full=True))
            displayed+=len(page.get_image_info())
    return {'pages':pages,'words_outside_page':len(outside),
            'inspector':'PyMuPDF','inspector_version':fitz.VersionBind,
            'raster_image_resources':resources,
            'displayed_raster_images':displayed,
            'has_raster_images':bool(resources or displayed)}

def citation_keys(text, filename):
    """Check body locators and return every cited key, including introduction uses."""
    text = re.sub(r'(?<!\\)%[^\n]*', '', text)
    tokens = re.compile(
        r'\\section\*?\{(?P<section>[^}]+)\}|(?P<appendix>\\appendix)\b|'
        r'\\cite(?:\[(?P<locator>[^\]]+)\])?\{(?P<keys>[^}]+)\}'
    )
    locator = re.compile(
        r'\b(?:Theorems?|Lemmas?|Propositions?|Corollaries|Corollary|'
        r'Remarks?|Exercises?|eqs?\.|equations?|formulas?|sections?|pp?\.)|§',
        re.IGNORECASE
    )
    section = None
    keys = set()
    for match in tokens.finditer(text):
        if match['section'] or match['appendix']:
            section = match['section']
            continue
        cited = {key.strip() for key in match['keys'].split(',')}
        if section != 'Introduction':
            loc = match['locator'] or ''
            assert len(cited) == 1 and locator.search(loc) and re.search(r'\d', loc), (filename, match.group())
        keys.update(cited)
    return keys


def verify_linked_bibliography(pdf, keys, bib_targets):
    """Every cited work must have a linked original-source address in the PDF."""
    with fitz.open(pdf) as document:
        links = {link['uri'] for page in document for link in page.get_links() if 'uri' in link}
    for key in keys:
        assert key in bib_targets and links.intersection(bib_targets[key]), (pdf.name, key)
    return len(keys)


def inspect_svg(path):
    text = path.read_text(encoding='utf-8')
    root = ET.fromstring(text)
    assert root.tag.rsplit('}', 1)[-1] == 'svg', path
    for el in root.iter():
        assert el.tag.rsplit('}', 1)[-1].lower() not in {'image','foreignobject','script'}, path
        for key, value in el.attrib.items():
            if key.rsplit('}', 1)[-1].lower() in {'href','src'}:
                assert not value or value.startswith('#'), path
    assert not re.search(r'@import\b',text,re.I), path
    for target in re.findall(r'url\(\s*[\'"]?([^\)\'"]+)',text,re.I):
        assert target.strip().startswith('#'), path


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--previous-ga',type=Path)
    args=parser.parse_args();out={}
    for name in ['inexact_lanczos_hilbert_report','platos_cave_theorem','simax_platos_cave_lanczos']:
        p=ROOT/(name+'.pdf')
        out[name]=inspect_pdf(p)
        assert out[name]['words_outside_page']==0 and not out[name]['has_raster_images'],p
    assert out['platos_cave_theorem']['pages']==2
    assert out['simax_platos_cave_lanczos']['pages']<=22
    simax=(ROOT/'simax_platos_cave_lanczos.tex').read_text(encoding='utf-8')
    assert ('\\documentclass[final,hidelinks,onefignum,onetabnum]{siamart250211}' in simax
            and '% \\documentclass[review,hidelinks,onefignum,onetabnum]{siamart250211}' in simax
            and '\\bibliographystyle{siamplain}' in simax
            and '\\bibliography{references}' in simax
            and '\\includegraphics[width=0.92\\textwidth]{precision_radius.pdf}' in simax
            and "https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Plato's_cave" in simax
            and 'OpenAI ChatGPT and Google Gemini via Google Antigravity' in simax
            and 'assumes full responsibility for all content.' in simax)
    m_abs = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', simax, re.S)
    assert m_abs is not None
    abs_txt = m_abs.group(1).strip()
    abs_plain = abs_txt.replace("``", '"').replace("''", '"').replace('~', ' ')
    assert len(abs_txt.split()) <= 250 and len(abs_plain) <= 1920 and '$' not in abs_txt and '\\' not in abs_txt
    assert (ROOT/'precision_radius.pdf').read_bytes() == (ROOT/'comparison_data/precision_radius.pdf').read_bytes()
    s=(ROOT/'platos_cave_theorem.tex').read_text(encoding='utf-8')
    assert ('\\bibliography{references}' in s and '\\bibliographystyle{abbrvurl}' in s
            and '\\bibitem{' not in s and '\\mathcal S' in s and '\\date' not in s)
    report=(ROOT/'inexact_lanczos_hilbert_report.tex').read_text(encoding='utf-8')
    main_body,appendix_body=report.split('\\appendix',1)
    assert '\\begin{proof}' not in main_body and appendix_body.count('\\begin{proof}')==25
    results=re.findall(r'\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}',report,re.S)
    assert len(results)==25 and all('\\resultorigin{' in text for _,text in results)
    assert '\\bibliography{references}' in report and '\\bibliographystyle{abbrvurl}' in report and '\\begin{thebibliography}' not in report
    bib=(ROOT/'references.bib').read_text(encoding='utf-8')
    bib_blocks=re.findall(r'@\w+\{([^,]+),(.*?)\n\}',bib,re.S)
    bib_targets = {}
    for key, body in bib_blocks:
        assert key not in bib_targets, key
        targets = set(re.findall(r'\burl\s*=\s*\{(https?://[^}]+)\}', body, re.I))
        for doi in re.findall(r'\bdoi\s*=\s*\{(10\.[^}]+)\}', body, re.I):
            targets.add('https://doi.org/' + doi)
        assert targets, key
        bib_targets[key] = targets
    simax_keys = citation_keys(simax, 'SIMAX')
    summary_keys = citation_keys(s, 'Summary')
    report_keys = citation_keys(report, 'Report') | citation_keys(
        (ROOT/'comparison_experiments.tex').read_text(encoding='utf-8'), 'Experiments')
    assert simax_keys | summary_keys | report_keys == set(bib_targets), 'Bibliography and citation keys differ'
    out['linked_bibliography_entries'] = {
        name: verify_linked_bibliography(ROOT/(name+'.pdf'), keys, bib_targets)
        for name, keys in [('simax_platos_cave_lanczos',simax_keys),
                           ('platos_cave_theorem',summary_keys),
                           ('inexact_lanczos_hilbert_report',report_keys)]}
    out['shared_bib_entries_with_doi_or_url'] = len(bib_targets)
    figures=[ROOT/'lanczos_ghosts.pdf',ROOT/'continuous_example/density.pdf']+list((ROOT/'comparison_data').glob('*.pdf'))
    out['vector_figure_inspection']={}
    for p in sorted(figures):
        info=inspect_pdf(p)
        assert not info['has_raster_images'],p
        assert info['words_outside_page']==0,p
        inspect_svg(p.with_suffix('.svg'))
        info['svg_companion_passed']=True
        out['vector_figure_inspection'][p.relative_to(ROOT).as_posix()]=info
    out['vector_figures_without_embedded_images']=len(figures)
    c=json.loads((ROOT/'lanczos_geometry_certificates.json').read_text(encoding='utf-8'))
    assert F(c['norm_preserving_frobenius_certificate']['upper_fraction'])<F(c['certified_discrete_radius'])
    assert F(c['certified_continuous_full_width'])==2*(F(c['certified_discrete_radius'])+F(c['chosen_extra_radius']))==F('0.0000832')
    normalized = c['normalized_target_interval_certificates']
    assert F(normalized['radius_fraction']) == F(c['certified_continuous_full_width']) / 2
    lower = F(normalized['zero_leak_observation_norm_strict_lower'])
    upper = F(normalized['balanced_zero_block_perturbation_norm_strict_upper'])
    assert lower == F('1.9627e151') and upper == F('3.0065e-5')
    assert F(normalized['zero_leak_observation_norm_squared_lower_fraction']) > lower**2
    assert 0 <= F(normalized['balanced_zero_block_perturbation_norm_squared_upper_fraction']) < upper**2
    out['normalized_target_interval_endpoints_checked'] = True
    obs=c['exact_polynomial_obstruction']
    assert F(obs['chebyshev_multiband_at_radius_4_16e_minus_5_strict_lower'])==F('1.5610e151')
    assert obs['local_recurrence_defect_identity_checked_all_bands_degrees'] is True
    assert F(obs['incoming_leakage_strict_lower_at_kappa_8'])==F('5.2368e-9')
    assert F(obs['jordan_block_norm_strict_lower_at_kappa_25'])==F('36.95')
    x=json.loads((ROOT/'continuous_example/construction.json').read_text(encoding='utf-8'));cc=F(x['c'])
    assert 1/cc==F(x['observation_norm'])==1431
    for band in x['bands']:
        assert cc*cc*F(band['H'])<=F(1,5)
        assert F(band['certified_min_gram_eigenvalue_lower'])>0
    data=np.load(ROOT/'lanczos_recorded_run.npz')
    square=sum((F(float(x))**2 for x in data['stored_vectors'].flat),F(0))
    assert square<F('5.0001')**2
    assert 2*(F(200)+F('.0000416')+F('.000005'))*F('5.0001')/F('.000005')<F('4.001e8')
    assert 11*(F('.000005')/(1-F('.0000416')))**2<F('1.659e-5')**2
    assert 11*(F('.0000366')/(1-F('.0000366')))**2<F('1.214e-4')**2
    assert 50*(F('.0000366')/(1-F('.0000366')))**2<F('2.589e-4')**2
    out['approximate_model_displayed_bounds_rationally_checked']=True
    out['historical_full_width']=c['certified_continuous_full_width'];out['continuous_example_norm']=1431
    if args.previous_ga:
        z=zipfile.ZipFile(args.previous_ga);names=[n for n in z.namelist() if n.endswith('.npz')]
        assert len(names) in (62,63)
        for name in names:
            relative=Path(name) if (ROOT/name).exists() else Path(*Path(name).parts[1:])
            p=ROOT/relative
            assert hashlib.sha256(p.read_bytes()).digest()==hashlib.sha256(z.read(name)).digest(),str(relative)
        out['previous_NPZ_files_byte_identical']=len(names)
    out['status']='passed structural, exact-rational and optional preservation checks'
    (ROOT/'validation/artifact_validation.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
