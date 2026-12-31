# Citation audit for the revised manuscript

The 27-page manuscript has 85 citation commands, 95 individual source uses and 13 bibliography entries. All 13 works occur in the body. Grouped commands contribute one row per key. The 95 links in the compiled PDF agree with TeX in order, target and page.

| Type of use | Count |
|---|---:|
| Technical or contextual, including C03 | 81 |
| Edition or publication identification, C04 and C83–C95 | 14 |

The status column classifies the evidence used for each attribution. Source fidelity and applicability have separate fields. At line 243, C49 is the related KL sum estimate and C50 the related BG augmentation. The direct substitution is C51, BG Theorem 11.

## Edition limits

The revision reconciles the candidate with previously recorded source readings. The inherited source inventory records 12 local PDFs for 11 works, including two versions of BG. Journal numbering controls BG. K07 and KSZ use arXiv v1. For KSZ the earlier review flagged an incomplete statement on p. 7 and a discrepancy in (31). The proof after (19) and the explicit singular specialization on p. 14 distinguish the uses. HM uses the November 22, 2013 preprint.

The earlier review used an online journal copy for K01 and indexed scan text for DK, subject to OCR limitations. For K92, the [zbMATH Open metadata](https://api.zbmath.org/v1/document/440640) confirm the chapter, pages, ISBN, Zbl identifier 0785.65098 and the URL printed in the bibliography. The old proof concerns images of subspaces. Its displayed chain on p. 89 should not be read as a pointwise projector identity. The projected iteration estimate concerns Euclidean spaces with injective original constraint map, the present adjoint.

## Reproduction

Run the following from the project root with PyMuPDF installed.

```sh
python3 lean_certificate/records/citations/verify-citation-ledger.py saddle_point_spectral_bounds.tex saddle_point_spectral_bounds.pdf
```

The verifier checks the TeX, PDF and occurrence ledger hashes in `citation-revision.json`, the inventory counts, each citation and its source line. The optional reading archive check covers only the ten entries under `papers/`. The two separately recorded 1992 PDFs and two online sources are outside this option. The script checks document identity and locations. Assessment of the cited arguments remains a scholarly judgment.

`repair-closure.csv` is a historical register from an earlier revision. Its line numbers and dispositions refer to that revision. Current manuscript citations are located by `citation-occurrences.csv`.
