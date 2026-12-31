# Revised manuscript — source and citation audit

The revised 27-page *Mathematics of Computation* manuscript contains **85 citation commands, 95 individual source uses, and 13 bibliography entries** (including Davis–Kahan 1970 [`DK`], Knyazev 1992 [`K92`], and Knyazev 2001 [`K01`]). Two grouped commands and two individual pointers in the References footnote declare the editions used for numbering, complemented by inline edition qualifiers in Section 3 and explicit preprint-version notes in the bibliography. The reconciliation includes every individual key inside grouped citations, repeated citations, the Introduction, Notation Table 1, Discussion and conclusions, Appendix A, and the References footnote. Every entry has substantive use in the paper, and all 13 cited works have verified metadata and locators (12 full-text PDFs inspected directly in the private collection representing 11 distinct works, including both journal and arXiv v1 editions for `BG` and the 1992 proceedings chapter `K92`, plus publisher DOI and locator verification for `DK` and `K01`). Exact TeX and PDF hashes are recorded in `citation-revision.json`.

| Evidence for each use | Count |
|---|---:|
| Complete technical or contextual passage directly checked | 80 |
| Edition, bibliographic, or publication-venue identification checked | 15 |
| **Total** | **95** |

**Traceability.** Each row in `citation-occurrences.csv` records its TeX line, printed PDF page, exact citation command, claim, edition, source locator, paraphrased passage, applicability note, evidence status, and source-line SHA-256 hash. All 95 PDF citation links match the TeX citation sequence in exact order.

```sh
python verify-citation-ledger.py saddle_point_spectral_bounds.tex saddle_point_spectral_bounds.pdf
```
