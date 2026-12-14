# Building the preprint

From the repository root run `bash paper/build.sh`. It writes `paper/main.pdf` and refreshes `main.bbl` in place. Use a disposable working copy if you want to check the original file hashes afterwards. The source has a single top-level `main.tex`, a separate `metadata.tex`, a BibTeX file `refs.bib` and a generated `main.bbl`. The figure uses inline TikZ. No external images, network calls or shell escape are required.

Use TeX Live with pdfLaTeX, BibTeX, Latin Modern, Palatino (mathpazo), AMS, mathtools, microtype, booktabs, tabularx, fancyhdr, TikZ, xurl, geometry and hyperref. The script runs pdfLaTeX, BibTeX and two further pdfLaTeX passes. Check the log if the build reports missing references, citations or overfull boxes. Three pdfLaTeX passes also work with the included BBL.

Pagination, font bytes, dates and PDF identifiers can differ between installations. For the numerical content of Table 1 run `python3 checks/check_table.py` from the repository root. Read the [claim index](../docs/CLAIMS.md) for proof status.

The release PDF used the following build date in UTC. The date describes this version of the preprint.

```bash
SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 bash paper/build.sh
```
