#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
typeset_paper() {
    pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
}
typeset_paper
bibtex main
typeset_paper
typeset_paper
if grep -E 'undefined references|Citation .* undefined|Reference .* undefined|Overfull |Rerun to get cross-references right' main.log; then
    echo 'Review cross-references or layout.' >&2
    exit 1
fi
