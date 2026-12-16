#!/bin/bash
# Build paper.pdf: pdflatex, bibtex, pdflatex x2.
set -e
cd "$(dirname "$0")"
rm -f paper.aux paper.bbl paper.blg paper.out
pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
