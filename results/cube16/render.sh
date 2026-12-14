#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
pandoc -f markdown-smart -t html5 PROOF.md | uvx weasyprint@70.0 -e utf-8 -s paper.css - PROOF.pdf
pandoc -f markdown-smart -t html5 CORNER.md | uvx weasyprint@70.0 -e utf-8 -s paper.css - CORNER.pdf
