#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 figures.py
uv run --no-project --with typst==0.15.2 python -c "import typst; typst.compile('paper.typ',output='paper.pdf')"
