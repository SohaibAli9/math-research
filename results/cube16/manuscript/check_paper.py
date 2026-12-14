"""Replay the manuscript checks, including the displayed exact minor ratios."""

import subprocess
import sys
from pathlib import Path

subprocess.run(
    [sys.executable, "test_proof.py"],
    cwd=Path(__file__).parent / "certificate",
    check=True,
)
