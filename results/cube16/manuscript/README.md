# Sharp Heilbronn bounds for planar affine images of the four-cube

[Manuscript PDF](paper.pdf) · [Typst source](paper.typ)

This is a research draft for human review, dated 15 December 2026. No byline, affiliation, endorsement or claim of publication priority is implied. Both theorems concern affine images of the binary four-cube. The unrestricted 16-point problem is outside the claims.

## Check the evidence

Run from the extracted archive root with Python 3.11 or later and assertions enabled.

```bash
cd certificate
python3 verify.py
python3 test_proof.py
```

Only verify.py and certificate.txt are required for the proof. The checker verifies 17,857 positive-chart nodes and 22,769 negative-chart nodes. It derives both local certificates by exact arithmetic. The tests exercise invalid tokens in both charts, symmetry boundaries, bit relabelings, the two equality configurations and their minor ratios. Optional regeneration with `python3 generate.py` overwrites certificate.txt. The generator uses a slightly stronger rational exclusion for positive-chart triangles. The checker tests the exact quadratic threshold directly.

See [the review notes](AUDIT.md) for what changed from the earlier version.

## Rebuild the paper

Run `bash build.sh` here with Python, uv and the Inter and Inter Display fonts available. The script regenerates both vector diagrams from the labelled coordinates and compiles the Typst source using the Python bindings pinned to 0.15.2. No build dependencies are needed to verify the proofs. The diagrams show rounded coordinates for illustration. Calculations use exact coordinates.

## Before external circulation

Confirm human authorship and responsibility, check every proof and citation, and complete the model/version disclosure from the session records. A separate AI reviewer checked the arguments and identified an imprecise rounded caption. The caption now uses truncated decimals. The sum-of-minors calculation has been expanded. This internal audit does not replace human review. Obtain permission before sending or publishing anything.
