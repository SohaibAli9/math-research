# Sharp Heilbronn bounds for planar affine images of the four-cube

[Manuscript PDF](paper.pdf) · [Typst source](paper.typ) · [Publication assessment](../publication/ASSESSMENT.md)

This is a research draft for human review, dated 15 December 2026. No byline, affiliation, endorsement or claim of publication priority is implied. Both theorems concern affine images of the binary four-cube. The unrestricted 16-point problem is outside the claims.

## Check the evidence

From the extracted archive root, keep the directory structure intact and run the following with standard Python 3.11 or later. Do not disable assertions.

```bash
cd results/cube16
python3 verify.py
python3 corner_check.py
python3 test_certificate.py
python3 manuscript/check_paper.py
```

The checkers should report 79,650 and 35,985 nodes. The first uses tree.txt. The second uses corner.txt and the quadratic data in the sibling neon-search folder. The manuscript test also verifies the six signed minor ratios with integer arithmetic. See the [audit](../AUDIT.md) and [quadratic argument](../../heilbronn-15/neon-search/QUADRATIC.md).

## Rebuild the paper

Run `bash build.sh` here with Python, uv and the Inter and Inter Display fonts available. The script regenerates both vector diagrams from the labelled coordinates and compiles the Typst source using the Python bindings pinned to 0.15.2. No build dependencies are needed to verify the proofs. The diagrams show rounded coordinates for illustration. Calculations use exact coordinates.

## Before external circulation

Confirm human authorship and responsibility, check every proof and citation, and complete the model/version disclosure from the session records. A separate AI reviewer checked the arguments and identified an imprecise rounded caption. The caption now uses truncated decimals. The sum-of-minors calculation has been expanded. This internal audit does not replace human review. Obtain permission before sending or publishing anything.
