# The 16 vertices of a four-dimensional cube in a square

[Combined paper draft](manuscript/paper.pdf) · [Source and replay instructions](manuscript/README.md)

**Question (our restriction, 2026-12-15).** Among all affine maps sending the vertices of {0,1}⁴ into the closed unit square, is the largest possible minimum area of a triangle on three of their images 7/341?

The [square table](https://math.tejstead.com/heilbronn/square/16/) credits Mark Beyleveld (2006) with this lower bound for unrestricted sets. The [four-generator representation](../heilbronn-15/extension/GEOMETRY.md) gives the same lower bound in our family. A bounded search for Heilbronn with hypercube, cube projection, zonotope, subset sums, Beyleveld and 7/341 on the web, arXiv and Shoal did not locate a global proof for this family. No novelty claim. The earlier finite lattice argument has an area-class restriction, and the earlier local certificate has a radius restriction. Neither settles all real projections.

**The answer is yes.** The proof gives equality only for the Beyleveld set, up to square symmetries. See [the proof](PROOF.md), [PDF](PROOF.pdf) and [audit](AUDIT.md).

## Corner restriction

[Second theorem](CORNER.md) · If a vertex must land on a square corner, the exact optimum drops to (181 − 24√53) / 308. Run `python3 corner_check.py` from this directory. The packaged directory layout includes the required quadratic certificate from the earlier work. `python3 corner_tree.py` regenerates corner.txt.

## Prior work

See the [publication assessment](publication/ASSESSMENT.md). Tej Stead identified the four-cube structure of Beyleveld’s configuration. An earlier Shoal search found the corner candidate numerically. These antecedents are distinct from the optimality and uniqueness claims.

## Replay

From this directory use Python 3.11 or newer, with assertions enabled. The checker requires only [verify.py](verify.py), [tree.txt](tree.txt) and the standard library. The test file adds adversarial controls.

```bash
python3 verify.py
python3 test_certificate.py
```

Expected totals are 79,650 nodes, 68,828 triangle exclusions, 5,820 domain exclusions and 24 local boxes. The two charts have 4,978 split nodes between them. The program fails on missing or trailing tokens. The supplied tree has SHA-256 `c3dc9cc2ee77ecc0cf302e68a2c0e00f9e232a39450c434d90bffafad3aa04ba`.

Optional regeneration with `python3 make_tree.py` overwrites tree.txt. Its bilinear bound routine is separate from the direct 16-corner calculation in verify.py. The main proof does not depend on the generation method. The PDF can be rebuilt with `bash render.sh` using Pandoc and uv.

## Exploratory code

The repository also keeps the sorted-chart check in scan.py and model.py. The earlier two-chart trial in direct.py uses the older local radius. local_probe.py was an exploratory SciPy linear program to identify useful contacts. None is needed for replay.
