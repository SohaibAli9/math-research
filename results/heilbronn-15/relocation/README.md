# How many points have to move?

Starting with the [rational grid](../evolution/rational.json), how many of its 15 points must be replaced to obtain a strictly larger minimum triangle area than 31/1485 in the closed unit square? Replacements may have arbitrary real coordinates. This is our own stability question about the [previous result](../evolution/RESULT.md), not a claim that the full [Heilbronn problem](https://math.tejstead.com/heilbronn/square/15/) is solved. The earlier hitting-set test excluded up to six replacements. A bounded search for Heilbronn fixed-point variants and local rigidity found [a local certificate for different configurations](https://shoal.club/bo/heilbronn-triangle/pull/17). Local infinitesimal motion does not decide the unrestricted replacement question.

Work in the 45 by 33 rectangle. Test subsets of fixed points using integer determinants, then clip away forbidden strips for pairs of fixed anchors. Bound the number of replacements by coloring a compatibility graph on the resulting polygons. A construction retaining the same number of anchors as the upper bound would settle this question. Otherwise report the interval.

## Replay

[Exact result](RESULT.md) and [audit notes](AUDIT.md). From this directory run `python3 verify.py` with assertions enabled. It requires only the standard library and the surrounding repository. The optional generator scripts tangent.py and stress.py use the root uv environment. The latter rewrites the stress certificate, so use a separate checkout if preserving a particular witness. Neither optimizer is required for verification.
