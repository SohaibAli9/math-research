# Neon search and exact reconstruction

**Partial result.** The [16-point target](https://math.tejstead.com/heilbronn/square/16/) is 7/341. The earlier [screening](../extension/README.md) applies. Neon used a random cube search and returned a numerical candidate near 0.020381. A bounded search for the decimal value and Heilbronn with sqrt(53) did not establish priority. Test whether the distinct configuration is an exact projection and a strict local maximum, without claiming a record. Reconstruct four vectors in the quadratic field, verify all determinants and independently check a signed coordinate certificate against the active gradients.

[Exact construction and local proof](QUADRATIC.md) · [Search report](RESULT.md) · [Audit](AUDIT.md)

From this directory run `python3 audit.py` and `python3 quadratic.py` with assertions enabled. Both use only the standard library. The optional generator `quadratic.py --generate` uses the repository's locked SciPy environment and rewrites the weights. Search reruns are timed and may differ by machine.
