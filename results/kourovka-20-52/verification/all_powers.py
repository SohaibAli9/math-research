#!/usr/bin/env python3
"""Verify the finite parts of the classification on power-of-two multipliers."""
import check_chain_powers
import extensions
import powers
import verify


if __name__ == "__main__":
    verify.positive_controls()
    small = extensions.verify()
    marked = check_chain_powers.run()
    large = powers.verify()
    verify.require(not (small & marked) and not (marked & large) and not (small & large))
    certified = small | marked | large
    verify.require(certified == set(range(16, 628, 2)))
    verify.require(2**630 < 9**199 < 2**631)
    print("PASS 306 even exponents j=16 through 626, no gaps")
    print("Use PROOF.md for j=14, the norm identity for odd j, and LARGE.md for j>=627.")
