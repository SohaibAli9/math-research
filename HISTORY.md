# History

2026-12-14. Initialized the verification-first mathematics archive on `main`; opened `research` branch for exploratory campaigns.

2026-12-15. Promoted disproof of Lillo and Rosas Conjecture 6.9 (`arXiv:2612.18870v1`) to `main` after independent cross-provider audit (`results/bonsai-trees/OPUS_AUDIT.md`, 74/74 checks passing).

2026-12-15. Promoted disproof of Kourovka Notebook Problem 20.52 (D. MacHale, least missing multiplier `m = 16,384`) to `main` after independent cross-provider and GAP audit (`results/kourovka-20-52/OPUS_AUDIT_20_52.md`, 24/24 checks passing).

2026-12-15. Promoted proof of Kourovka Notebook Problem 20.51 (D. MacHale, every odd `t > 3`) to `main` after independent cross-provider audit (`results/kourovka-20-52/OPUS_AUDIT_20_51.md`, 20/20 checks passing, with multi-hour C++ sweeps verified by code audit and sampling).

2026-12-15. Upgraded Lillo and Rosas Conjecture 6.9 disproof to `formal-complete` on `main` with a full Lean 4 formalization (`lean/Bonsai69/`, 3,211 lines, `leanprover/lean4:v4.34.1`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), proving `¬ LilloRosasConjecture6_9`, the 134-vertex adjacent-rooting witness, and both infinite families (`134 + 18k` and all `n >= 164` with `n = 2 mod 6`).
