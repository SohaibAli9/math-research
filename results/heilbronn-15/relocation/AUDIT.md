# Verification notes

An independent reviewer replayed the enumeration and both rational witnesses, checked positive homogeneous denominators and convexity on the visited cells, and independently recomputed the active gradients. The counts matched 2 and 26 admissible anchor sets, 1,555 surviving groups for seven anchors, 25,416 subdivision nodes and one local exclusion.

An early attempt to exclude 13 points by subdivision alone reached the depth limit. The limit was treated as unresolved. The first local model used index 14 where the limiting point was 13. After fixing the indices the original weight cap of 1/2 failed. The maximum row sum was 0.685085334. The certificate now checks 7/10 and the proof uses that larger bound. A separate search for 12 points was replaced by a constructive rational witness. No depth-limited branch is used as evidence of infeasibility.

The program proves a statement with a strict area threshold. Equality is allowed in the bounding polygons for conservative pruning but does not qualify as a witness. No result for six anchors, unrestricted optimality, or priority is claimed. This is a checked computational argument, not a proof-assistant formalization.
