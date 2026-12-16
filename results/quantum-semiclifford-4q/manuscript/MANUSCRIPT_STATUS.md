# Manuscript status: C_5(4) ⊆ GSC(4) for *Quantum*

Date: 2026-12-17 (PKT). Author: Sohaib Ali (independent researcher, `sohaibali999@gmail.com`, ORCID `0009-0008-1829-9027`). Archived repository DOI: `10.5281/zenodo.25304086` (`v2026.12.1`, commit `f3742a7`).

## Files

| File | Purpose |
| --- | --- |
| `paper.tex` | Manuscript, `quantumarticle` class (`unpublished` option, 11pt, one column) |
| `refs.bib` | Bibliography (15 entries), style `quantum.bst` |
| `paper.bbl` | Generated bibliography, kept for arXiv upload |
| `paper.pdf` | Compiled manuscript, 30 pages |
| `build.sh` | Clean build: pdflatex, bibtex, pdflatex twice |

Build: `./build.sh` (TeX Live 2025 from Debian, with `texlive-publishers` for `quantumarticle`).

## Build checks (last run)

- Exit code 0. No LaTeX errors, no undefined references or citations, no `??`.
- No overfull boxes. BibTeX reports no warnings. Every entry has a DOI, an arXiv ID or a URL, except the De Cannière thesis, which carries `nolink = {}`.
- Zero U+2013 and U+2014 characters in `paper.tex`, `refs.bib` and the PDF text. `--` appears only in two bibliography page ranges and in LaTeX comments.
- All pages were rendered and inspected. Tables 2 to 6 are pinned in place with `[H]`, and Table 1 floats to the top of page 4.

## Structure

1. Abstract, Introduction: background, Conjecture 2, Main Theorem 1, Main Theorem 2 (Theorem F with Corollary F2), trust base (T1) to (T3) (audit note N5), Table 1 (verification status).
2. Preliminaries: definitions, conductor proposition quoted as stated (N2), top Galois action lemma, flag type and shadows, Table 2 (Wang and Zhang results used, by statement and location).
3. Structural tools: Theorem A, Corollary A1, Theorem B, Corollary E1, Lemma P, pattern realizability, Theorem E (Lemmas N and M, computation).
4. Theorem F: Lemma S, Lemma F (Steps Q, R, K, D, W and the converse), Table 3, Theorem F, Corollary F2.
5. Case (i): the Pauli pair endpoint, all three conductors m = 2, 3, 4 (N2, N3).
6. Case (ii): the one-control case, including the proof that D commutes with Z (N1), the quadratic case and the cubic case (8,192 (L, D) configurations).
7. Proof of Main Theorem 1 with explicit dependencies.
8. Verification: Table 4 (the nine Lean theorems), Table 5 (exact computations), audit, reproducibility.
9. Discussion: Table 6 (coverage), open problems (R1) and (R2) for k ≥ 6.
10. Acknowledgments and AI methodology statement. References.

## Fidelity decisions

- **Citations of Wang and Zhang.** The sprint reports cite the paper by LaTeX label. The manuscript cites by statement plus section or appendix location in arXiv:2610.06402 (for example "App. C"). Theorem numbers were not printed. Counting environments in `paper_src/x/WZ.tex` gives a numbering that disagrees with a note in REPORT.md (which calls `fib-sharp-small` "Proposition 10"; the source has it as a theorem in Appendix G). Check against the published arXiv PDF before adding numbers.
- **Bibliography.** Entries for prior work are transcribed from Wang and Zhang's `WZ.bbl`, with initials as given there. Journal-article titles absent from that file were added from standard knowledge (Gottesman-Chuang, Zeng-Chen-Chuang, Pllaha et al., Anderson, Cui-Gottesman-Krishna). The Beigi-Shor DOI (10.26421/QIC10.1-2-4) and arXiv ID (0810.5108) were verified online. The De Cannière thesis (KU Leuven 2007, cited in F31_REPORT.md) was verified online. Lean 4 (CADE 28) and Mathlib (CPP 2020) are standard citations. The repository URL `https://github.com/SohaibAli9/math-research` was confirmed public (HTTP 200).
- **Lemma P proof.** The hand proof is complete for the same-label cases at every n, and for the distinct-label cases at n = 2, which is the case Theorem E uses. The all-n statement is credited to the Lean theorems. The paper says this explicitly.
- **Theorem F's dependence on Theorem E.** The flag-type conclusion at level k uses Theorem E at levels below k. Theorem F at levels ≥ 6 therefore inherits the level-6 symbolic μ_32 computation (single symbolic implementation; the μ_32 matrix run was not completed). Both the remark after Theorem F and Table 1 say so.
- **Audit notes N1 to N6** are incorporated: N1 (Section 6.1), N2 (Proposition 2.2 and the inputs of Section 5), N3 (monomial form named for the root-of-unity ratios), N4 (no stale "open" claims), N5 (trust base in the introduction and Section 7), N6 (k ≥ 6 stated as open throughout).

## Items for the author to confirm before submission

1. **AI methodology statement (updated Dec 17).** Preserves the factual AI-use disclosure and computational scope matching Table 5 and `OPUS_ADVERSARIAL_AUDIT.md` (two-implementation level-5 Theorem E enumeration, from-scratch audit reruns of Cases (i)/(ii) and Lemma F, and external input (T1) not rerun), and closes with the author-approved accountability line: "The author takes accountability for the content and any errors." Confirm alignment with *Quantum*'s current AI policy before journal submission.
2. **Author metadata (completed Dec 17).** Added `\email{sohaibali999@gmail.com}`, `\orcid{0009-0008-1829-9027}`, and `\homepage{https://orcid.org/0009-0008-1829-9027}`.
3. **Repository snapshot (completed Dec 17).** Pinned `@misc{Repo}` and Section 8.3 (Reproducibility) to Zenodo release `v2026.12.1` (commit `f3742a7`, DOI `10.5281/zenodo.25304086`).
4. **MSD2026 author names** have initials only (M. Marcus, S. Subramanian, M. Dall'Agnol), as in `WZ.bbl`.
5. **Optional.** The `quantumarticle` `unpublished` option suppresses the journal footer. Switch to the submission options from the *Quantum* template when submitting.
6. **Human review.** The arguments have so far been checked only by AI audits. An expert read of Sections 5 and 6 (Cases (i) and (ii)) before submission is strongly advised.

## Scope boundaries stated in the paper

- Main Theorem 1 is informal and computer-assisted. It is not formalized in Lean.
- Lean covers nine targets only: five Lemma P cases (all n), pattern realizability, and three Lemma F theorems. It uses standard axioms only, with no `sorry`, `native_decide` or `bv_decide`.
- Trust base: Wang and Zhang's Gaussian certificates (1,020 classes) and hand theorems, the CGK criterion, and Theorem E's level-5 enumeration (29,445,792 configurations, two implementations).
- Levels k ≥ 6 at n = 4 remain open.
