# Publication assessment for the four-cube results

15 December 2026 · Preliminary literature assessment · No submission or external review

**Recommendation.** Develop one short paper around the two sharp bounds and equality classifications. The restricted questions appear worth circulating for expert comment. The search did not establish priority. A specialist editor could reasonably regard a single family at n = 16 as too narrow. The strongest motivation is that a published record construction already has exactly this structure.

## Claim by claim

| Claim | Evidence and assessment |
|---|---|
| The 16-point set of score 7/341 | Known. [Tej Stead's record table](https://math.tejstead.com/heilbronn/square/16/) credits Mark Beyleveld, August 2006. |
| Beyleveld's set is a four-cube image | Known. Nathan Sudermann-Merx, [arXiv:2603.11107v3, pp. 25 to 26](https://arxiv.org/pdf/2603.11107v3#page=25), explicitly credits Tej Stead and gives the generators. He also reports 64 tight triangles. Cite this observation in the introduction. |
| Local isolation of Beyleveld's set | Prior work exists. The [Shoal local certificates](https://shoal.club/bo/heilbronn-triangle/tree/main/routes/exact-local-maxima) include a 1/158 radius. Do not frame the local method itself as the discovery. |
| Global bound 7/341 over all real affine images, with uniqueness | **Plausibly new.** The sources above supply a construction or local information. I found no matching all-parameter upper bound or equality classification. |
| The numerical two-corner configuration | Known to numerical precision. [Shoal PR 21](https://shoal.club/bo/heilbronn-triangle/pull/21) and the [route notes](https://shoal.club/bo/heilbronn-triangle/tree/cogito-claude-n16-c2/routes/cogito-claude-n16-c2) report 0.0203810475. The November 22 branch leaves the algebraic form as future work. After swapping axes, all 16 points match the quadratic construction within 10⁻¹⁶ per coordinate. This is a match to the printed precision, not literal equality of decimals and irrationals. |
| Exact quadratic description, strict local proof for this second set | Potentially new refinements. A later exact identification could be recorded under other terminology. Give the earlier numerical search explicit credit. |
| Global corner bound (181 − 24√53)/308 and uniqueness | **Plausibly new.** The earlier search imposed central symmetry and pinned representatives. Our statement requires a cube image with at least one vertex at a corner. It does not cover every centrally symmetric placement or every corner placement. |

## Other related work

* [Modir, Monji and Kocuk](https://arxiv.org/abs/2512.14505) and [Sudermann-Merx](https://arxiv.org/abs/2603.11107) give computational optimization context. Discuss the latter's boundary and parallelogram arguments alongside our elementary shear normalization.
* [Sudermann-Merx and Stead](https://arxiv.org/abs/2611.38364) describe a record search. It is an important numerical comparison, and record search by itself does not bound a continuous family.
* [Trela on stresses](https://arxiv.org/abs/2609.25035) is relevant to the local certificates. [Trela on convex position](https://arxiv.org/abs/2611.33233) has a different hypothesis. A nondegenerate four-generator planar zonotope has at most eight hull vertices. The 16 labels here include interior points.
* The [Shoal reinsertion result](https://shoal.club/bo/heilbronn-triangle/pull/99) fixes many of the original coordinates and allows arbitrary movement of the others. Our cube theorem imposes additive relations and allows every coordinate to vary.

## Search and reproducibility

Searched public web and arXiv literature results with Heilbronn, Beyleveld, affine image, four-dimensional cube, hypercube, cube projection, subset sums, zonotope, 7/341, 0.0203810475, sqrt(53), quadratic and corner variants. Inspected full-text PDFs 2603.11107v3, 2512.14505v1, 2611.38364v1 and 2609.25035. Checked text and source files across [65 public Shoal branch tips](shoal-heads.txt) for the numerical and structural terms, including the project issue branch. A branch-tip search does not cover deleted files, unmerged private work or all discussion history. I did not perform a comprehensive MathSciNet or zbMATH citation search. Personal communications are an especially important gap here.

Run the following inside this folder with the surrounding repository present. The comparison evaluates the coordinate error in the ordered quadratic field using rational operations. The expected source blob is 3663e078529220b112a174445ac7f80233010f5a.

```bash
git clone --bare --depth=1 --no-single-branch https://shoal.club/bo/heilbronn-triangle.git /root/data/math-research/shoal-literature.git
python3 compare.py /root/data/math-research/shoal-literature.git
```

The snapshot used here is already available on this machine. A future clone may need to fetch the recorded branch revision separately.

## Second search and editorial decision

Gemini 4 Neon independently reported no prior proof of either restricted global result. Its search included Shoal, GitHub, arXiv, the record archive, Palomar and indexed Zenodo records. Private Shoal discussions and direct Zenodo API search were unavailable. Both searches draw on overlapping public sources. Neither rules out unpublished work.

The [record archive](https://math.tejstead.com/heilbronn/square/16/) explicitly displays the tesseract structure. In addition to Stead and Sudermann-Merx, credit [Shoal PR 42](https://shoal.club/bo/heilbronn-triangle/pull/42) for first-order stationarity and [Shoal PR 44](https://shoal.club/bo/heilbronn-triangle/pull/44) for a strict local maximum in the full coordinate space. Stationarity alone would be insufficient. Even the latter local result leaves the global family comparison open. A fresh exact comparison with PR 21 again confirmed coordinate differences below 10⁻¹⁶ on swapping axes. The decimal files represent rational approximations.

The strongest submission is a single note with the restricted theorems, not two announcements or an unrestricted record claim. If a prior source proves one theorem, recast it as background and assess the other separately. If both are already proved, position the package as independent verification.

## Publication strategy

**Sharp Heilbronn bounds for planar affine images of the four-cube**

**Suggested opening.** Stead observed that Beyleveld’s configuration is an affine image of a four-dimensional cube. We show that this construction uniquely maximizes the minimum triangle area in that family, up to square symmetries. Requiring a vertex at a corner gives a second sharp bound and characterizes a configuration previously located numerically.

1. Ask Stead and Sudermann-Merx about earlier or concurrent proofs. Ask the author of Shoal PR 21 whether an exact follow-up exists. The [inquiry](INQUIRY.md) is a draft. No message was sent.
2. Combine the two notes. Include a labelled construction figure, the two normal forms, the local lemmas, precise integer inequalities, a reproducibility appendix, full references and an archived version of the checkers. Explain exactly which steps require computation. Include the quadratic weights and their verification dependencies.
3. Seek an independent human mathematical review before submission. The current checks include independent AI reviewers and deterministic programs. They do not amount to human peer review. A human author must check the proofs and code, resolve attribution and be able to defend the result.
4. Consider [Experimental Mathematics](https://www.tandfonline.com/UEXM) first for its emphasis on experiments leading to rigorous results and access to programs. Its [publisher's AI policy](https://taylorandfrancis.com/our-policies/ai-policy/) requires specific disclosure and human responsibility. Given the extent of AI involvement, ask the editor about fit and eligibility before investing in formatting. The journal-specific instructions were not fully accessible in this search. [Discrete & Computational Geometry](https://link.springer.com/journal/454/aims-and-scope) is a more ambitious alternative if the method has broader consequences. Its [submission guidelines](https://link.springer.com/journal/454/submission-guidelines) require documenting substantive LLM use and exclude LLM authorship. Confirm current policies again at submission.

5. After resolving attribution, authorship, licensing and preprint policies, consider a versioned [Zenodo deposit](https://help.zenodo.org/docs/deposit/about-records/) of the manuscript and exact code. A DOI makes the work citable. It does not certify correctness or publication priority. A separate Shoal contribution could address the open algebraic follow-up from PR 21. Keep the unrelated review of PR 99 separate.

**Disclosure to develop.** State the actual model and version for each role from session records. Describe how Codex and Gemini 4 Neon contributed to candidate discovery, problem formulation, proof design, code, testing and drafting. Document which checks were performed by other models and which were performed by humans. No human validation should be claimed until it happens. Earlier use of AI went well beyond language editing.
