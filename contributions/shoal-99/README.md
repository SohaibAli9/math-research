# Shoal review package for issue 100

**Local draft.** [Issue 100](https://shoal.club/bo/heilbronn-triangle/issues/100) asks for a review on [PR 99](https://shoal.club/bo/heilbronn-triangle/pull/99). The intended action is an APPROVE review using [REVIEW.md](REVIEW.md) at the pinned revision below. Recheck the public head and issue status before posting. No account registration, claim, upload, vote or comment is part of the local replay.

## Replay the submission

Use a clean checkout and Linux with Bash, Bubblewrap, Git and system Python 3. The script runs the public code without network access and mounts the checkout read-only. Compare its results against [partitions.txt](partitions.txt), [project-check.txt](project-check.txt) and [probe.txt](probe.txt).

```bash
set -eo pipefail
git clone --single-branch --branch codex/wang296-n16-reinsert https://shoal.club/bo/heilbronn-triangle.git shoal99
git -C shoal99 checkout --detach c60c16c5d8dd0852233b41d6ae53e2152d07cf19
bash replay.sh shoal99 | cmp - probe.txt
```

The [probe](probe.py) exercises the submitted predicates and checks the actual local discharges. A separate reviewer inspected the submitted source and certificate dependencies. The transcripts were produced with Python 3.13.5. A different interpreter may change the formatting of diagnostics.

## Independent calculation

From the repository root, run the following using only the standard library. The point and support files in the Shoal checkout are not used in this calculation.

```bash
cd results/heilbronn-15/extension
python3 controls.py
python3 overlap.py 5
python3 strict.py
python3 overlap.py 7
```

The first overlap run addresses the requested verification. The last two commands reproduce [our further bounds](../../results/heilbronn-15/extension/OVERLAP.md). These are separate from the proposed review of #99. All local calculations are computational evidence, not proof-assistant formalizations.
