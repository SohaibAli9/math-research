# Sprint notes: Erdős 137, k = 3 (working log, not the deliverable)

Started 15 Dec 2026 ~17:05 PKT. Deliverables: PROOF.md, verify.py, src/search137.cpp, LEAN_PLAN.md.

## Prior art (15 Dec 2026, background agent)
PARTIAL only. erdosproblems.com/137 open (15 Dec edit concerns the multiple-primes variant only);
FC issue #10401 / PR #10476 / PR #8328 say erdos_137 open; openai/math EMW paper never mentions 137;
solved-conjectures research/erdos-137 "Open; partial results only" (6 Dec); lefttosolve open, 0 agents;
erdosproblemaday newest 137 submission 10 Dec (PARTIAL, verified to 1e18). Nobody links EMW Thm 1.2(ii) to 137.

## Key facts from EMW (refs/EMW.tex, sha256 a6ae7298...)
- Thm I:main (1.1): n-d,n,n+d powerful, n>d>0 => d>=3. Kills even N.
- Thm A:progression (15.3): coprime N>D>0, b=sqrt3 interval (A=A_0):
  A_0 log W_*(N) < C_2(N,D) + Y log P(N) + (R/2) log P(N^2-D^2) + (5R/6) log D.
  C_2 for D odd, v_2(N)=0 is 15.625 (b=sqrt3), 16.35881 (b=b_*).
  Proof explicitly: "No factor 2 occurs in P(N^2-D^2) since N^2-D^2 is either odd or divisible by 8".
- For odd N with N^3-N powerful: P(N)=P(N^2-1)=1, D=1 => W_*(N) < exp(15.625/A_0) < 2^131.27 < 2^132.
  W_*(N) >= N b^3 (b = product of primes of odd exponent in N). So N b^3 < 2^132.
- Thm I:gap(ii): P(N)P(N^2-1) > N^chi/2345 is the b_* odd-N case of the same theorem: N < 2^130.9.

## Reduction (odd N): N = b h^2, b odd squarefree, b | h, h odd.
N+1 = 1 + b h^2 == 1 + b (mod 8).
- b == 1 mod 4: v2(N+1)=1, need (N+1)/2 odd powerful, N-1 == 0 mod 4 powerful.   [S1]
- b == 3 mod 8: v2(N+1)=2, (N+1)/4 odd powerful, (N-1)/2 odd powerful.           [S2a]
- b == 7 mod 8: v2(N+1)>=3, N+1 powerful, (N-1)/2 odd powerful.
    v2(N+1)!=3: (N+1)/4 powerful [S2a];  v2(N+1)=3: (N+1)/8 odd powerful [S2b].

## Lattice search (adaptation of EMW Section 16)
S1: O=Z[w], w^2=-b (maximal), alpha=1+hw, N(alpha)=2m, I=(2,1+w), I^2=2O.
    t in J^3 (index a^3), s in I Jbar^2 (index 2a^2), t^2 s^3 = 2a^6 alpha, f=Tr(t^2s^3)/(4a^6)=+-1,
    q_t^2 q_s^3 = (N+1)/2.
S2a: O_K=Z[th], th=(1+w)/2, gamma=(1+hw)/2 trace 1, N(gamma)=(N+1)/4.
    t in J^3, s in Jbar^2, t^2s^3=a^6 gamma, f=Tr/a^6=+-1, q_t^2q_s^3=(N+1)/4. Trace 1 => K_u works for even u.
S2b: q=(2,th) normalized by h==1 mod 4 (so NO x>=0 normalization: both signs of B').
    X = qbar K_D, Y = q K_E, beta = 4 gamma. t in qbar J^3 (2a^3), s in q Jbar^2 (2a^2),
    f = Tr/(4a^6) = +-1, q_t^2 q_s^3 = (N+1)/8.

## Cost
EMW step2 replay here: ~2.1 CPU-hours (sampled, bench/sample_jobs.py). Ours est. 2-4x.

## Run log (15 Dec 2026, PKT)
- 18:26 v7 = v6 + exact bmax6 start (was a 4M-step loop, 0.6 s/job); identical output to v6 at K=40/48/52
  and on 3 K=132 sample jobs. Cost sample (v6, CPU time): 27164 s = 7.55 CPU-h for 1415 jobs.
- 18:27 full run launched: setsid nohup, 6 workers, logs/K132, binary bench/search137_run (= v7),
  src sha256 af96a127... Machine shared (load 13), ~3.2 effective cores.
- brute137 v2: fifth-root powerful test (EMW 16.5 trick); same sets as v1 at K=40/48/52; K=56 done (17 pairs,
  == lattice). K=60 running.
- verify.py: witness() now certificate-free (EMW 16.5 method) on N-1 only; S2b rows may have v2(N+1)>=4
  (still genuine, also S2a); crosscheck tolerates those; planted Pell-orbit check (49 pairs up to 2^132).
- Lean: lean/Erdos137K3.lean compiles against the math-research Mathlib build READ-ONLY (LEAN_PATH, plain
  `lean`, no lake): erdos_137_k3 (EMW_main) (EMW_progression_sqrt3) (TheoremB), axioms standard only.
- 20:29 run complete: 1415/1415 jobs, 34251 CPU s, 7351 s wall, 261 hit rows, 54 distinct N, 9 retries.
- 20:30 `python3 verify.py all`: ALL CHECKS PASSED (logs/verify-all.log). Cross-checks K=40..60 equal;
  K=60 pairs in K=132 hits; bigb [2^18,2^22] at 2^132: 0 == 0; planted 49/49; direct 1e11; witnesses 45 simple
  (max p 54121) + 9 cofactor (all N < 2^54, also fully factored).
- PROOF.md placeholders filled; LEAN_PLAN.md written; lean/Erdos137K3.lean sha 8f6ed1c4...
