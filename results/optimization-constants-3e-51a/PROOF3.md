# A finite improvement for the unnormalized single-set sum-difference exponent

The construction adapts [Carson Olafson's projected semigroup](https://github.com/carson-olaf/c3e-projected-semigroup-bound/tree/b11c5e3fc54dce67422aff1229b50216c36111f0). All decimal numbers in the proof denote exact rationals. Run `python3 -I verify3.py` with Python 3.11 or later. No data files or third-party packages are needed.

## Statement and construction

Write $S=\langle 4,5\rangle=\mathbb N_0\setminus\{1,2,3,6,7,11\}$. This follows by checking through 15, then adding 4. Set

$$
(a,b)=(16081466450610438,16088727277398987),\quad
t=10^{-17},\quad R=1.2725583638973314.
$$

A digit is any $71s+72u$ with $s,u\in S\cap[0,200]$, at cost $as+bu$. Multiple representations are allowed. Take $N=10^{30}$, $Q=57201$ and

$$
L=122940603052782312010573486150015532681918837241.
$$

Let $A$ consist of all integers $\sum_{i=0}^{N-1} d_i Q^i$ obtainable using these digits with total cost at most $L$. It contains zero and 284. We prove

$$
\log|A-A|-R\log|A+A|>1.2\cdot10^{-16}N.
$$

This implies $C_{3e}>R$. Section 4 also proves the strict upper bound $1.2725583638973312$ for the ratio of Olafson's previous specific finite set.

## 1. Two elementary counting bounds

Digits lie in $[0,B]$ with $Q=2B+1$. The sum range $[0,2B]$ and difference range $[-B,B]$ each give injective word maps by reduction modulo $Q$ and induction.

For either sign, if every possible label $d$ is assigned a nonnegative cost $c_d$ no larger than the combined cost of any pair producing it, a set of such words obeys

$$
\log|A\pm A| \le 2hL+N\log\sum_d e^{-h c_d}\qquad(h>0).
$$

Indeed each realized word has weight at least $e^{-2hL}$, and the sum over all label words factors. Extra labels are harmless.

Conversely, take $k$ distinct labels with actual paired witnesses and combined costs $c_d$, with zero witnessed by two zeros. Let $m_d>0$ be lower bounds on $e^{-h c_d}$, with $m_0=1$, and $M=\sum m_d<32$. In our two applications the lower bounds are positive even at the largest cost. Round $Nm_d/M$ down to integers, or down to even integers, and put the remaining count at zero. Write $n_d$ for the resulting counts and $2H=\sum n_dc_d$. We arrange for both sides to have cost $H\le L$ for every permutation. Thus all $N!/\prod n_d!$ words are realized distinctly.

For $p_d=n_d/N$, the type has probability at least $(N+1)^{-k}$ in $N$ independent draws with law $p$. In fact it is a mode among at most $(N+1)^k$ types. In any other positive-probability type, moving one count from an index above $n_i$ to one below $n_j$ increases its probability by the factor $m_i' n_j/((m_j'+1)n_i)>1$, where $m'$ denotes that type. Hence the log count is at least $-N\sum p_d\log p_d-k\log(N+1)$, with zero terms omitted.

For $d\ne0$, $p_d\le e^{-hc_d}/M$. Also $p_0 M\le1+2kM/N$ so $p_0\log(p_0 M)\le64k/N$. Since $N+1<2^{100}$, we obtain

$$
\log|A\pm A|\ge 2hH+N\log M-164k.
$$

## 2. New set

For sums, enumerate all $i,j\in S\cap[0,400]$ and retain the least $ai+bj$ per label $71i+72j$. Additive closure guarantees coverage. The verifier upper bounds the resulting partition sum at $h=t$ by $Z$.

For differences enumerate $-200\le i,j\le200$. Put $v_i=\min\{v\in S:v+|i|\in S\}$ and $w_i=|i|+2v_i$. The pair $(v_i+|i|,v_i)$ in either order gives the requested signed difference. The verifier checks the digit cap. For each label $71i+72j$ retain the least $aw_i+bw_j$. Use opposite pairs for opposite labels, breaking ties on the positive side and reversing on the negative side. At $h=Rt$ the lower masses are symmetric, so the integer counts for opposite labels agree. Their costs on each side are exactly $H=L$. The program finds $k=52231$, with 45983 occupied labels, $n_0=36775416976313880795146779928$ and 51373 relaxed sum labels. It checks

$$
\log M-R\log Z-164k/N>1.2\cdot10^{-16}.
$$

The cost terms cancel by the choice of tilts.

## 3. Arithmetic

For a coordinate exponent $0<x<1$, truncate the alternating series for $e^{-x}$ through degrees 39 and 40, respectively. Round outwards on scale $P=10^{48}$. Generate the powers through 400 by repeated multiplication with outward integer division. Products of two table entries divided by $P^2$ enclose each mass. The lower entries remain positive since the coordinate exponent is below 0.21 and the powers are at most 400. All rounding and counting uses integers.

For $x\ge1$, remove powers of two to reduce to $1\le y\le2$. For both $y$ and 2, put $z=(y-1)/(y+1)$. Sum $2\sum_{i=0}^{31}z^{2i+1}/(2i+1)$ and enclose the remainder in $[0,2z^{65}/(1-z^2)]$. The checks use exact fractions. The comparison constants are read directly from the source.

## 4. Upper bound on the old set's actual ratio

Use Olafson's $B=13104$, $Q=26209$, $N=10^{24}$, $L=16933370200635035117298054925$, $(a,b)=(2215,2216)$, and digits $71s+72u\le B$ with $s,u\in S$. For this section put

$$
t=0.00007260256000625444309008149,\qquad R_0=1.2725583638973312.
$$

Every old coordinate has $s,u\le184$. For an **upper bound on differences** use all signed $i,j$ through 184 with $|71i+72j|\le B$, minimizing $aw_i+bw_j$ as before, allowing even pairs beyond the old digit cap. The cost is a lower bound since the smaller coordinate in each actual pair is at least $v_i$ or $v_j$. Denote the partition upper bound at $R_0t$ by $D$.

For a **lower bound on sums** take $i,j\in S\cap[0,400]$. Define $g(i)=\min_{l,i-l\in S}\max(l,i-l)$. Keep only pairs satisfying $71g(i)+72g(j)\le B$. The two minimizing splits give actual old digits, each within the cap. Retain the cheapest pair per sum. Round counts down to even integers at tilt $t$, assigning half of every nonzero label's occurrences each orientation. The two sides have identical cost $H$ and the zero remainder needs no budget. The program finds $k=22831$ and $L-H=4309183696$. With $M$ now the lower mass sum for these sum labels, it checks

$$
R_0\big(\log M-164k/N-2t(L-H)/N\big)-\log D>5\cdot10^{-16}.
$$

The counting bounds give $R_0\log|A_{\rm old}+A_{\rm old}|-\log|A_{\rm old}-A_{\rm old}|>5\cdot10^{-16}N$. This comparison does not assume the previous lower estimate was tight.

## Provenance

OpenAI Codex generated the search, proof and verifier. This is a local computational proof awaiting external review. No registration or third-party confirmation is claimed.
