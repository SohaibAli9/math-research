# A rational complex parameter for the Erdős maximum-term problem

Run `python3 -I verify51.py` with Python 3.11 or later. This standalone exact calculation proves

$$
\beta(f_q)>0.58507881967451359318=:B,
\qquad \beta(f_{\rm Du})<0.58507881967451358914.
$$

Here $D=10^{24}$ and

$$
q=\frac{-191205709389592268177816-204897430980860118477991i}{D}.
$$

This changes the parameter within [He and Tang's family](https://arxiv.org/abs/2602.12217), Theorem 2.8. The comparison uses the parameters in [Du's pinned proof](https://github.com/math-optimization-problems/c51a-erdos-maximum-term-constant/blob/4a894cd8627da9c60113be42073393e28e3a53ff/lower-bound-lean/C51a/MarkovLukacsCert.lean#L16-L21) from [PR 856](https://github.com/teorth/optimizationproblems/pull/856).

## Reduction to one real polynomial

For completeness the reduction is given here. Set $K=1/|q|>1$, $\epsilon=qK$, $T_n=n(n+1)/2$ and

$$
f_q(z)=\sum_{m\ge0}q^{m(m-1)/2}z^m.
$$

Du uses coefficients $q^{m(m+1)/2}$, so his function is $f_q(qz)$. Scaling the argument by a fixed nonzero complex number scales the radius in both $M$ and $\mu$ by its modulus and leaves $\beta$ unchanged.

Supergeometric decay and nonvanishing of every coefficient give a transcendental entire function. Consecutive term magnitudes have ratio $rK^{-m}$. At $r=K^k$ the terms indexed $k,k+1$ tie for maximum. Divide by the term of index $k$, put $m=k+j$, and absorb $\epsilon^k$ into the phase $w$ of the argument. The normalized series ranges over $\sum_{j\ge-k}q^{j(j-1)/2}w^j$ with $|w|=1$. As $k\to\infty$ it converges uniformly to the bilateral series, so its maximum modulus converges as well. Pairing $j=-n,n+1$ for $w=e^{2i\theta}$ and removing the unimodular factor $e^{i\theta}$ gives

$$
P(\theta)=2\sum_{n\ge0}q^{T_n}\cos((2n+1)\theta).
$$

On each interval between successive jump radii, $\log \mu$ is affine in $\log r$ and $\log M$ is convex by the three-circles theorem. Thus the maximum of $M/\mu$ occurs at an endpoint. This proves $\beta(f_q)=1/\max|P|$.

Put $x=\cos^2\theta$. The recurrence $R_0=1$, $R_1=4x-3$, $R_{n+1}=(4x-2)R_n-R_{n-1}$ gives $\cos((2n+1)\theta)=\cos\theta R_n(x)$ by the cosine addition law. Thus the squared modulus of the truncation through 9 equals

$$
Q(x)=4x\left|\sum_{n=0}^9 q^{T_n} R_n(x)\right|^2.
$$

Both parameters have modulus below $r_*=281/1000$. The tail is at most $E=2r_*^{55}/(1-r_*^{11})$, by successive exponent gaps of at least 11. Take $C=1709171425067672191218090$. The verifier proves $C/D+E<1/B$ and checks $(C/D)^2-Q(x)>0$ on $[0,1]$.

## Exact positivity in two ways

**Python.** For power coefficients $c_i$ in degree 19 the Bernstein coefficients are $b_k=\sum_{i\le k}c_i\binom{k}{i}/\binom{19}{i}$. This follows by multiplying each $x^i$ by $(x+(1-x))^{19-i}$. The Bernstein basis is nonnegative and sums to one. Clear denominators and split at midpoints by de Casteljau averaging. Each child row has an extra common positive factor $2^{19}$ to avoid division. The 32 terminal intervals cover the entire unit interval, with maximum depth 31. Every terminal coefficient is strictly positive.

**Lean 4.36.0.** Run `lean -j1 -M650 Certificate51.lean`. The two arithmetic theorems use `decide +kernel` and no axioms. The integer calculation is independent of Bernstein subdivision. With $y=Dx$ and $Z=638040014212835629403213$, the polynomial called `gap` is

$$
G(y)=D^{109}((C/D)^2-Q(y/D)).
$$

Indeed the two parts of the sum are scaled by $D^{45}$, their squares by $D^{90}$ and clearing the substitution adds 19 further powers of $D$. Synthetic division twice at $Z$ and once at $D$ yields

$$
G(y)=a+b(y-Z)+(y-Z)^2\left(c+(D-y)\sum_{j=0}^{16} h_jy^j\right).
$$

The kernel checks $a>D|b|$, $c>0$, $h_0>\sum_{j=1}^{16}|h_j|D^j$, $0<Z<D$, the modulus bound, $E<1/D$ and $(C+1)/D\le1/B$. These inequalities imply strict positivity for $0\le y\le D$. The Lean file checks the integer computations. The polynomial interpretation, implication for real arguments and analytic reduction are conventional proofs here. An end-to-end Lean port could reuse Du's `C51a.he_tang_lower_bound` with $K=1/|q|$ and $\epsilon=q/|q|$. The existing Palomar entry covers Du's earlier value only.

## Strict witness comparison

For $t=-2.30095711576306439$, $K_0=3.5681854422336827$ take $q_0=(1-t^2+2it)/((1+t^2)K_0)$. At $x=1$ the old truncated squared modulus exceeds $(1/0.58507881967451358914+E)^2$ by exact rational arithmetic. The reverse triangle inequality proves the stated upper bound for that particular function. No optimality claim about the full family is needed.

OpenAI Codex generated the search, proof, verifier and Lean arithmetic certificate. This work awaits external review.
