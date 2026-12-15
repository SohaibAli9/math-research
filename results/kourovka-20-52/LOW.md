# The sole exception below 1,654,784

For $0<m<101\cdot 2^{14}=1\,654\,784$ the only missing multiplier
in 20.52 is $m=16\,384$. The exclusion is [PROOF.md](PROOF.md).
There is no assertion here about $101\cdot 2^{14}$ itself.

All smaller powers of two work by Section 7 of the proof. All odd
exponents work by [POWERS.md](POWERS.md). The only other exponents
that can arise here are 16, 18 and 20. When $v_2(m)=14$ and the odd
part exceeds one, the odd part has a prime divisor below 101.
It therefore suffices to realize deficiencies $2^{18}r$ for the
24 odd primes $r<101$ and for $r=4,16,64$. The remaining odd factor
is supplied by a direct product with a cyclic group.

## The certificates

The full table of 27 inputs appears at the top of
[low_multipliers.py](verification/low_multipliers.py).
Here is a precise specification independent of its search.

* A cyclic row $(d,x)$ means a semidirect product with complement
  $C_d$. In the table $d$ is 3, 5 or 9. Take $f=1$, except when
  $d=3$ and $3\mid x$, in which case $f=3$.
  For each prime power $p^a\Vert x$ with $p\ne3$ or $d\ne3$ require
  $d\mid p^a-1$, checked by trial division. Use the additive group of
  that field with a scalar of order $d$. In the exceptional case
  $3^b\Vert x$ take the additional Eisenstein factor modulo
  $(1-\omega)^{b+1}$ from Section 7.1 of PROOF.md.
  The kernel order is $fx$ and the class number of the product is
  $df+f(x-1)/d$. In the fixed-point case this follows from (4) of
  PROOF.md. All other cases are Frobenius groups.
* An extended row specifies a group $H$ with one or two cyclic
  quotients of order three and one or two ratios $x,y$. The value
  $y=0$ means the second quotient is omitted. Construct a module of
  order $fx$ for the first quotient and, when needed, $gy$ for the
  second by the preceding rule with $d=3$. The profile
  $(h,w,a,b,c)$ is checked directly by multiplication from
  [extensions.json](verification/extensions.json), as in POWERS.md.
  With $z=f(x-1)/3$ and $v=g(y-1)/3$, the order and class number are

$$
 hfxgy,\qquad fgw+zga+vfb+zvc
$$

  by the commuting-lift calculation in POWERS.md. For a single
  quotient they are $hfx$ and $fw+za$.

Every row is checked for its exact difference, hence in particular
gives a nonabelian group. Run `python3 verification/low_multipliers.py`.
The short range argument uses no group database and does not rely
on any unverified order or class number in the source literature.
