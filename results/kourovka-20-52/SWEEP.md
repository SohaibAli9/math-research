# The final finite interval for class numbers

This calculation joins [FIELD.md](FIELD.md) to [SKEW.md](SKEW.md).
It uses the alternating pencil in SKEW.md, Sections 1 to 3, at lengths
6 and 7. We check the inclusive interval

$$
                 45\cdot10^{15}\le t\le9^{20},\qquad t\text{ odd}.
$$

## 1. Centers in each residue

Keep $N=9^L$, $M_1=11(N-1)/8$, $M_2=N-1$, the starting sums $A,B$
and the losses $16a,16b$ of a word in SKEW.md.
Use [sweep_words.txt](verification/sweep_words.txt), grouped by length.

| $L$ | Words | $S/N$ | Low $e$ | High $e$ | $F$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 333 | 2400 | 15500 | 450000 | 4300 |
| 7 | 405 | 4210 | 43000 | 500000 | 2800 |

Put $T=A-16S$, $z=8(B-16S)$, $U(e)=Te+z$. The checks give $T$ positive
and odd. For each row, with the displayed bounds $l,h$, consider
$[U(l),U(h-48)]$. The two intervals overlap and cover the required
range. Given any odd $t$ in such an interval, take the least integer
$e\ge(t-z)/T$ with $e\equiv1\bmod6$ and $U(e)\equiv t\bmod16$.
There is just one such progression modulo 48, by agreement modulo two.
Thus $l\le e\le h$ and

$$
                       v=(U(e)-t)/16\in[0,3T)
$$

is an integer. It is enough to check all these integers for each
$e\equiv1\bmod6$ in the row.

## 2. Intervals for a single word

For $L=6$ and $e<30000$ allow $u=-1,0,1$. Else take only $u=0$.
Use $e'=e+48u$ and $r=e'+8$. For each positive odd $f\le F$ require
$9f<r$, $\gcd(f,r)=1$ and $q=1+f(r-9f)$ prime. With $s=r-8f$
use the same scalar action as in FIELD.md, Section 5. In particular
$s,r$ are coprime and $s<r\le M_2<M_1$. By SKEW.md (2), a word gives classes

$$
 k(G)=s(A-16a)+8f(B-16b)+16(ri+s j)
$$

over the complete box $0\le i\le M_1$, $0\le j\le M_2$. Put

$$
 c=(A-B)/2-8(a-b),\qquad
 O=(a-S)e'+8(b-S)-3uT+(f-1)c.
$$

Subtracting the starting class count from $U(e)$ gives $16 O$.
The term $-3uT$ accounts for $(U(e)-U(e'))/16$. Since the bounded
two-integer lemma of FIELD.md, Section 5, permits even the smaller
endpoint margin $(r-1)(s-1)$, it certainly permits the margin $rs$.
Consequently the following integers $v$ all work.

$$
               O-rM_1-s M_2+sr\le v\le O-sr . \tag{1}
$$

The endpoints of (1) are affine functions of $f-1$ with respective
slopes $c+8(M_2-r)$ and $c+8r$. Both are checked positive.

## 3. Checking a union of intervals

For each length the verifier sieves odd primes through $1+hF$.
This bounds every $q$ because $e'+8-9f\le e'-1$ and $e'\le h$. At each $e'$ make a
table giving, for each $x\le F$, the largest allowed $f\le x$, using
zero if none exists. Let the first integer still to be covered be $p$,
initially zero.

For every word and allowed $u$ compute the largest $f$ for which the left endpoint
of (1) is at most $p$, by integer division using the positive slope
and then the table. Skip a word if there is no such $f$. Among the
remaining words use the largest right endpoint. If this is less than
$p$ the computation fails. Otherwise the entire interval from $p$
through that endpoint is covered. Continue one integer after it until
$p\ge3T$. The induction proves coverage of every needed integer, even
if the intervals are not ordered by the words.

The long endpoints $U(e)$ are calculated in Python integers. The C++
calculation uses only differences from $U(e)$ in units of 16.
It bounds $a,b,S$ by $3\cdot10^{10}$, $A-B$ by $2\cdot10^{11}$,
$F$ by 4300 and the largest $e$ by 500000, well inside signed 64-bit
range for every intermediate result.

Run the following from the verification directory, with `OUT` set to
an output directory outside the checkout.

```bash
g++ -std=c++20 -O3 -march=native sweep.cpp -o "$OUT/sweep"
python3 -u sweep.py "$OUT/sweep"
```

The [Python driver](verification/sweep.py) computes every word's
losses from ranks, checks the overlap and provides an independent
single-target search by trial division. The [C++ program](verification/sweep.cpp)
supplies the complete interval calculation. The witness function
returns a word, both digit integers, $q$ and $f$.
