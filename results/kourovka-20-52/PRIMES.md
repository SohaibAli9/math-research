# From prime targets to every odd class count through 100 billion

**Theorem.** Every odd $5\le t\le100\,000\,000\,000$ is the number of
conjugacy classes of a finite nonabelian group of odd order.

The proof of [FINITE.md](FINITE.md) reduces the entire odd class-count
question to prime targets $t>3$ and the example with nine classes.
For each prime target considered here the program searches for an odd
prime $d<t$ for which $q=1+d(t-d)$ is prime. The semidirect product
of the additive group of the field with $q$ elements by an order-$d$
scalar has exactly $t$ classes.

## 1. Partitioning the prime targets

[prime_targets.cpp](verification/prime_targets.cpp) checks
$t\le2^{20}$ directly using ordinary Eratosthenes and the test in
Section 3. Above that bound put $W=210$ and use the 48 residues
$a$ modulo $W$ coprime to $W$. Every prime target in the larger range
belongs to exactly one. For each such residue take the least
$t_0>2^{20}$ in that residue and write $t=t_0+Wi$ for $0\le i<n$,
where $n$ counts the entries up to the inclusive bound.

In each progression the program first sieves the targets themselves
and discards exactly the composites. A remaining bit means a prime
target still needing a witness. In order of increasing odd prime
$d<8192$ we try $q=1+d(t_0-d)+Wd i$. If the constant is not coprime
to 210 every such $q$ is composite. Otherwise apply Section 2 to remove
exactly the bits with prime $q$. Once the remaining list is sparse,
finish each target individually by Section 3, continuing with the
next prime $d$. For large targets every candidate tested satisfies
$d<t$. Any uncovered target stops the run with an error.

## 2. An exact linear sieve

During both dense stages we need the composite indices in a list
$b+si$ with $\gcd(b,s)=1$. This condition in the second stage also
uses $1+d(t_0-d)\equiv1\bmod d$. The program checks
$b>\sqrt{b+s(n-1)}$. Hence no prime up to that square root is
itself a member of the list.

For each prime $r\le\sqrt{b+s(n-1)}$ that does not divide $s$, mark
the progression starting at the least nonnegative representative
of $-b s^{-1}\bmod r$, with step $r$. The program checks the initial
congruence for every prime. There is no strike if $r\mid s$.
By the least-prime-factor test the marks give exactly the composite
members. The last incomplete machine word is masked explicitly.

For small primes the masks have period $r$ in 64-bit words. A stored
tile has length a multiple of that period and the starting phase for
each block is its global word index modulo $r$. Larger primes retain
the next strike index. The block size is $2^{20}$ bits. For the bound
$10^{11}$ all indices and the next strike beyond a block fit within
32 bits. Indeed $n<4.77\cdot10^8$ and every striking prime is below
$3\cdot10^7$. All candidate values are below $2^{50}$.
The inverse calculation uses signed 64-bit arithmetic. Modular
multiplication in Section 3 uses an unsigned 128-bit intermediate.

## 3. An elementary primality certificate for sparse targets

For a candidate $q=1+d(t-d)$ the entire factorization of $q-1$
is known from $d$ and trial division of $t-d$. The program requires
for each distinct prime $r\mid q-1$ some base $a$ satisfying

$$
 a^{q-1}\equiv1\bmod q,\qquad
 a^{(q-1)/r}\not\equiv1\bmod q.
$$

Indeed $a$ is a unit of order dividing $q-1$. Its order contains the
full $r$-part of $q-1$. Lagrange's theorem applied to the group of
units now gives $q-1\mid\varphi(q)$, whence $q$ is prime. Different
bases may be used for different prime factors. A failed Fermat test
with a positive base below $q$ rules out primality. Small divisors
are also checked before the certificate search. If the short base
list is inconclusive, or if $q<10000$, ordinary trial division decides
the result. The prime list reaches at least
$\max(2^{20},\sqrt{8192\cdot10^{11}+1})$ in the full run.

## 4. Independent checks

[check_targets.py](verification/check_targets.py) counts all primes
through $X=10^{11}$ by a separate calculation. For each
$v=\lfloor X/i\rfloor$ retain a count of the integers from 2 through
$v$ not removed yet. This set of endpoints includes every integer
through $\lfloor\sqrt X\rfloor$. Initially the count is $v-1$.
For primes $p$ in increasing order through $\sqrt X$, the composite
multiples with least prime factor $p$ are $p m$ where $m\ge p$
survived the earlier stages. In descending order of $v\ge p^2$ subtract
the old count at $\lfloor v/p\rfloor$ minus the count at $p-1$.
The endpoints are closed under this operation whenever the quotient
is positive. The difference between the counts at $p$ and $p-1$
before the update identifies a prime $p$. At the end the count at
$X$ gives $\pi(X)$. Remove 2 and 3.

The same checker compares the 48 progressions and the small initial
range with direct enumeration on a smaller interval. It also checks
each recorded maximum by trial division of the target and the
candidate primes, including the failure of every smaller eligible
complement for that displayed example.

## 5. Result and receipts

The two runs checked 4,118,054,811 prime targets above three, with no
misses. The numerically largest least prime complement was 3079, first
required for $t=99\,173\,328\,431$. The corresponding $q$ is
305354668758809 and the group order is 940187025108372911. Independent
prime counting gives $\pi(10^{11})=4\,118\,054\,813$.
The two disjoint [first](verification/prime_targets_0.txt) and
[second](verification/prime_targets_1.txt) logs include 8,920,675
targets finished by the sparse step, besides the direct initial range.

This proves 20.51 for **every odd $5\le t\le100\,000\,000\,000$**.
Indeed a prime divisor $p>3$ gives a witness for $p$ which can be
multiplied by $C_{t/p}$. If there is no such divisor then $9\mid t$
and the group with nine classes in FINITE.md suffices. This argument
does not assert the stronger prime-pair claim for every composite target.

To reproduce, set `OUT` to an outside-repository directory.
The two shards can run sequentially.

```bash
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wconversion -Werror -pedantic verification/prime_targets.cpp -o "$OUT/targets"
"$OUT/targets" 100000000000 0 2 > "$OUT/part0.txt"
"$OUT/targets" 100000000000 1 2 > "$OUT/part1.txt"
diff -u verification/prime_targets_0.txt "$OUT/part0.txt"
diff -u verification/prime_targets_1.txt "$OUT/part1.txt"
python3 verification/check_targets.py "$OUT/targets"
```

The checker can also run without an argument to inspect the supplied
receipts and independently verify the total and the recorded largest
least complement in each progression. The tests with an executable
add comparisons with direct enumeration through 10,000,001 using
1, 2 and 7 shards.
