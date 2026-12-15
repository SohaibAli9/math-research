#!/usr/bin/env python3
"""Independent referee audit of the claimed disproof of Conjecture 6.9 in
A. Lillo and M. Rosas, "Record partitions determine rooted forests: a
Hopf-algebraic approach", arXiv:2612.18870v1 (paper.tex lines 1448-1450).

Written from scratch from Section 2 of the paper (paper.tex lines 263-276),
without reusing verify.py, audit.py or identity.py:

  * the ancestors of v are the OTHER vertices on the path from v to the root,
    and the depth is d(v) = 1 + #ancestors, so the root has depth 1;
  * v is a record when L(v) > L(u) for every ancestor u, so every root is one;
  * every edge joining a record to its parent is deleted (records of the
    original labeling); the connected components are the bonsai trees;
  * N_m counts the bonsai trees with m vertices and E_m = E[N_m] for a
    uniformly random bijection L: V -> {1, ..., n}.

Three exact methods are implemented and each is validated against literal
brute force over all n! labelings of every rooted tree with n <= 7:

  (a) subtree/boundary enumeration: the bonsai of v equals a fixed rooted
      subtree S of sub(v) with |S| = m and b boundary children exactly when
      L(v) beats its d-1 ancestors and the m-1 other members of S and loses
      to the b boundary vertices, probability (d+m-2)! b! / (d+m-1+b)!;
  (b) the hook sums of Corollary 7.7 / Section 8(a) of the paper followed by
      triangular inversion of H_j = sum_m C(m, j) E_m;
  (c) formula (1) of PROOF.md, E(z) = int_0^1 D(pz, 1-p) dp/p, with the P and D
      recursions exactly as written there.

Standard library only, one process, deterministic (fixed seeds).

    python3 -I verification/opus_independent_audit.py                 # main audit
    python3 -I verification/opus_independent_audit.py --n8            # + brute force n = 8
    python3 -I verification/opus_independent_audit.py --all-rootings  # + every root of the witness
    python3 -I verification/opus_independent_audit.py --deep          # + direct symbolic-K expansion
    python3 -I verification/opus_independent_audit.py --crosscheck-tsv  # compare with expectations.tsv
    python3 -I verification/opus_independent_audit.py --mutants       # seeded bugs must be caught
"""

import argparse
import itertools
import json
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAILURES = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAILURES.append(msg)
    return cond


# ---------------------------------------------------------------------------
# Rooted trees given by parent arrays (parent[root] = -1)
# ---------------------------------------------------------------------------

def children_of(parent):
    ch = [[] for _ in parent]
    roots = []
    for v, p in enumerate(parent):
        if p == -1:
            roots.append(v)
        else:
            ch[p].append(v)
    if len(roots) != 1:
        raise ValueError("expected exactly one root")
    return roots[0], ch


def topdown(root, ch):
    order = [root]
    for v in order:          # the list grows while it is scanned
        order.extend(ch[v])
    return order


def depths_of(parent):
    root, ch = children_of(parent)
    d = [0] * len(parent)
    d[root] = 1
    for v in topdown(root, ch):
        for c in ch[v]:
            d[c] = d[v] + 1
    return d


def subtree_sizes(parent):
    root, ch = children_of(parent)
    size = [1] * len(parent)
    for v in reversed(topdown(root, ch)):
        for c in ch[v]:
            size[v] += size[c]
    return size


def canon(parent):
    """AHU canonical code: equal iff the rooted trees are isomorphic."""
    root, ch = children_of(parent)
    code = [None] * len(parent)
    for v in reversed(topdown(root, ch)):
        code[v] = "(" + "".join(sorted(code[c] for c in ch[v])) + ")"
    return code[root]


def reroot(adj, root):
    par = [None] * len(adj)
    par[root] = -1
    order = [root]
    for v in order:
        for w in adj[v]:
            if par[w] is None:
                par[w] = v
                order.append(w)
    if len(order) != len(adj):
        raise ValueError("graph is not connected")
    return par


def adjacency(parent):
    adj = [[] for _ in parent]
    for v, p in enumerate(parent):
        if p != -1:
            adj[v].append(p)
            adj[p].append(v)
    return adj


def all_rooted_trees(n):
    """One parent array per isomorphism class of rooted trees of order n."""
    seen = {}
    for tail in itertools.product(*[range(i) for i in range(1, n)]):
        parent = [-1] + list(tail)
        seen.setdefault(canon(parent), parent)
    return list(seen.values())


# ---------------------------------------------------------------------------
# Literal brute force over all n! labelings
# ---------------------------------------------------------------------------

def brute_force(parent):
    """Return (E_1..E_n, H_1..H_n, record-count histogram) by enumerating every
    bijective labeling and applying the paper's definition word for word."""
    n = len(parent)
    ancestors = []
    for v in range(n):
        a, u = [], parent[v]
        while u != -1:
            a.append(u)
            u = parent[u]
        ancestors.append(a)
    totals = [0] * (n + 1)
    hooks = [0] * (n + 1)
    recs = [0] * (n + 1)
    for lab in itertools.permutations(range(1, n + 1)):
        rec = [all(lab[v] > lab[u] for u in ancestors[v]) for v in range(n)]
        uf = list(range(n))                      # union-find on kept edges
        for v in range(n):
            if parent[v] != -1 and not rec[v]:   # edge to parent survives
                a = v
                while uf[a] != a:
                    a = uf[a]
                b = parent[v]
                while uf[b] != b:
                    b = uf[b]
                if a != b:
                    uf[a] = b
        comp = []
        for v in range(n):
            a = v
            while uf[a] != a:
                a = uf[a]
            comp.append(a)
        size = Counter(comp)
        per = Counter(comp[v] for v in range(n) if rec[v])
        if any(per[c] != 1 for c in size):
            raise AssertionError("a component without exactly one record")
        for m in size.values():
            totals[m] += 1
            for j in range(1, m + 1):
                hooks[j] += comb(m, j)
        recs[sum(rec)] += 1
    nf = factorial(n)
    return ([Fraction(totals[m], nf) for m in range(1, n + 1)],
            [Fraction(hooks[j], nf) for j in range(1, n + 1)],
            recs)


# ---------------------------------------------------------------------------
# Bivariate integer polynomials, monomial x^i y^j encoded as i*W + j
# ---------------------------------------------------------------------------

W = 1 << 12


def p2_mul(A, B):
    out = {}
    get = out.get
    for ka, ca in A.items():
        for kb, cb in B.items():
            k = ka + kb
            out[k] = get(k, 0) + ca * cb
    return {k: c for k, c in out.items() if c}


def p2_add(*ps):
    out = {}
    for P in ps:
        for k, c in P.items():
            out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def p2_scale(P, c):
    return {k: v * c for k, v in P.items() if v * c}


def p2_from(terms):
    """terms: {(i, j): c} -> encoded polynomial."""
    return p2_add({i * W + j: c for (i, j), c in terms.items()})


P2_X = {W: 1}
P2_Y = {1: 1}
P2_ONE = {0: 1}


def p2_pow(P, k):
    out = dict(P2_ONE)
    for _ in range(k):
        out = p2_mul(out, P)
    return out


# ---------------------------------------------------------------------------
# Method (a): subtree/boundary enumeration with discrete probabilities
# ---------------------------------------------------------------------------

def E_subtree(parent):
    n = len(parent)
    root, ch = children_of(parent)
    order = topdown(root, ch)
    d = depths_of(parent)
    f = [None] * n          # f[v][m*W + b] = #subtrees S at v with |S|=m, |bdry|=b
    for v in reversed(order):
        acc = {1 * W + 0: 1}
        for c in ch[v]:
            opt = dict(f[c])
            opt[1] = opt.get(1, 0) + 1      # child excluded: one boundary vertex
            acc = p2_mul(acc, opt)
        f[v] = acc
    fact = [factorial(i) for i in range(n + 1)]
    num = [0] * (n + 1)
    for v in range(n):
        dv = d[v]
        for key, cnt in f[v].items():
            m, b = divmod(key, W)
            top = dv + m - 1 + b                # ancestors, S and boundary are disjoint
            assert top <= n
            num[m] += cnt * fact[dv + m - 2] * fact[b] * (fact[n] // fact[top])
    return [Fraction(num[m], fact[n]) for m in range(1, n + 1)]


# ---------------------------------------------------------------------------
# Method (b): hook sums of Corollary 7.7, then triangular inversion
# ---------------------------------------------------------------------------

def lcm_upto(n):
    out = 1
    for i in range(2, n + 1):
        out = out * i // math.gcd(out, i)
    return out


def hooks_and_E(parent):
    """H_j = sum_{|S|=j} |cap A(v)| / |cup A(v)|, computed by summing over the
    deepest common ancestor u; g_u[j*W+h] counts j-subsets of sub(u) whose
    union of paths to u has h vertices."""
    n = len(parent)
    root, ch = children_of(parent)
    order = topdown(root, ch)
    d = depths_of(parent)
    Lc = lcm_upto(n)
    Hnum = [0] * (n + 1)
    g = [None] * n
    for v in reversed(order):
        prod = dict(P2_ONE)
        for c in ch[v]:
            prod = p2_mul(prod, g[c])
        new = {}
        for key, k in prod.items():
            new[key + 1] = new.get(key + 1, 0) + k              # v not chosen
            new[key + W + 1] = new.get(key + W + 1, 0) + k      # v chosen
        new[1] -= 1                    # empty set: h must be 0, not 1
        new[0] = new.get(0, 0) + 1
        new = {k: c for k, c in new.items() if c}
        g[v] = new
        base = d[v] - 1
        for key, k in new.items():
            j, h = divmod(key, W)
            if j >= 1:
                Hnum[j] += k * (Lc // (base + h))
    Enum = [0] * (n + 2)
    for m in range(n, 0, -1):
        Enum[m] = Hnum[m] - sum(comb(mm, m) * Enum[mm] for mm in range(m + 1, n + 1))
    H = [Fraction(Hnum[j], Lc) for j in range(1, n + 1)]
    E = [Fraction(Enum[m], Lc) for m in range(1, n + 1)]
    return H, E


def E_hooks(parent):
    return hooks_and_E(parent)[1]


# ---------------------------------------------------------------------------
# Method (c): formula (1) of PROOF.md with its P and D recursions
# ---------------------------------------------------------------------------

def PD_tree(parent):
    """P_{B(F)} = y + x P_F, P_{FG} = P_F P_G, D_{B(F)} = x P_F + (1-y) D_F,
    D_{FG} = D_F + D_G, evaluated on the rooted tree given by `parent`."""
    root, ch = children_of(parent)
    P = [None] * len(parent)
    D = [None] * len(parent)
    one_minus_y = p2_from({(0, 0): 1, (0, 1): -1})
    for v in reversed(topdown(root, ch)):
        PF, DF = dict(P2_ONE), {}
        for c in ch[v]:
            PF = p2_mul(PF, P[c])
            DF = p2_add(DF, D[c])
        xPF = {k + W: c for k, c in PF.items()}
        P[v] = p2_add(P2_Y, xPF)
        D[v] = p2_add(xPF, p2_mul(one_minus_y, DF))
    return P[root], D[root]


def E_from_D(D, n):
    """int_0^1 D(pz, 1-p) dp/p: x^i y^b -> z^i (i-1)! b! / (i+b)!."""
    top = max(i + b for i, b in (divmod(k, W) for k in D))
    ft = factorial(top)
    num = [0] * (n + 1)
    for key, c in D.items():
        i, b = divmod(key, W)
        assert 1 <= i <= n, "every monomial of D must contain x"
        num[i] += c * factorial(i - 1) * factorial(b) * (ft // factorial(i + b))
    return [Fraction(num[m], ft) for m in range(1, n + 1)]


def E_integral(parent):
    return E_from_D(PD_tree(parent)[1], len(parent))


# ---------------------------------------------------------------------------
# Multivariate sparse polynomials over Q (exponent tuples), for symbolic checks
# ---------------------------------------------------------------------------

class Ring:
    def __init__(self, names):
        self.names = tuple(names)
        self.idx = {s: i for i, s in enumerate(self.names)}
        self.zero = (0,) * len(self.names)

    def const(self, c):
        return {self.zero: c} if c else {}

    def var(self, s):
        e = [0] * len(self.names)
        e[self.idx[s]] = 1
        return {tuple(e): 1}

    def add(self, *ps):
        out = {}
        for P in ps:
            for e, c in P.items():
                out[e] = out.get(e, 0) + c
        return {e: c for e, c in out.items() if c}

    def neg(self, P):
        return {e: -c for e, c in P.items()}

    def sub(self, A, B):
        return self.add(A, self.neg(B))

    def mul(self, *ps):
        out = self.const(1)
        for P in ps:
            new = {}
            for e1, c1 in out.items():
                for e2, c2 in P.items():
                    e = tuple(a + b for a, b in zip(e1, e2))
                    new[e] = new.get(e, 0) + c1 * c2
            out = {e: c for e, c in new.items() if c}
        return out

    def pow(self, P, k):
        out = self.const(1)
        for _ in range(k):
            out = self.mul(out, P)
        return out

    def subs(self, P, s, Q):
        i = self.idx[s]
        cache = {}
        out = {}
        for e, c in P.items():
            k = e[i]
            if k not in cache:
                cache[k] = self.pow(Q, k)
            rest = e[:i] + (0,) + e[i + 1:]
            for e2, c2 in self.mul({rest: c}, cache[k]).items():
                out[e2] = out.get(e2, 0) + c2
        return {e: c for e, c in out.items() if c}

    def eq(self, A, B):
        return not self.sub(A, B)

    def free_of(self, P, *names):
        ids = [self.idx[s] for s in names]
        return all(e[i] == 0 for e in P for i in ids)


def det3(R, M):
    total = {}
    for perm in itertools.permutations(range(3)):
        inv = sum(1 for a in range(3) for b in range(a + 1, 3) if perm[a] > perm[b])
        term = R.mul(*[M[i][perm[i]] for i in range(3)])
        total = R.add(total, term if inv % 2 == 0 else R.neg(term))
    return total


def sign(perm):
    inv = sum(1 for a in range(len(perm)) for b in range(a + 1, len(perm)) if perm[a] > perm[b])
    return 1 if inv % 2 == 0 else -1


def esym(R, polys, j):
    out = {}
    for combo in itertools.combinations(polys, j):
        out = R.add(out, R.mul(*combo))
    return out


# ---------------------------------------------------------------------------
# Forest expressions mirroring PROOF.md.  A forest is a list of items; an item
# is ('B', forest) = a tree with a new root over the roots of `forest`, or
# ('A', name) = a symbolic input forest.  List concatenation = disjoint union.
# ---------------------------------------------------------------------------

def B(forest):
    return ("B", tuple(forest))


def atom(name):
    return ("A", name)


LEAF = B([])
L_F = [LEAF]                 # L, the one-vertex forest
Q_F = [B(L_F)]               # Q = B(L), the two-vertex path


def PD_expr(R, forest, env, memo=None):
    """P and D of a forest expression in ring R; env maps atom names to (P, D)."""
    if memo is None:
        memo = {}
    x, y = R.var("x"), R.var("y")
    p = R.sub(R.const(1), y)

    def item(it):
        if it in memo:
            return memo[it]
        if it[0] == "A":
            res = env[it[1]]
        else:
            PF, DF = forest_pd(it[1])
            xPF = R.mul(x, PF)
            res = (R.add(y, xPF), R.add(xPF, R.mul(p, DF)))
        memo[it] = res
        return res

    def forest_pd(f):
        P, D = R.const(1), {}
        for it in f:
            Pi, Di = item(it)
            P, D = R.mul(P, Pi), R.add(D, Di)
        return P, D

    return forest_pd(forest)


def order_expr(forest, orders):
    """Order as a Counter: '1' for the constant part, atom names for symbols."""
    out = Counter()
    for it in forest:
        if it[0] == "A":
            out.update(orders[it[1]])
        else:
            out["1"] += 1
            out.update(order_expr(it[1], orders))
    return out


def tree_to_parent(tree_item, subs):
    parent = []

    def add(it, par):
        if it[0] == "A":
            for sub_it in subs[it[1]]:
                add(sub_it, par)
            return
        v = len(parent)
        parent.append(par)
        for c in it[1]:
            add(c, v)

    add(tree_item, -1)
    return parent


EVEN = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]   # one-line 123, 231, 312
ODD = [(0, 2, 1), (1, 0, 2), (2, 1, 0)]    # one-line 132, 213, 321


def construction(F, C, E):
    """Given forests F = (F1, F2, F3), C and E, return the forests used in
    Sections 3-5: rows of G, R_sigma, V, U and W for both parities."""
    G = [list(F),
         [[B(C + Fj)] for Fj in F],
         [[B(E + Fj)] for Fj in F]]

    def R_of(sig):
        return B(G[0][sig[0]] + G[1][sig[1]] + G[2][sig[2]])

    Vp = [R_of(s) for s in EVEN]
    Vm = [R_of(s) for s in ODD]
    Up, Um = B(Vp), B(Vm)
    Wp, Wm = B(Vp + [Um]), B(Vm + [Up])
    return dict(G=G, R_of=R_of, Vp=Vp, Vm=Vm, Up=Up, Um=Um, Wp=Wp, Wm=Wm)


def section2_forests(K):
    """S, T, F1, F2, F3 exactly as in Section 2, for a forest expression K."""
    H = L_F + [B(Q_F + K)]
    S = L_F + H
    T = Q_F + [B(L_F + L_F + K)]
    F1 = [B(S)]
    F2 = L_F + [B(H)]
    F3 = [B(T)]
    return dict(H=H, S=S, T=T, F=(F1, F2, F3))


def second_family_CE(J):
    C = [B(L_F + [B(J)])]          # C = B(L B(J))
    E = [B([B(L_F + J)])]          # E = B(B(L J))
    return C, E


# ---------------------------------------------------------------------------
# Part 1: validation of all three exact methods against literal brute force
# ---------------------------------------------------------------------------

def part1(nmax):
    print(f"\n== Part 1: brute force over all labelings, every rooted tree with n <= {nmax}")
    a000081 = [1, 1, 2, 4, 9, 20, 48, 115, 286]
    total_trees = total_labelings = 0
    ok_all = True
    for n in range(1, nmax + 1):
        trees = all_rooted_trees(n)
        ok_all &= len(trees) == a000081[n - 1]
        for parent in trees:
            E_bf, H_bf, recs = brute_force(parent)
            total_trees += 1
            total_labelings += factorial(n)
            Ea, Eb, Ec = E_subtree(parent), E_hooks(parent), E_integral(parent)
            Hb = hooks_and_E(parent)[0]
            d = depths_of(parent)
            mean_rec = Fraction(sum(r * c for r, c in enumerate(recs)), factorial(n))
            ok = (Ea == E_bf and Eb == E_bf and Ec == E_bf and Hb == H_bf
                  and sum(m * e for m, e in enumerate(E_bf, 1)) == n
                  and sum(E_bf) == mean_rec == sum(Fraction(1, dv) for dv in d)
                  and E_bf[-1] == Fraction(1, n))
            if not ok:
                print("   mismatch on", parent, E_bf, Ea, Eb, Ec)
            ok_all &= ok
    check(ok_all, f"{total_trees} rooted trees (A000081 counts), {total_labelings} labelings: "
                  "methods (a), (b), (c) and the hook sums equal brute force exactly; "
                  "sum m E_m = n, sum E_m = sum 1/d(v), E_n = 1/n")
    return ok_all


def part1_controls():
    print("\n== Part 1b: definitional controls from the paper")
    path = lambda k: [-1] + list(range(k - 1))
    star4 = [-1, 0, 0, 0]
    planted_y = [-1, 0, 1, 1]
    forest1 = [path(1), path(1), path(4), path(4)]
    forest2 = [path(2), star4, planted_y]

    def forest_E(forest, length=4):
        out = [Fraction(0)] * length
        for t in forest:
            e = brute_force(t)[0]
            for m, v in enumerate(e):
                out[m] += v
        return out

    want = [Fraction(4), Fraction(1), Fraction(2, 3), Fraction(1, 2)]
    e1, e2 = forest_E(forest1), forest_E(forest2)
    check(e1 == want and e2 == want,
          "Remark 6.10: P1 P1 P4 P4 and P2 S4 B(Y) both give 4, 1, 2/3, 1/2 (as printed in the paper)")

    def graft(forest):
        parent = [-1]
        for t in forest:
            off = len(parent)
            parent += [0 if p == -1 else p + off for p in t]
        return parent

    g1, g2 = graft(forest1), graft(forest2)
    check(E_subtree(g1) != E_subtree(g2) and canon(g1) != canon(g2),
          "after adjoining a root the two order-11 trees have different vectors (Conjecture 6.9 is about trees)")
    # Remark 7.8: n(n-1) E_{n-1} = leaves + (n-1) [root has one child]
    ok = True
    for n in range(3, 8):
        for parent in all_rooted_trees(n):
            root, ch = children_of(parent)
            leaves = sum(1 for v in range(n) if not ch[v])
            eps = 1 if len(ch[root]) == 1 else 0
            ok &= n * (n - 1) * E_subtree(parent)[n - 2] == leaves + (n - 1) * eps
    check(ok, "Remark 7.8 leaf identity n(n-1)E_{n-1} = leaves + (n-1)eps holds for all trees, 3 <= n <= 7")

    # Readings of the definition: cutting one record edge at a time and recomputing
    # records in the current forest changes nothing; comparing with the parent only does.
    same_seq = differs_parent = 0
    total = 0
    for n in range(1, 7):
        for parent in all_rooted_trees(n):
            ref = brute_force(parent)[0]
            total += 1
            same_seq += (brute_force_variant(parent, "sequential-top") == ref
                         == brute_force_variant(parent, "sequential-deep"))
            differs_parent += brute_force_variant(parent, "parent-only") != ref
    check(same_seq == total, f"sequential cutting (topmost-first and deepest-first, records recomputed after "
                             f"each cut) gives the same vector for all {total} trees with n <= 6")
    check(differs_parent > 0, f"control: the misreading 'label exceeds the parent only' changes the vector "
                              f"for {differs_parent} of {total} trees, so the brute force is sensitive to it")


def brute_force_variant(parent, mode):
    """E_1..E_n under alternative readings, by brute force.
    'parent-only': a nonroot v is a record when L(v) > L(parent(v)) (a misreading).
    'sequential-top' / 'sequential-deep': delete one record edge at a time, the
    topmost or deepest first, recomputing records in the current forest, where
    the ancestors of v are the vertices above v in its current component."""
    n = len(parent)
    totals = [0] * (n + 1)
    for lab in itertools.permutations(range(1, n + 1)):
        cur = list(parent)
        if mode == "parent-only":
            cur = [-1 if parent[v] == -1 or lab[v] > lab[parent[v]] else parent[v] for v in range(n)]
        else:
            while True:
                cands = []
                for v in range(n):
                    if cur[v] == -1:
                        continue
                    u, depth, rec = cur[v], 1, True
                    while u != -1:
                        rec &= lab[u] < lab[v]
                        depth += 1
                        u = cur[u]
                    if rec:
                        cands.append((depth, v))
                if not cands:
                    break
                cur[(min(cands) if mode == "sequential-top" else max(cands))[1]] = -1
        top = []
        for v in range(n):
            u = v
            while cur[u] != -1:
                u = cur[u]
            top.append(u)
        for m in Counter(top).values():
            totals[m] += 1
    return [Fraction(totals[m], factorial(n)) for m in range(1, n + 1)]


# ---------------------------------------------------------------------------
# Part 2: the witness
# ---------------------------------------------------------------------------

def part2(witness_path, args):
    print("\n== Part 2: witness.json (the only input file)")
    data = json.loads(Path(witness_path).read_text())
    par = data["parent"]
    n = len(par)
    valid = (n == 134 and par[0] == -1
             and all(isinstance(par[i], int) and 0 <= par[i] < i for i in range(1, n)))
    check(valid, "134 entries; parent[0] = -1 and 0 <= parent[i] < i for i >= 1, so 133 edges forming a tree")
    adj = adjacency(par)
    edges = sum(len(a) for a in adj) // 2
    check(edges == n - 1 and 67 in adj[0], "edge count 133, vertices 0 and 67 adjacent")
    T0, T67 = reroot(adj, 0), reroot(adj, 67)
    c0, c67 = canon(T0), canon(T67)
    check(c0 != c67, "AHU canonical codes of the rootings at 0 and 67 differ (not isomorphic as rooted trees)")

    # Structural certificate stated in PROOF.md Section 4
    def certificate(T):
        root, ch = children_of(T)
        size = subtree_sizes(T)
        branch = sorted(size[c] for c in ch[root])
        four = [c for c in ch[root] if size[c] == 22 and len(ch[c]) == 4]
        if branch != [22, 22, 22, 67] or len(four) != 1:
            return None
        b = four[0]
        kids = sorted(size[c] for c in ch[b])
        seven = [c for c in ch[b] if size[c] == 7]
        if kids != [1, 5, 7, 8] or len(seven) != 1 or len(ch[seven[0]]) != 1:
            return None
        w = ch[seven[0]][0]
        return size[w], len(ch[w])

    cert0, cert67 = certificate(T0), certificate(T67)
    check(cert0 == (6, 3) and cert67 == (6, 2),
          f"structural certificate: branches 22,22,22,67; unique 4-child branch with 1,5,7,8; "
          f"forced vertex has {cert0} vs {cert67} (size, children)")

    # The witness is exactly the construction of PROOF.md with K empty
    sec2 = section2_forests([])
    con = construction(sec2["F"], L_F, [])
    Wp, Wm = tree_to_parent(con["Wp"], {}), tree_to_parent(con["Wm"], {})
    check(len(Wp) == len(Wm) == 134 and canon(Wp) == c0 and canon(Wm) == c67,
          "rooting at 0 is W_+ and rooting at 67 is W_- of PROOF.md Section 4 with K empty")
    # and the two W's share the same unrooted tree (joining the roots of U_+ and U_-)
    Wp_adj = adjacency(Wp)
    root_m = [c for c in children_of(Wp)[1][0] if subtree_sizes(Wp)[c] == 67]
    check(len(root_m) == 1 and canon(reroot(Wp_adj, root_m[0])) == canon(Wm),
          "W_- is W_+ re-rooted at the root of U_- (one unrooted tree, adjacent roots)")

    t = time.time()
    Ea0, Ea67 = E_subtree(T0), E_subtree(T67)
    Ec0, Ec67 = E_integral(T0), E_integral(T67)
    Eb0, Eb67 = E_hooks(T0), E_hooks(T67)
    print(f"   (three exact methods on both rootings: {time.time() - t:.1f}s)")
    check(Ea0 == Eb0 == Ec0 and Ea67 == Eb67 == Ec67, "methods (a), (b), (c) agree on each rooting")
    same = [Ea0[m] == Ea67[m] for m in range(n)]
    check(all(same) and len(Ea0) == 134, "E_m(T_0) == E_m(T_67) for every m = 1..134 (exact Fractions)")
    check(sum(m * e for m, e in enumerate(Ea0, 1)) == 134 == sum(m * e for m, e in enumerate(Ea67, 1)),
          "sum m E_m = 134 for both")
    d0, d67 = depths_of(T0), depths_of(T67)
    check(sum(Ea0) == sum(Fraction(1, v) for v in d0) == sum(Fraction(1, v) for v in d67),
          "sum E_m = sum_v 1/d(v) (Janson mean) for both")
    print(f"   E_1 = {Ea0[0]}, E_2 = {Ea0[1]}, E_134 = {Ea0[133]}, sum E_m = {sum(Ea0)}")
    check(Ea0[0] == Fraction(1831, 140) and Ea0[133] == Fraction(1, 134) and sum(Ea0) == Fraction(1039, 35),
          "values quoted in README/receipt: E_1 = 1831/140, E_134 = 1/134, sum = 1039/35")
    nz = sum(1 for e in Ea0 if e != 0)
    print(f"   nonzero coordinates: {nz} of 134")

    # P polynomials differ: rooted-isomorphism invariant certificate
    P0, D0 = PD_tree(T0)
    P67, D67 = PD_tree(T67)
    l1 = p2_from({(1, 0): 1, (0, 1): 1, (0, 0): -1})          # x + y - 1
    one_xy = p2_from({(0, 0): 1, (1, 1): 1})
    target = p2_mul(p2_mul(p2_from({(5, 9): 1}), p2_pow(l1, 4)), one_xy)
    check(p2_add(P0, p2_scale(P67, -1)) == target,
          "P(T_0) - P(T_67) = x^5 y^9 (x+y-1)^4 (1+xy), nonzero (Section 4, Delta P_W = y Delta P_U)")
    p_minus = p2_from({(0, 0): -1, (0, 1): 2})                # y - p = 2y - 1
    targetD = p2_mul(p_minus, p2_mul(p2_mul(p2_from({(5, 8): 1}), p2_pow(l1, 4)), one_xy))
    check(p2_add(D0, p2_scale(D67, -1)) == targetD,
          "D(T_0) - D(T_67) = (y - p) x^5 y^8 (x+y-1)^4 (1+xy) with p = 1 - y")

    # Seeds U_+ and U_- (delete the joining edge): unequal, with the predicted difference
    seedP = _component(adj, 0, 67)
    seedM = _component(adj, 67, 0)
    Eu_p, Eu_m = E_subtree(seedP), E_subtree(seedM)
    diff = [a - b for a, b in zip(Eu_p, Eu_m)]
    b8 = Fraction(factorial(8) ** 2, factorial(17))
    b9 = Fraction(factorial(9) ** 2, factorial(19))
    # z^5 (z-1)^4 (b8 + b9 z)
    poly = {}
    for k in range(5):
        cz = comb(4, k) * (-1) ** (4 - k)
        poly[5 + k] = poly.get(5 + k, 0) + cz * b8
        poly[6 + k] = poly.get(6 + k, 0) + cz * b9
    pred = [poly.get(m, Fraction(0)) for m in range(1, 68)]
    check(len(seedP) == len(seedM) == 67 and diff == pred and any(diff),
          "seeds U_+ (side of 0) and U_- (side of 67): E(U_+) - E(U_-) = z^5(z-1)^4 (8!8!/17! + z 9!9!/19!) != 0")

    # Negative controls
    others = {}
    for r in (1, 23, 45, 68, 90, 112, 2, 133):
        others[r] = E_subtree(reroot(adj, r))
    check(all(others[r] != Ea0 for r in others),
          f"negative control: roots {sorted(others)} give vectors different from roots 0/67")
    moved = 0
    leaves = [v for v in range(1, n) if not any(par[w] == v for w in range(n))]
    moves = [(leaves[-1], 2), (leaves[-1], par[par[leaves[-1]]]), (leaves[0], 70),
             (leaves[len(leaves) // 2], 1)]
    for leaf, new_parent in moves:
        assert new_parent not in (leaf, par[leaf])
        q = list(par)
        q[leaf] = new_parent
        adj2 = adjacency(q)
        A, Bv = E_subtree(reroot(adj2, 0)), E_subtree(reroot(adj2, 67))
        moved += A != Bv
    check(moved == 4, f"negative control: moving one leaf (moves {moves}) breaks the equality each time")
    bumped = list(Ea0)
    bumped[0] += Fraction(1, 140)
    check(bumped != Ea67, "negative control: perturbing E_1 is detected")

    if args.all_rootings:
        t = time.time()
        vecs, codes = {}, {}
        for r in range(n):
            T = reroot(adj, r)
            vecs[r] = tuple(E_subtree(T))
            codes[r] = canon(T)
        classes = {}
        for r in range(n):
            classes.setdefault(vecs[r], set()).add(codes[r])
        multi = [v for v, cs in classes.items() if len(cs) > 1]
        iso = len(set(codes.values()))
        roots_in_multi = sorted(r for r in range(n) if vecs[r] in multi)
        print(f"   ({time.time() - t:.1f}s) {iso} rooted isomorphism classes among 134 roots, "
              f"{len(classes)} distinct vectors")
        check(len(multi) == 1 and len(classes[multi[0]]) == 2 and {0, 67} <= set(roots_in_multi),
              f"all 134 rootings: the only vector shared by nonisomorphic rootings is that of 0 and 67 "
              f"(roots in that class: {roots_in_multi})")

    if args.mc:
        monte_carlo(T0, Ea0, args.mc, seed=20261215)
        monte_carlo(T67, Ea67, args.mc, seed=20261216)

    record_moments(T0, T67)

    if args.crosscheck_tsv:
        crosscheck_tsv(Ea0)
    return T0, T67, Ea0


def _component(adj, start, banned):
    """Rooted tree (parent array) of the component of `start` after removing the
    edge start-banned, rooted at start, relabelled 0..k-1."""
    seen = {start: -1}
    order = [start]
    for v in order:
        for w in adj[v]:
            if w == banned and v == start:
                continue
            if w not in seen:
                seen[w] = v
                order.append(w)
    idx = {v: i for i, v in enumerate(order)}
    return [-1 if seen[v] == -1 else idx[seen[v]] for v in order]


def monte_carlo(T, Eexact, samples, seed):
    rng = random.Random(seed)
    n = len(T)
    root, ch = children_of(T)
    order = topdown(root, ch)
    sums = [0.0] * (n + 1)
    sq = [0.0] * (n + 1)
    rsum = rsq = 0.0
    labels = list(range(1, n + 1))
    for _ in range(samples):
        rng.shuffle(labels)
        maxanc = [0] * n
        rec = [False] * n
        rec[root] = True
        for v in order:
            for c in ch[v]:
                maxanc[c] = max(maxanc[v], labels[v])
                rec[c] = labels[c] > maxanc[c]
        uf = list(range(n))
        for v in range(n):
            if T[v] != -1 and not rec[v]:
                a = v
                while uf[a] != a:
                    a = uf[a]
                b = T[v]
                while uf[b] != b:
                    b = uf[b]
                if a != b:
                    uf[a] = b
        cnt = Counter()
        for v in range(n):
            a = v
            while uf[a] != a:
                a = uf[a]
            cnt[a] += 1
        Nm = Counter(cnt.values())
        for m in range(1, 9):
            sums[m] += Nm[m]
            sq[m] += Nm[m] ** 2
        r = sum(rec)
        rsum += r
        rsq += r * r
    zmax = 0.0
    for m in range(1, 9):
        mean = sums[m] / samples
        var = max(sq[m] / samples - mean ** 2, 1e-12)
        zmax = max(zmax, abs(mean - float(Eexact[m - 1])) / math.sqrt(var / samples))
    mean = rsum / samples
    var = rsq / samples - mean ** 2
    zr = abs(mean - float(sum(Eexact))) / math.sqrt(var / samples)
    check(zmax < 5 and zr < 5,
          f"Monte Carlo with the literal definition ({samples} labelings, seed {seed}): "
          f"max |z| over E_1..E_8 = {zmax:.2f}, records |z| = {zr:.2f}")


def record_moments(T0, T67):
    """E[C(R, j)], j = 1, 2, 3, from Pr(all of S records) = sum over chosen
    w with no chosen descendant of Pr(S - w) / |union of root paths of S|."""
    out = []
    for T in (T0, T67):
        n = len(T)
        d = depths_of(T)
        paths = []
        for v in range(n):
            a, u = [v], T[v]
            while u != -1:
                a.append(u)
                u = T[u]
            paths.append(set(a))
        l = [[len(paths[u] & paths[v]) for v in range(n)] for u in range(n)]
        Lc = lcm_upto(n)
        p1 = [Lc // d[u] for u in range(n)]

        def anc(u, v):   # u strict ancestor of v
            return u != v and l[u][v] == d[u]

        p2 = {}
        for u in range(n):
            for v in range(u + 1, n):
                A = d[u] + d[v] - l[u][v]
                s = 0
                if not anc(u, v):      # u has no chosen descendant: remove it, leaving {v}
                    s += p1[v]
                if not anc(v, u):      # v has no chosen descendant: remove it, leaving {u}
                    s += p1[u]
                p2[(u, v)] = (Lc // A) * s
        m1 = sum(p1)
        m2 = sum(p2.values())
        m3 = 0
        for u, v, w in itertools.combinations(range(n), 3):
            luv, luw, lvw = l[u][v], l[u][w], l[v][w]
            A = d[u] + d[v] + d[w] - luv - luw - lvw + min(luv, luw, lvw)
            s = 0
            for a, b, c in ((u, v, w), (v, u, w), (w, u, v)):
                if not anc(a, b) and not anc(a, c):
                    s += p2[(min(b, c), max(b, c))]
            m3 += (Lc // A) * s
        out.append((Fraction(m1, Lc), Fraction(m2, Lc ** 2), Fraction(m3, Lc ** 3)))
    (a1, a2, a3), (b1, b2, b3) = out
    print(f"   E[C(R,3)]: root 0 minus root 67 = {a3 - b3}")
    check(a1 == b1 and a2 == b2 and a3 - b3 == Fraction(-1, 360360),
          "record-count binomial moments: equal for j = 1, 2; differ by -1/360360 at j = 3 "
          "(so the pair does not touch Conjectures 6.8/6.13, as README says)")


def crosscheck_tsv(E):
    path = HERE / "expectations.tsv"
    rows = [ln.split("\t") for ln in path.read_text().splitlines() if ln.strip()]
    table = {}
    for r in rows:
        try:
            table[int(r[0])] = Fraction(r[1])
        except (ValueError, IndexError):
            continue
    check(len(table) == 134 and all(table[m] == E[m - 1] for m in range(1, 135)),
          "cross-check: expectations.tsv equals the independently computed vector at all 134 entries")


# ---------------------------------------------------------------------------
# Part 3: symbolic verification of Sections 2-5
# ---------------------------------------------------------------------------

def part3(args):
    print("\n== Part 3: exact symbolic algebra for Sections 2-5")

    # --- Section 3, combinatorial lemma for a fully generic 3x3 matrix
    names = [f"m{i}{j}" for i in range(3) for j in range(3)]
    R = Ring(names)
    M = [[R.var(f"m{i}{j}") for j in range(3)] for i in range(3)]
    u = {s: R.mul(*[M[i][s[i]] for i in range(3)]) for s in EVEN + ODD}
    check(all(sign(s) == 1 for s in EVEN) and all(sign(s) == -1 for s in ODD),
          "EVEN = {123, 231, 312} are the even and ODD = {132, 213, 321} the odd permutations")
    up, um = [u[s] for s in EVEN], [u[s] for s in ODD]
    de1 = R.sub(esym(R, up, 1), esym(R, um, 1))
    de2 = R.sub(esym(R, up, 2), esym(R, um, 2))
    de3 = R.sub(esym(R, up, 3), esym(R, um, 3))
    N = [[R.mul(*[M[k][j] for k in range(3) if k != i]) for j in range(3)] for i in range(3)]
    check(R.eq(de1, det3(R, M)) and not de3 and R.eq(de2, det3(R, N)),
          "generic 3x3 matrix: Delta e1 = det M, Delta e3 = 0, Delta e2 = det(N), N_ij = product of the other two entries of column j")

    # --- Section 3 with rows a_j, y + x c a_j, y + x e a_j (c = P_C, e = P_E)
    R = Ring(["x", "y", "p", "z", "a1", "a2", "a3", "d1", "d2", "d3", "c", "dc", "e", "de"])
    x, y = R.var("x"), R.var("y")
    one = R.const(1)
    a = [R.var("a1"), R.var("a2"), R.var("a3")]
    c, e = R.var("c"), R.var("e")
    Mrow = [[a[j] for j in range(3)],
            [R.add(y, R.mul(x, c, a[j])) for j in range(3)],
            [R.add(y, R.mul(x, e, a[j])) for j in range(3)]]
    check(not det3(R, Mrow), "det M = 0 when rows 2, 3 lie in span{(1,1,1), (a_j)}")
    coef = [[R.mul(y, y), R.mul(x, y, R.add(c, e)), R.mul(x, x, c, e)],
            [R.const(0), y, R.mul(x, e)],
            [R.const(0), y, R.mul(x, c)]]
    colok = True
    for j in range(3):
        col = [R.mul(Mrow[1][j], Mrow[2][j]), R.mul(Mrow[0][j], Mrow[2][j]), R.mul(Mrow[0][j], Mrow[1][j])]
        vec = [one, a[j], R.mul(a[j], a[j])]
        for i in range(3):
            colok &= R.eq(col[i], R.add(*[R.mul(coef[i][k], vec[k]) for k in range(3)]))
    check(colok, "column factorization (product of the other two entries) = coefficient matrix x (1, a_j, a_j^2)")
    vand = R.mul(R.sub(a[1], a[0]), R.sub(a[2], a[0]), R.sub(a[2], a[1]))
    check(R.eq(det3(R, coef), R.mul(x, y, y, y, R.sub(c, e))),
          "coefficient determinant = x y^3 (P_C - P_E) (Section 5 rows; with C = L, E = empty this is x y^3 (l - 1))")

    # --- the whole construction with generic input forests F1, F2, F3, C, E
    env = {"F1": (a[0], R.var("d1")), "F2": (a[1], R.var("d2")), "F3": (a[2], R.var("d3")),
           "C": (c, R.var("dc")), "E": (e, R.var("de"))}
    con = construction(([atom("F1")], [atom("F2")], [atom("F3")]), [atom("C")], [atom("E")])
    memo = {}
    pd = lambda f: PD_expr(R, f, env, memo)
    PVp, DVp = pd(con["Vp"])
    PVm, DVm = pd(con["Vm"])
    PUp, DUp = pd([con["Up"]])
    PUm, DUm = pd([con["Um"]])
    PWp, DWp = pd([con["Wp"]])
    PWm, DWm = pd([con["Wm"]])
    dPU, dDU = R.sub(PUp, PUm), R.sub(DUp, DUm)
    dPW, dDW = R.sub(PWp, PWm), R.sub(DWp, DWm)
    p = R.sub(one, y)
    check(R.eq(DVp, DVm), "generic inputs: D(V_+) = D(V_-)")
    check(R.eq(dPU, R.mul(x, x, x, x, y, y, y, y, R.sub(c, e), vand)),
          "generic inputs: Delta P_U = x^4 y^4 (P_C - P_E)(a2-a1)(a3-a1)(a3-a2)  [= x^3 y Delta e2]")
    check(R.eq(dDU, dPU), "generic inputs: Delta D_U = Delta P_U  (eq. (3))")
    check(R.eq(dPW, R.mul(y, dPU)), "generic inputs: Delta P_W = y Delta P_U")
    check(R.eq(dDW, R.mul(R.sub(y, p), dPU)), "generic inputs: Delta D_W = (y - p) Delta P_U  (sign checked)")
    generic = dict(dPU=dPU, vand=vand)

    # --- Section 2 with K symbolic
    RK = Ring(["x", "y", "p", "z", "PK", "DK", "PJ", "DJ"])
    x, y = RK.var("x"), RK.var("y")
    one = RK.const(1)
    ell = RK.add(x, y)
    envK = {"K": (RK.var("PK"), RK.var("DK")), "J": (RK.var("PJ"), RK.var("DJ"))}
    K, J = [atom("K")], [atom("J")]
    s2 = section2_forests(K)
    memoK = {}
    P = lambda f: PD_expr(RK, f, envK, memoK)[0]
    Dd = lambda f: PD_expr(RK, f, envK, memoK)[1]
    lm1 = RK.sub(ell, one)
    check(RK.eq(RK.sub(P(s2["S"]), P(s2["T"])), RK.mul(y, y, lm1)), "Section 2: P_S - P_T = y^2 (l - 1)")
    a1_, a2_, a3_ = (P(f) for f in s2["F"])
    oxy = RK.add(one, RK.mul(x, y))
    check(RK.eq(RK.sub(a2_, a1_), RK.mul(y, lm1))
          and RK.eq(RK.sub(a3_, a1_), RK.neg(RK.mul(x, y, y, lm1)))
          and RK.eq(RK.sub(a3_, a2_), RK.neg(RK.mul(y, lm1, oxy))),
          "Section 2 eq. (2): a2-a1 = y(l-1), a3-a1 = -x y^2 (l-1), a3-a2 = -y(l-1)(1+xy), for symbolic P_K")
    orders = {"K": Counter({"K": 1}), "J": Counter({"J": 1})}
    check(all(order_expr(f, orders) == Counter({"1": 6, "K": 1}) for f in s2["F"])
          and len(s2["F"][1]) == 2,
          "each F_j has order 6 + k; F_2 has two components")

    def specialise(Fs, C, E):
        """Substitute P of the concrete Section-2/5 forests into the generic
        Delta P_U, then return (Delta P_U, Delta D_W) in RK."""
        vals = {"a1": P(Fs[0]), "a2": P(Fs[1]), "a3": P(Fs[2]),
                "c": P(C), "e": P(E) if E else one}
        out = {}
        for ex, co in generic["dPU"].items():
            term = RK.const(co)
            for name, k in zip(R.names, ex):
                if k == 0:
                    continue
                if name in ("x", "y"):
                    term = RK.mul(term, RK.pow(RK.var(name), k))
                elif name in vals:
                    term = RK.mul(term, RK.pow(vals[name], k))
                else:
                    raise AssertionError(f"unexpected variable {name} in Delta P_U")
            out = RK.add(out, term)
        pK = RK.sub(one, y)
        return out, RK.mul(RK.sub(y, pK), out)

    dPU1, dDW1 = specialise(s2["F"], L_F, [])
    target1 = RK.mul(RK.pow(x, 5), RK.pow(y, 8), RK.pow(lm1, 4), oxy)
    check(RK.eq(dPU1, target1) and RK.free_of(dPU1, "PK", "DK"),
          "eq. (4): Delta P_U = Delta D_U = x^5 y^8 (x+y-1)^4 (1+xy), independent of K")
    Cf, Ef = second_family_CE(J)
    check(RK.eq(RK.sub(P(Cf), P(Ef)), RK.mul(x, y, lm1))
          and order_expr(Cf, orders) == Counter({"1": 3, "J": 1}) == order_expr(Ef, orders),
          "Section 5: P_C - P_E = x y (l - 1); |C| = |E| = 3 + j")
    dPU2, dDW2 = specialise(s2["F"], Cf, Ef)
    target2 = RK.mul(RK.pow(x, 6), RK.pow(y, 9), RK.pow(lm1, 4), oxy)
    check(RK.eq(dPU2, target2) and RK.free_of(dPU2, "PK", "DK", "PJ", "DJ"),
          "Section 5: Delta P_U = x^6 y^9 (x+y-1)^4 (1+xy), independent of K and J")

    # orders of the whole construction
    con1 = construction(s2["F"], L_F, [])
    con2 = construction(s2["F"], Cf, Ef)
    o1 = order_expr([con1["Wp"]], orders)
    o1m = order_expr([con1["Wm"]], orders)
    o2 = order_expr([con2["Wp"]], orders)
    o2m = order_expr([con2["Wm"]], orders)
    oR = [order_expr([con1["R_of"](s)], orders) for s in EVEN + ODD]
    check(all(o == Counter({"1": 22, "K": 3}) for o in oR) and o1 == o1m == Counter({"1": 134, "K": 18}),
          "orders: |R_sigma| = 3s + 4 = 22 + 3k and |W_+-| = 18s + 26 = 134 + 18k")
    check(o2 == o2m == Counter({"1": 164, "K": 18, "J": 12}), "second family order 164 + 18k + 12j")

    # integrals
    def integral(D):
        """int_0^1 D(pz, 1-p) dp/p for D in x, y only; returns (integrand, {z^m: coeff})."""
        assert RK.free_of(D, "p", "z", "PK", "DK", "PJ", "DJ")
        pz = RK.mul(RK.var("p"), RK.var("z"))
        I = RK.subs(RK.subs(D, "x", pz), "y", RK.sub(one, RK.var("p")))
        ip, iz = RK.idx["p"], RK.idx["z"]
        assert all(ex[ip] >= 1 for ex in I)
        I = {ex[:ip] + (ex[ip] - 1,) + ex[ip + 1:]: co for ex, co in I.items()}
        res = {}
        for ex, co in I.items():
            res[ex[iz]] = res.get(ex[iz], 0) + Fraction(co, ex[ip] + 1)
        return I, {k: v for k, v in res.items() if v}

    pv, zv = RK.var("p"), RK.var("z")
    q = RK.sub(one, pv)
    I1, res1 = integral(dDW1)
    shape1 = RK.mul(RK.pow(zv, 5), RK.pow(RK.sub(zv, one), 4), RK.pow(pv, 8), RK.pow(q, 8),
                    RK.add(one, RK.mul(pv, q, zv)), RK.sub(one, RK.mul(RK.const(2), pv)))
    check(RK.eq(I1, shape1),
          "Section 4 integrand: Delta D_W(pz,1-p)/p = z^5 (z-1)^4 p^8 (1-p)^8 (1+p(1-p)z)(1-2p), a polynomial")
    check(RK.eq(RK.subs(I1, "p", q), RK.neg(I1)), "integrand is odd under p -> 1-p")
    check(res1 == {}, "Section 4: E_{W+}(z) - E_{W-}(z) = 0 coefficient by coefficient")
    I2, res2 = integral(dDW2)
    check(RK.eq(RK.subs(I2, "p", q), RK.neg(I2)) and res2 == {},
          "Section 5: integrand odd under p -> 1-p, difference of expectations = 0")
    check(RK.eq(I2, RK.mul(RK.pow(zv, 6), RK.pow(RK.sub(zv, one), 4), RK.pow(pv, 9), RK.pow(q, 9),
                           RK.add(one, RK.mul(pv, q, zv)), RK.sub(one, RK.mul(RK.const(2), pv)))),
          "Section 5 integrand: z^6 (z-1)^4 p^9 (1-p)^9 (1+p(1-p)z)(1-2p)")
    # seed (no join) is NOT symmetric: the join is essential
    _, resU = integral(dPU1)
    b8 = Fraction(factorial(8) ** 2, factorial(17))
    b9 = Fraction(factorial(9) ** 2, factorial(19))
    wantU = {}
    for kk in range(5):
        cz = comb(4, kk) * (-1) ** (4 - kk)
        wantU[5 + kk] = wantU.get(5 + kk, 0) + cz * b8
        wantU[6 + kk] = wantU.get(6 + kk, 0) + cz * b9
    check(resU == {kk: v for kk, v in wantU.items() if v},
          "control: Delta D_U integrates to z^5 (z-1)^4 (8!8!/17! + z 9!9!/19!) != 0 (the seeds alone are no counterexample)")

    # residue coverage of the corollary
    reach = {164 + 18 * k + 12 * j for k in range(200) for j in range(300)} | {134 + 18 * k for k in range(600)}
    check(all(n in reach for n in range(164, 3000, 6)),
          "every n = 164 + 6t < 3000 is 164 + 18k + 12j or 134 + 18k (t = 1, n = 170, needs k = 2 of the first family)")
    small = sorted(n for n in reach if n < 164)
    print(f"   orders below 164 covered by the families: {small}")

    if args.deep:
        deep_symbolic(RK, s2, envK)
    return con1, con2


def deep_symbolic(RK, s2, envK):
    """Direct expansion, without the generic-input stage, of Delta P_U and
    Delta D_U with P_K, D_K symbolic."""
    t = time.time()
    con = construction(s2["F"], L_F, [])
    memo = {}
    PUp, DUp = PD_expr(RK, [con["Up"]], envK, memo)
    PUm, DUm = PD_expr(RK, [con["Um"]], envK, memo)
    x, y = RK.var("x"), RK.var("y")
    one = RK.const(1)
    lm1 = RK.sub(RK.add(x, y), one)
    target = RK.mul(RK.pow(x, 5), RK.pow(y, 8), RK.pow(lm1, 4), RK.add(one, RK.mul(x, y)))
    dP, dD = RK.sub(PUp, PUm), RK.sub(DUp, DUm)
    check(RK.eq(dP, target) and RK.eq(dD, target),
          f"deep: direct expansion with symbolic P_K, D_K gives Delta P_U = Delta D_U = eq. (4) "
          f"({len(PUp)} terms in P_U+, {time.time() - t:.0f}s)")


# ---------------------------------------------------------------------------
# Part 4: explicit members of both families
# ---------------------------------------------------------------------------

def part4():
    print("\n== Part 4: explicit trees from both families (exact vectors)")
    path2 = [B([LEAF])]
    cherry = [B([LEAF, LEAF])]
    Ks = [("empty", []), ("leaf", [LEAF]), ("2 leaves", [LEAF, LEAF]), ("path2", path2),
          ("cherry", cherry)]
    for name, K in Ks:
        s2 = section2_forests(K)
        con = construction(s2["F"], L_F, [])
        Wp, Wm = tree_to_parent(con["Wp"], {}), tree_to_parent(con["Wm"], {})
        k = len(tree_to_parent(B(K), {})) - 1
        Ea, Eb = E_subtree(Wp), E_subtree(Wm)
        same_tree = canon(reroot(adjacency(Wp), _child_of_size(Wp, len(Wp) // 2))) == canon(Wm)
        check(len(Wp) == 134 + 18 * k and Ea == Eb and canon(Wp) != canon(Wm) and same_tree
              and E_integral(Wp) == Ea,
              f"first family, K = {name} (k = {k}): n = {len(Wp)}, equal vectors, nonisomorphic, adjacent roots")
    for (kn, K), (jn, J) in [(("empty", []), ("empty", [])), (("empty", []), ("leaf", [LEAF])),
                             (("leaf", [LEAF]), ("empty", [])), (("empty", []), ("path2", path2)),
                             (("leaf", [LEAF]), ("leaf", [LEAF]))]:
        s2 = section2_forests(K)
        C, E = second_family_CE(J)
        con = construction(s2["F"], C, E)
        Wp, Wm = tree_to_parent(con["Wp"], {}), tree_to_parent(con["Wm"], {})
        k = len(tree_to_parent(B(K), {})) - 1
        j = len(tree_to_parent(B(J), {})) - 1
        Ea, Eb = E_subtree(Wp), E_subtree(Wm)
        same_tree = canon(reroot(adjacency(Wp), _child_of_size(Wp, len(Wp) // 2))) == canon(Wm)
        check(len(Wp) == 164 + 18 * k + 12 * j and Ea == Eb and canon(Wp) != canon(Wm) and same_tree,
              f"second family, K = {kn}, J = {jn}: n = {len(Wp)}, equal vectors, nonisomorphic, adjacent roots")


def part5():
    print("\n== Part 5: supplementary claims in RESULT.md")
    ok, count = True, 0
    for n in range(1, 10):
        trees = all_rooted_trees(n)
        count += len(trees)
        ok &= len({frozenset(PD_tree(t)[0].items()) for t in trees}) == len(trees)
    check(ok, f"P is injective on all {count} rooted trees with n <= 9 (consistent with the Eisenstein argument)")

    def op1(R_, S_):
        return R_ + [B(S_)], S_ + [B(R_)]

    def join(T, U):            # M(T, U) = (B(F U), B(G T)) for T = B(F), U = B(G)
        return B(list(T[1]) + [U]), B(list(U[1]) + [T])

    sizes = []
    ok = True
    for d in range(1, 5):
        A, B0 = [LEAF], []
        for _ in range(d):
            A, B0 = op1(A, B0)
        for _ in range(d - 1):
            A, B0 = [B(A)], [B(B0)]
        C, D0 = op1([LEAF], [])
        T = B([B(A + C), B(B0 + D0)])
        U = B([B(A + D0), B(B0 + C)])
        Tm, Um = join(T, U)
        t, u = tree_to_parent(Tm, {}), tree_to_parent(Um, {})
        cd = Fraction(factorial(d + 2) ** 2, factorial(2 * d + 5))
        diff = [a - b for a, b in zip(E_subtree(t), E_subtree(u))]
        want = [Fraction(0)] * len(t)
        want[d - 1], want[d], want[d + 1] = cd, -2 * cd, cd
        ok &= (len(t) == len(u) and diff == want and sorted(depths_of(t)) == sorted(depths_of(u))
               and canon(t) != canon(u))
        sizes.append(len(t))
    check(ok and sizes == [22, 38, 66, 118],
          f"three-coordinate family d = 1..4 (n = {sizes}): equal depth profiles, "
          "difference c_d z^d (z-1)^2 with c_d = ((d+2)!)^2/(2d+5)!")

    t_it, u_it = B([LEAF, LEAF]), B([B([LEAF])])
    ok = True
    for k in range(5):
        t, u = tree_to_parent(t_it, {}), tree_to_parent(u_it, {})
        c = Fraction(1, (k + 2) * (k + 3))
        diff = [a - b for a, b in zip(E_subtree(t), E_subtree(u))]
        ok &= len(t) == 3 * 2 ** k and diff == [2 * c, -c] + [Fraction(0)] * (len(t) - 2)
        t_it, u_it = join(t_it, u_it)
    check(ok, "two-coordinate family k = 0..4: difference (2z - z^2)/((k+2)(k+3))")

    R = Ring(["x", "y", "a", "b", "c", "dA", "dB", "dC"])
    env = {"A": (R.var("a"), R.var("dA")), "B0": (R.var("b"), R.var("dB")), "C": (R.var("c"), R.var("dC"))}
    A_, B_, C_ = [atom("A")], [atom("B0")], [atom("C")]
    plus = B([B(A_ + [B(B_)]), B(B_ + [B(C_)]), B(C_ + [B(A_)])])
    minus = B([B(A_ + [B(C_)]), B(C_ + [B(B_)]), B(B_ + [B(A_)])])
    Pp, Dp = PD_expr(R, [plus], env)
    Pm, Dm = PD_expr(R, [minus], env)
    a, b, c = R.var("a"), R.var("b"), R.var("c")
    x, y = R.var("x"), R.var("y")
    f = R.mul(R.pow(x, 4), R.pow(y, 2), R.sub(a, b), R.sub(b, c), R.sub(c, a))
    dP, dD = R.sub(Pp, Pm), R.sub(Dp, Dm)
    check(R.eq(dP, dD) and (R.eq(dP, f) or R.eq(dP, R.neg(f))),
          "cyclic construction: Delta D = Delta P = +-x^4 y^2 (a-b)(b-c)(c-a)")


def _child_of_size(T, s):
    """The unique child of the root whose subtree has s vertices (the joined half U_-)."""
    root, ch = children_of(T)
    size = subtree_sizes(T)
    hits = [c for c in ch[root] if size[c] == s]
    assert len(hits) == 1
    return hits[0]


# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n8", action="store_true", help="also brute-force all 115 trees of order 8")
    ap.add_argument("--all-rootings", action="store_true")
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--mc", type=int, default=20000, help="Monte Carlo labelings per rooting (0 = skip)")
    ap.add_argument("--crosscheck-tsv", action="store_true")
    ap.add_argument("--mutants", action="store_true", help="seed bugs and confirm Part 1 catches them")
    args = ap.parse_args()
    t0 = time.time()
    print(f"Python {sys.version.split()[0]}")
    part1(8 if args.n8 else 7)
    part1_controls()
    part2(HERE / "witness.json", args)
    part3(args)
    part4()
    part5()
    if args.mutants:
        self_mutation_tests()
    print(f"\n{len(FAILURES)} failure(s); total {time.time() - t0:.0f}s")
    for f in FAILURES:
        print("  FAILED:", f)
    sys.exit(1 if FAILURES else 0)


SELF_MUTANTS = [
    ("num[m] += cnt * fact[dv + m - 2] * fact[b]", "num[m] += cnt * fact[dv + m - 1] * fact[b]",
     "method (a): depth exponent off by one"),
    ("Hnum[j] += k * (Lc // (base + h))", "Hnum[j] += k * (Lc // (base + h + 1))",
     "method (b): path-union size off by one"),
    ("D[v] = p2_add(xPF, p2_mul(one_minus_y, DF))", "D[v] = p2_add(xPF, p2_mul(P2_Y, DF))",
     "method (c): p replaced by y in the D recursion"),
    ("num[i] += c * factorial(i - 1) * factorial(b)", "num[i] += c * factorial(i) * factorial(b)",
     "formula (1): wrong Beta integral"),
    ("rec = [all(lab[v] > lab[u] for u in ancestors[v]) for v in range(n)]",
     "rec = [parent[v] == -1 or lab[v] > lab[parent[v]] for v in range(n)]",
     "brute force: record test against the parent only"),
    ("            if parent[v] != -1 and not rec[v]:   # edge to parent survives",
     "            if parent[v] != -1 and rec[v]:   # edge to parent survives",
     "brute force: delete the non-record edges instead"),
]


def self_mutation_tests():
    """Re-execute this file with one seeded bug at a time (in memory only) and
    confirm that the n <= 6 brute-force validation of Part 1 rejects it."""
    import contextlib
    import io
    print("\n== Part 6: self-mutation tests (seeded bugs must be caught by Part 1)")
    src = Path(__file__).read_text()
    head, sep, tail = src.partition("\nSELF_MUTANTS = [")
    for old, new, label in SELF_MUTANTS:
        assert head.count(old) == 1, label
        ns = {"__name__": "opus_mutant", "__file__": __file__}
        exec(compile(head.replace(old, new) + sep + tail, f"<mutant: {label}>", "exec"), ns)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                killed = not ns["part1"](6)
        except Exception:
            killed = True
        check(killed, f"seeded bug caught: {label}")


if __name__ == "__main__":
    main()
