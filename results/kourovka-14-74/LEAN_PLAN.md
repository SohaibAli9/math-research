# LEAN_PLAN: Kourovka 14.74 (Pyber) in Lean 4 v4.36.0

Target statement: `Kourovka.«14.74».kourovka_14_74` in
`google-deepmind/formal-conjectures/FormalConjectures/Kourovka/14_74.lean` (fetched 15 Dec 2026):

```lean
theorem kourovka_14_74 :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∀ P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        Nat.card (ConjClasses G) ≤
          ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p))
```

The full statement is open, so the plan is a ladder of *proved special cases*. Each case is
stated in exactly the FC shape, via `PyberProp G` (the body after `Finite G →`).
`statement_iff_fc` checks that `Kourovka1474Statement` is literally the FC statement (`Iff.rfl`).

## 0. Status (what is already compiled)

`lean/Gallagher.lean` has 589 lines, zero `sorry`, and only the axioms
`[propext, Classical.choice, Quot.sound]` (checked by `#print axioms`). It compiles against the
existing oleans of `/root/hobby/math-research/lean` (Lean v4.36.0, Mathlib v4.36.0) using
`lean/check.sh`, a read-only wrapper that sets `LEAN_PATH` and writes nothing into that repo.

| Lean name | Statement | Status |
|---|---|---|
| `commPairs_le_quotient_mul` | `commPairs G ≤ commPairs (G ⧸ N) * commPairs N` for `N ⊴ G` | compiled |
| `classNum_le_mul_quotient` | **Gallagher:** `k(G) ≤ k(N) * k(G ⧸ N)` | compiled |
| `classNum_le_mul_index` | `k(G) ≤ k(H) * [G : H]` for every subgroup `H` | compiled |
| `card_eq_prod_sylow` | `|G| = ∏_p |P_p|` for any Sylow family | compiled |
| `pyber_of_forall_ne_comm` | all Sylows except `P p₀` abelian ⇒ inequality | compiled |
| `pyber_of_atMostOneNonabelian` | at most one nonabelian Sylow ⇒ inequality | compiled |
| `pyber_of_cube_condition` | `p³ ∣ |G|` for at most one prime ⇒ `PyberProp G` | compiled |
| `pyber_of_card_lt_216` | `|G| < 216` ⇒ `PyberProp G` | compiled |
| `pyber_of_normalHall` | `N ⊴ G` Hall, `PyberProp N`, `PyberProp (G ⧸ N)` ⇒ `PyberProp G` | compiled |
| `pyber_of_isPGroup` | `p`-groups (equality) | compiled |
| `SylowTower`, `SylowTower.pyber` | every group with a Sylow tower satisfies the inequality | compiled |
| `kourovka_14_74_of_sylowTower` | FC statement restricted to Sylow-tower groups | compiled |
| `classNum_sylow_eq_mul` | per prime: `k(P) = k(Q) * p ^ v_p([G:H])` when `p ∣ [G:H]` forces abelian Sylows | compiled |
| `pyber_of_subgroup`, `kourovka_14_74_of_subgroup` | **SUB:** `H ≤ G` containing a full Sylow at every prime with nonabelian Sylows, then `PyberProp H → PyberProp G` | compiled |

Reproduce: `cd lean && ./check.sh Gallagher.lean` (about 20 s when the machine is idle).

## 1. Architecture

```
Section1.lean (existing)                 ClassFormulas.lean (existing)
  commPairs_eq_mul_classNum                classNum_congr (k is an isomorphism invariant)
  classNum_mul_le_of_subgroup              isMulCommutative_of_card_eq_prime_sq
  classNum_eq_card_of_comm, classNum_le_card
            \                             /
             Gallagher.lean (new, compiled)
   §1 indicator-sum form of commPairs; coset lemma
   §2 Gallagher               §3 subgroup bound + |G| = ∏|P_p|
   §4 ≤1 nonabelian Sylow, cube condition, |G| < 216
   §5 normal Hall closure     §6 p-groups, SylowTower induction
   §7 subgroup reduction (SUB)
```

### 1.3 Subgroup reduction (§7)
* Hypothesis, stated per prime so that no set `π` has to be built:
  `∀ p [Fact p.Prime], p ∣ H.index → ∀ (P : Sylow p G) (a b : P), a * b = b * a`.
* `classNum_sylow_eq_mul` handles one prime. If `p ∣ [G:H]`, every Sylow of `G` is abelian, a
  Sylow `Q` of `H` lies in one (`IsPGroup.exists_le_sylow` on `Q.map H.subtype`), so both class
  numbers are orders and `v_p(G) = v_p(H) + v_p([G:H])` finishes. If `p ∤ [G:H]`, `Q.map H.subtype`
  has the full `p`-part, becomes a Sylow of `G` via `Sylow.ofCard`, and `Sylow.equiv` plus
  `Subgroup.equivMapOfInjective` identify the class numbers.
* The theorem then multiplies out: `∏_{p ∣ |G|} k(P_p) = (∏_{p ∣ |G|} k(Q_p)) * ∏_{p ∣ |G|} p^{v_p([G:H])}`.
  The first factor collapses to the product over `p ∣ |H|` (Sylows of `H` at other primes are
  trivial), the second to `[G:H]` (`Nat.prod_primeFactors_pow_factorization`). With
  `k(G) ≤ k(H)[G:H]` this gives the claim. The identity is exact, so SUB loses nothing.

### 1.1 Gallagher's inequality (the new core)
All the work happens in `commPairs_le_quotient_mul`. It counts commuting pairs as the indicator
sum `∑ x ∑ y [xy = yx]` and uses a single combinatorial lemma:

* `sum_coset_commute_le`: for `g ∈ G` and a coset `b ∈ G ⧸ N`,
  `#{y ∈ b : gy = yg} ≤ #{m ∈ N : gm = mg}`.
  Proof: if some `y₀ ∈ b` commutes with `g`, then `y ↦ y₀⁻¹ y` injects into `C_N(g)`
  (`Finset.card_le_card_of_injOn`, `Commute.inv_right`, `Commute.mul_right`, `QuotientGroup.eq`).

The chain, with `CN x = |C_N(x)|`:
1. `∑_y [xy=yx] = ∑_b ∑_{y∈b} [xy=yx] ≤ ∑_b [x̄b = bx̄] · CN x`. This is the coset lemma; when
   `x̄` and `b` do not commute, the inner sum is 0.
2. `∑_{x∈a} CN x = ∑_{m∈N} #{x ∈ a : mx = xm} ≤ ∑_{m∈N} CN m = commPairs N`. This swaps the
   order of summation and applies the coset lemma again with `g = m`.
3. Regroup `x` by coset (`Finset.sum_fiberwise`) to get
   `commPairs G ≤ ∑_{a,b} [ab=ba] · commPairs N = commPairs (G ⧸ N) · commPairs N`.
4. Divide out `|G| = |N| · |G ⧸ N|` using `commPairs_eq_mul_classNum` three times.

### 1.2 Sylow bookkeeping
* `card_eq_prod_sylow` combines `Sylow.card_eq_multiplicity` with
  `Nat.prod_primeFactors_pow_factorization`.
* For the normal Hall closure, the Sylow family of `G` is split into:
  * `PN p := (P p).subtype _ : Sylow p N` for `p ∣ |N|`, using `sylow_le_of_dvd`. The image of
    `P` in `G ⧸ N` is a `p`-group of order dividing the index, which is coprime to `p`.
  * `PQ q := (P q).mapSurjective (mk'_surjective N)` for `q ∣ [G:N]`. Here `sylow_inf_eq_bot`
    gives `P ⊓ N = ⊥`, and `equivMapMkOfDisjoint` gives `P ≃* P.map mk'`.
* Products are compared by extending to a total function `F : ℕ → ℕ` (with `dif`) and using
  `Nat.Coprime.primeFactors_mul`, `Nat.Coprime.disjoint_primeFactors` and `Finset.prod_union`.
* `SylowTower` is an inductive predicate on `Type`, and induction carries `Finite G →` in the
  motive. Each step uses `Sylow.card_coprime_index` (a normal Sylow subgroup is a normal Hall
  subgroup) together with `pyber_of_isPGroup`.

## 2. Next targets (ordered by value per effort)

| # | Theorem | Math | Lean cost | Notes |
|---|---|---|---|---|
| A | ~~Subgroup reduction (SUB)~~ | done: `pyber_of_subgroup` (§7, about 120 lines) | done | see §1.3 |
| B | **Quotient reduction (QUOT):** `N ⊴ G` whose prime divisors all have abelian Sylows; then `PyberProp (G ⧸ N) → PyberProp G` | Gallagher with `k(N) ≤ |N|`. For `p ∤ |N|`, `P ≅ PN/N`. For `p ∣ |N|`, `PN/N` is abelian of order `|P|/|P∩N|` | ~200 lines | needs `|PN/N| = |P|/|P ∩ N|` (`QuotientGroup.quotientInfEquivProdNormalQuotient`) |
| C | **Direct products:** `PyberProp A → PyberProp B → PyberProp (A × B)` | `classNum_prod`. A Sylow of `A × B` is `≅ P_A × P_B` (`Sylow.equiv` for conjugacy) | ~150 lines | the prime sets overlap, so trivial Sylows need `k = 1` |
| D | **Equality case:** for Sylow-tower groups, equality holds iff `G` is nilpotent | REPORT §2 (Theorem E): Gallagher equality forces `G = N·C_G(m)` for all `m ∈ N`. A coprime class-preserving action is trivial (Glauberman's lemma) | ~400 lines | Glauberman's lemma is not in Mathlib. The T1 sub-case (`cp(G) = cp(H) ⇔ G = H·Z(G)`) is ~150 lines |
| E | **Solvable Hall reduction:** solvable `G`, then 14.74 for `G` ⇐ 14.74 for its Hall `π`-subgroup | A (now compiled) applied to a Hall subgroup | blocked only on Hall existence | needs Hall's theorem (existence of Hall subgroups in solvable groups), which is not in Mathlib v4.36.0 (`grep IsHall` finds nothing) |
| F | `|G| ≤ 2000` (all orders) | T1 plus the 64,587-group computation in REPORT §3.1 | impractical in-kernel | each of the 64,587 groups would need its own certificate. Use the order-free theorems instead |

A (done), B and C together with §5 give the class `𝓡` used by the GAP classifier (`gap/lib.g`,
`ReductionStatus`). Every group of order ≤ 2000 outside the 1,333 FRONTIER groups is proved in
that class. The FRONTIER groups are verified numerically only.

## 3. Engineering notes (v4.36.0 specifics found while compiling)
* `if_pos`/`if_neg` emit deprecation warnings (`ite_eq_left`/`ite_eq_right` suggested). They
  still work; the draft keeps them (warnings only).
* `push_neg` is deprecated in favour of `push Not`, and `Set.mem_setOf_eq` in favour of
  `Set.mem_ofPred_eq`.
* `∑ x ∈ univ with (x : G ⧸ N) = a` elaborates `x : G ⧸ N`. Write
  `(Finset.univ : Finset G).filter (fun x : G => (x : G ⧸ N) = a)` instead.
* `rw [← Finset.prod_coe_sort]` needs explicit arguments (`Finset.prod_coe_sort s F`), otherwise
  the `CommMonoid` metavariable is stuck.
* Rewriting `Nat.card G` inside a goal that mentions `P : (Nat.card G).primeFactors → …` fails
  with "motive is not type correct". Prove a separate `Nat.card H * idx = …` equation and
  chain it with `.trans` instead.
* `Nat.card_le_one_iff_subsingleton` does not exist. Use `Finite.card_le_one_iff_subsingleton`
  or `Nat.card_eq_one_iff_unique`.

## 4. Palomar packaging (when promoted)
* The natural variant entry is "Kourovka 14.74 holds for every finite group with a Sylow tower"
  (or for the closure class `𝓡` once B and C are done). `kourovka_14_74_of_subgroup` is a second
  order-free entry: the conjecture for `G` follows from the conjecture for any subgroup that
  contains a Sylow subgroup at every prime with nonabelian Sylow subgroups. The order-free theorem
  `kourovka_14_74_of_sylowTower` is already in FC shape.
* Do **not** promote it into `/root/hobby/math-research` while Palomar reviews `main` at
  `db7207f`. The file sits in the sprint folder and imports the repo's built oleans read-only.
* Before promotion: move the two imported lemmas (`classNum_congr` and
  `isMulCommutative_of_card_eq_prime_sq`) into a small shared module so the 346K
  `ClassFormulas.lean` is not a dependency, or keep the import if build time is acceptable.
