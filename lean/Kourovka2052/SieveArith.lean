module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Pure-Arithmetic Finite Sieve and Candidate-Row Enumeration for Kourovka 20.52

Formalizes Section 4 (the finite sieve over all 30,037 odd orders `262144 < n ≤ 442368` with
`n ≡ 3 (mod 6)`) and the candidate-row enumerations of Sections 5.1, 5.2, and 5.3 via an abstract
`SieveModel` interface, with zero group theory imports and zero `native_decide` (all finite
computations are kernel-checked via `decide +kernel`).
-/

namespace Kourovka2052

/-! ## Section 1: Abstract `SieveModel` Interface -/

/-- Non-abelian class number upper bound `B(t, p) = ⌊t (p^2 + p - 1) / p^3⌋` (Eq. (1)). -/
def nonabelianBoundArith (t p : ℕ) : ℕ :=
  t * (p * p + p - 1) / (p ^ 3)

/-- Potential prime-action arrow `p → q` at order `t` and lower bound `a` (Eq. (2)). -/
def HasArrowArith (t a p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ∣ t ∧ q ∣ t ∧ p ≠ q ∧
  ∃ i ≥ 1, q ^ i ∣ t ∧ p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1)

theorem HasArrowArith.mono_left {t a₁ a₂ p q : ℕ} (hle : a₁ ≤ a₂)
    (h : HasArrowArith t a₂ p q) : HasArrowArith t a₁ p q := by
  rcases h with ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  refine ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, ?_⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) hineq

theorem HasArrowArith.of_mul_right {a b k₁ k₂ p q : ℕ} (hk1 : k₁ ≤ a)
    (h : HasArrowArith b k₂ p q) : HasArrowArith (a * b) (k₁ * k₂) p q := by
  rcases h with ⟨hp, hq, hpb, hqb, hne, i, hi, hqi, hdvd, hineq⟩
  refine ⟨hp, hq, dvd_mul_of_dvd_right hpb a, dvd_mul_of_dvd_right hqb a, hne,
    i, hi, dvd_mul_of_dvd_right hqi a, hdvd, ?_⟩
  calc (k₁ * k₂) * p ^ 2 * q ^ i
      = k₁ * (k₂ * p ^ 2 * q ^ i) := by ring
    _ ≤ k₁ * (b * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left k₁ hineq
    _ ≤ a * (b * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_right _ hk1
    _ = a * b * (q ^ i + p ^ 2 - 1) := by ring

/-- Abstract arithmetic interface bundling the Sections 1–3 structural properties of finite
odd-order groups needed by the Section 4 finite sieve and Sections 5.1–5.3 row enumerations. -/
structure SieveModel where
  Valid : ℕ → ℕ → Prop
  ValidLift : ℕ → ℕ → ℕ → ℕ → Prop
  valid_one : ∀ k, Valid 1 k → k = 1
  valid_pos_le : ∀ t k, Odd t → Valid t k → 1 ≤ k ∧ k ≤ t ∧ Odd k ∧ k % 16 = t % 16
  valid_nonabelian : ∀ t k, Odd t → Valid t k → k ≠ t → k ≤ nonabelianBoundArith t t.minFac
  valid_nilpotent_mul : ∀ a b k, Odd (a * b) → Nat.Coprime a b → Valid (a * b) k →
    (∀ p q, ¬ HasArrowArith (a * b) k p q) →
    ∃ k₁ k₂, Valid a k₁ ∧ Valid b k₂ ∧ k = k₁ * k₂
  valid_lift_one : ∀ h c w, ValidLift h 1 c w → w = c
  valid_lift_valid : ∀ h d c w, Odd h → ValidLift h d c w → Valid h w
  valid_lift_step : ∀ h d c w r, Odd h → r.Prime → r ∣ d → d ∣ h → ValidLift h d c w →
    ∃ b f, ValidLift (h / r) (d / r) c b ∧
      r * w = b + (r ^ 2 - 1) * f ∧
      1 ≤ f ∧ f ≤ b ∧ Odd f ∧ f % r = b % r ∧
      (¬ r ∣ (h / r) → ∃ u, u ∣ (h / r) ∧ u % r = (h / r) % r ∧ Valid u f)
  valid_sylow : ∀ t k p, Odd t → Valid t k → p.Prime → p ∣ t → t.factorization p ≤ 2 →
    (∀ q, ¬ HasArrowArith t k p q) →
    let x := p ^ t.factorization p
    let h := t / x
    (∃ d w c, d ∣ Nat.gcd h (x - 1) ∧ Valid (h / d) c ∧ ValidLift h d c w ∧
      k = w + (x - 1) / d * c) ∨
    (t.factorization p = 2 ∧
      ∃ d e z w a b c, d ≤ e ∧
        d ∣ Nat.gcd h (p - 1) ∧ e ∣ Nat.gcd h (p - 1) ∧
        d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd h (d * e) ∧
        Valid (h / z) c ∧
        ValidLift (h / d) (z / d) c a ∧ ValidLift (h / e) (z / e) c b ∧
        ValidLift h d a w ∧ ValidLift h e b w ∧
        k = w + (p - 1) / d * a + (p - 1) / e * b + (p - 1) * (p - 1) / z * c)
  valid_isolated : ∀ n k p, Odd n → Valid n k → Nat.Coprime n k → p.Prime → p ∣ n →
    (∀ q, ¬ HasArrowArith n k p q) → (∀ q, ¬ HasArrowArith n k q p) →
    3 ≤ n.factorization p ∧ k ≤ nonabelianBoundArith n p

theorem SieveModel.valid_prime_pow (M : SieveModel) {p a k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hv : M.Valid (p ^ a) k) :
    k = p ^ a ∨ k ≤ nonabelianBoundArith (p ^ a) p := by
  by_cases ha : a = 0
  · subst ha; left; exact M.valid_one k hv
  · by_cases hk : k = p ^ a
    · exact Or.inl hk
    · right
      have hmin : (p ^ a).minFac = p := by
        have hne1 : p ^ a ≠ 1 := by
          have : 2 ≤ p := hp.two_le
          have : 2 ≤ p ^ a := le_trans this (Nat.le_self_pow ha p)
          omega
        have hmp : (p ^ a).minFac.Prime := Nat.minFac_prime hne1
        have hdvd : (p ^ a).minFac ∣ p ^ a := Nat.minFac_dvd (p ^ a)
        have hdp : (p ^ a).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
        exact (hp.eq_one_or_self_of_dvd _ hdp).resolve_left hmp.ne_one
      have h := M.valid_nonabelian (p ^ a) k (hodd.pow) hv hk
      rwa [hmin] at h

theorem SieveModel.valid_sylow_of_bound (M : SieveModel) {t k a p : ℕ}
    (hodd : Odd t) (hv : M.Valid t k) (hak : a ≤ k)
    (hp : p.Prime) (hpt : p ∣ t) (he : t.factorization p ≤ 2)
    (hno : ∀ q, ¬ HasArrowArith t a p q) :
    let x := p ^ t.factorization p
    let h := t / x
    (∃ d w c, d ∣ Nat.gcd h (x - 1) ∧ M.Valid (h / d) c ∧ M.ValidLift h d c w ∧
      k = w + (x - 1) / d * c) ∨
    (t.factorization p = 2 ∧
      ∃ d e z w a₁ b₁ c, d ≤ e ∧
        d ∣ Nat.gcd h (p - 1) ∧ e ∣ Nat.gcd h (p - 1) ∧
        d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd h (d * e) ∧
        M.Valid (h / z) c ∧
        M.ValidLift (h / d) (z / d) c a₁ ∧ M.ValidLift (h / e) (z / e) c b₁ ∧
        M.ValidLift h d a₁ w ∧ M.ValidLift h e b₁ w ∧
        k = w + (p - 1) / d * a₁ + (p - 1) / e * b₁ + (p - 1) * (p - 1) / z * c) :=
  M.valid_sylow t k p hodd hv hp hpt he (fun q hq => hno q (hq.mono_left hak))

/-! ## Section 2: Balanced Binary Trees (`NSet`, `VTree`) and List Helpers -/

inductive NSet where
  | leaf
  | node (v : Nat) (l r : NSet)

def NSet.mem (x : Nat) : NSet → Bool
  | .leaf => false
  | .node v l r =>
    match Nat.beq x v with
    | true => true
    | false =>
      match Nat.ble (Nat.add x 1) v with
      | true => l.mem x
      | false => r.mem x

def NSet.all (p : Nat → Bool) : NSet → Bool
  | .leaf => true
  | .node v l r =>
    match p v with
    | false => false
    | true =>
      match l.all p with
      | false => false
      | true => r.all p

def NSet.any (p : Nat → Bool) : NSet → Bool
  | .leaf => false
  | .node v l r =>
    match p v with
    | true => true
    | false =>
      match l.any p with
      | true => true
      | false => r.any p

theorem NSet.all_true_of_mem : ∀ {s : NSet} {p : Nat → Bool},
    s.all p = true → ∀ {x : Nat}, s.mem x = true → p x = true
  | .leaf, _, _, _, hx => by simp [NSet.mem] at hx
  | .node v l r, p, hall, x, hx => by
    simp only [NSet.all] at hall
    split at hall
    · contradiction
    · rename_i hpv
      split at hall
      · contradiction
      · rename_i hl
        simp only [NSet.mem] at hx
        split at hx
        · rename_i heq
          have : x = v := Nat.eq_of_beq_eq_true heq
          subst this; exact hpv
        · split at hx
          · exact NSet.all_true_of_mem hl hx
          · exact NSet.all_true_of_mem hall hx

theorem NSet.any_false_of_mem : ∀ {s : NSet} {p : Nat → Bool},
    s.any p = false → ∀ {x : Nat}, s.mem x = true → p x = false
  | .leaf, _, _, _, hx => by simp [NSet.mem] at hx
  | .node v l r, p, hany, x, hx => by
    simp only [NSet.any] at hany
    split at hany
    · contradiction
    · rename_i hpv
      split at hany
      · contradiction
      · rename_i hl
        simp only [NSet.mem] at hx
        split at hx
        · rename_i heq
          have : x = v := Nat.eq_of_beq_eq_true heq
          subst this; exact hpv
        · split at hx
          · exact NSet.any_false_of_mem hl hx
          · exact NSet.any_false_of_mem hany hx

inductive VTree where
  | leaf
  | node (k : Nat) (v : NSet) (l r : VTree)

def VTree.lookup (t : Nat) : VTree → Option NSet
  | .leaf => none
  | .node k v l r =>
    match Nat.beq t k with
    | true => some v
    | false =>
      match Nat.ble (Nat.add t 1) k with
      | true => l.lookup t
      | false => r.lookup t

def VTree.all (p : Nat → NSet → Bool) : VTree → Bool
  | .leaf => true
  | .node k v l r =>
    match p k v with
    | false => false
    | true =>
      match l.all p with
      | false => false
      | true => r.all p

theorem VTree.lookup_all : ∀ {vt : VTree} {p : Nat → NSet → Bool},
    vt.all p = true → ∀ {t : Nat} {s : NSet}, vt.lookup t = some s → p t s = true
  | .leaf, _, _, _, _, hl => by simp [VTree.lookup] at hl
  | .node k v l r, p, hall, t, s, hl => by
    simp only [VTree.all] at hall
    split at hall
    · contradiction
    · rename_i hpk
      split at hall
      · contradiction
      · rename_i hll
        simp only [VTree.lookup] at hl
        split at hl
        · rename_i heq
          have ht : t = k := Nat.eq_of_beq_eq_true heq
          have hs : v = s := Option.some.inj hl
          subst ht; subst hs; exact hpk
        · split at hl
          · exact VTree.lookup_all hll hl
          · exact VTree.lookup_all hall hl

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => match p x with | true => listAll p xs | false => false

def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => match p x with | true => true | false => listAny p xs

theorem listAll_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, listAll p l = true ↔ ∀ x ∈ l, p x = true
  | [] => by simp [listAll]
  | x :: xs => by
    simp only [listAll, List.mem_cons, forall_eq_or_imp]
    cases hpx : p x <;> simp [listAll_iff]

theorem listAny_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, listAny p l = true ↔ ∃ x ∈ l, p x = true
  | [] => by simp [listAny]
  | x :: xs => by
    simp only [listAny, List.mem_cons, exists_eq_or_imp]
    cases hpx : p x <;> simp [listAny_iff]

theorem listAny_eq_false_iff {α : Type} {p : α → Bool} {l : List α} :
    listAny p l = false ↔ ∀ x ∈ l, p x = false := by
  constructor
  · intro h x hx
    cases hpx : p x
    · rfl
    · have : listAny p l = true := listAny_iff.mpr ⟨x, hx, hpx⟩
      rw [h] at this; contradiction
  · intro h
    cases hl : listAny p l
    · rfl
    · obtain ⟨x, hx, hpx⟩ := listAny_iff.mp hl
      rw [h x hx] at hpx; contradiction

/-! ## Section 3: Exact Prime Factorization and Divisors -/

inductive PList where
  | nil
  | cons (p p2 : Nat) (rest : PList)

def PList.toList : PList → List Nat
  | .nil => []
  | .cons p _ rest => p :: rest.toList

def oddPrimes337 : PList :=
  .cons 3 9 (.cons 5 25 (.cons 7 49 (.cons 11 121 (.cons 13 169 (.cons 17 289 (.cons 19 361 (.cons 23 529 (.cons 29 841 (.cons 31 961 (.cons 37 1369 (.cons 41 1681 (.cons 43 1849 (.cons 47 2209 (.cons 53 2809 (.cons 59 3481 (.cons 61 3721 (.cons 67 4489 (.cons 71 5041 (.cons 73 5329 (.cons 79 6241 (.cons 83 6889 (.cons 89 7921 (.cons 97 9409 (.cons 101 10201 (.cons 103 10609 (.cons 107 11449 (.cons 109 11881 (.cons 113 12769 (.cons 127 16129 (.cons 131 17161 (.cons 137 18769 (.cons 139 19321 (.cons 149 22201 (.cons 151 22801 (.cons 157 24649 (.cons 163 26569 (.cons 167 27889 (.cons 173 29929 (.cons 179 32041 (.cons 181 32761 (.cons 191 36481 (.cons 193 37249 (.cons 197 38809 (.cons 199 39601 (.cons 211 44521 (.cons 223 49729 (.cons 227 51529 (.cons 229 52441 (.cons 233 54289 (.cons 239 57121 (.cons 241 58081 (.cons 251 63001 (.cons 257 66049 (.cons 263 69169 (.cons 269 72361 (.cons 271 73441 (.cons 277 76729 (.cons 281 78961 (.cons 283 80089 (.cons 293 85849 (.cons 307 94249 (.cons 311 96721 (.cons 313 97969 (.cons 317 100489 (.cons 331 109561 (.cons 337 113569 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def stripPow (m p : Nat) : Nat → Nat × Nat
  | 0 => (0, m)
  | fuel + 1 =>
    match Nat.beq (Nat.mod m p) 0 with
    | true =>
      let (e, r) := stripPow (Nat.div m p) p fuel
      (e + 1, r)
    | false => (0, m)

def factorLoop (m : Nat) : PList → List (Nat × Nat)
  | .nil => match Nat.ble 2 m with | true => [(m, 1)] | false => []
  | .cons p p2 ps =>
    match Nat.ble p2 m with
    | false => match Nat.ble 2 m with | true => [(m, 1)] | false => []
    | true =>
      match Nat.beq (Nat.mod m p) 0 with
      | true =>
        let (e, r) := stripPow (Nat.div m p) p 16
        (p, e + 1) :: factorLoop r ps
      | false => factorLoop m ps

def factorOdd (n : Nat) : List (Nat × Nat) :=
  factorLoop n oddPrimes337

def mulPowDivs (p : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0, acc, ds, out => ds.foldr (fun d l => Nat.mul acc d :: l) out
  | e + 1, acc, ds, out =>
    let out' := ds.foldr (fun d l => Nat.mul acc d :: l) out
    mulPowDivs p e (Nat.mul acc p) ds out'

def divsOfFactors : List (Nat × Nat) → List Nat
  | [] => [1]
  | (p, e) :: rest => mulPowDivs p e 1 (divsOfFactors rest) []

def divisorsOdd (n : Nat) : List Nat :=
  divsOfFactors (factorOdd n)

/-- Complete, strictly increasing prime factorization predicate. -/
def IsFactorization (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  (∀ pe ∈ fs, pe.1.Prime ∧ 1 ≤ pe.2 ∧ n.factorization pe.1 = pe.2) ∧
  (∀ p, p.Prime → p ∣ n → (p, n.factorization p) ∈ fs) ∧
  (fs.map Prod.fst).Pairwise (· < ·) ∧
  n = (fs.map (fun pe => pe.1 ^ pe.2)).prod

theorem odd_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hodd : Odd b) : Odd a := by
  rcases hdvd with ⟨c, rfl⟩
  rw [Nat.odd_iff] at hodd ⊢
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · rw [Nat.mul_mod, h0] at hodd; simp at hodd
  · exact h1

theorem odd_div_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hodd : Odd b) : Odd (b / a) :=
  odd_of_dvd (Nat.div_dvd_of_dvd hdvd) hodd

theorem pos_of_odd {a : ℕ} (h : Odd a) : 1 ≤ a := by
  rcases h with ⟨m, hm⟩; omega

theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem nat_beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl

theorem coprime_list_prod_right {a : ℕ} : ∀ {l : List ℕ},
    (∀ x ∈ l, Nat.Coprime a x) → Nat.Coprime a l.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h => (h x (by simp)).mul_right
      (coprime_list_prod_right (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem stripPow_spec : ∀ fuel m p, 2 ≤ p → 1 ≤ m → m < p ^ fuel →
    let res := stripPow m p fuel
    m = p ^ res.1 * res.2 ∧ ¬ p ∣ res.2
  | 0, m, p, _, hm1, hlt => by
    simp only [pow_zero] at hlt; omega
  | fuel + 1, m, p, hp, hm1, hlt => by
    simp only [stripPow]
    split
    · rename_i hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      have hpm : p ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hmp1 : 1 ≤ m / p := Nat.div_pos hpm (by omega)
      have hlt' : m / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        calc m < p ^ (fuel + 1) := hlt
          _ = p ^ fuel * p := by rw [Nat.pow_succ]
      have ih := stripPow_spec fuel (m / p) p hp hmp1 hlt'
      dsimp only at ih ⊢
      rcases heq : stripPow (m / p) p fuel with ⟨e, r⟩
      rw [heq] at ih
      refine ⟨?_, ih.2⟩
      have hmp : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      calc m = p * (m / p) := hmp
        _ = p * (p ^ e * r) := by rw [ih.1]
        _ = p ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
    · rename_i hmod
      refine ⟨by simp, ?_⟩
      intro hdvd
      have h0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hbeq : Nat.beq (Nat.mod m p) 0 = true := Nat.beq_eq.mpr h0
      rw [hbeq] at hmod; contradiction

def isPrimeSmall (n : Nat) : Bool :=
  Nat.ble 2 n &&
  listAll (fun d => Nat.ble n d || !(Nat.beq (Nat.mod n d) 0)) [2, 3, 5, 7, 11, 13, 17]

theorem isPrimeSmall_iff {n : ℕ} (hn : n < 361) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, listAll_iff, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq] at h
    rcases h with ⟨hn2, hdivs⟩
    by_contra hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : n.minFac < 19 := by by_contra h; have := Nat.mul_le_mul (by omega : 19 ≤ n.minFac) (by omega : 19 ≤ n.minFac); omega
    have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
      have hsmall : ∀ q < 19, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by decide
      exact hsmall n.minFac hmlt hmp
    have hcase := hdivs n.minFac hmem
    rcases hcase with hle | hndvd
    · have h2 : 2 ≤ n.minFac := hmp.two_le
      have hmul : 2 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ h2
      omega
    · have : Nat.beq (Nat.mod n n.minFac) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hmd)
      rw [this] at hndvd; contradiction
  · intro hp
    simp only [isPrimeSmall, Bool.and_eq_true, listAll_iff, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq]
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases hnd : n ≤ d
    · exact Or.inl hnd
    · right
      cases hb : Nat.beq (Nat.mod n d) 0
      · rfl
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
        have hd2 : 2 ≤ d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

def PList.checkOk : PList → Nat → Bool
  | .nil, _ => true
  | .cons p p2 rest, prev =>
    Nat.ble (prev + 1) p && Nat.ble p 360 && Nat.beq p2 (p * p) && isPrimeSmall p && rest.checkOk p

def checkOddPrimesComplete : Nat → Bool
  | 0 => true
  | n + 1 =>
    (if Nat.beq (Nat.mod n 2) 1 && isPrimeSmall n then oddPrimes337.toList.contains n else true) &&
    checkOddPrimesComplete n

theorem oddPrimes337_ok_bool : oddPrimes337.checkOk 2 = true := by decide +kernel
theorem oddPrimes337_complete_bool : checkOddPrimesComplete 347 = true := by decide +kernel

theorem PList.checkOk_spec : ∀ (ps : PList) (prev : Nat), ps.checkOk prev = true →
    (∀ p ∈ ps.toList, prev < p ∧ p.Prime) ∧
    ps.toList.Pairwise (· < ·) ∧
    (∀ p p2 rest, ps = .cons p p2 rest → p2 = p * p ∧ rest.checkOk p = true)
  | .nil, _, _ => by simp [PList.toList]
  | .cons p p2 rest, prev, hok => by
    simp only [PList.checkOk, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hlt, hle360⟩, hp2⟩, hp⟩, hrest⟩
    have hlt' : prev < p := by
      have := Nat.le_of_ble_eq_true hlt; omega
    have hlt361 : p < 361 := by
      have := Nat.le_of_ble_eq_true hle360; omega
    have hp2' : p2 = p * p := Nat.eq_of_beq_eq_true hp2
    have hp' : p.Prime := (isPrimeSmall_iff hlt361).mp hp
    have ih := PList.checkOk_spec rest p hrest
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [PList.toList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hlt', hp'⟩
      · have := ih.1 q hq
        exact ⟨lt_trans hlt' this.1, this.2⟩
    · simp only [PList.toList, List.pairwise_cons]
      exact ⟨fun q hq => (ih.1 q hq).1, ih.2.1⟩
    · intro p' p2' rest' heq
      cases heq
      exact ⟨hp2', hrest⟩

theorem mem_oddPrimes337_of_prime : ∀ {n : ℕ}, n < 347 → Odd n → n.Prime → n ∈ oddPrimes337.toList := by
  have aux : ∀ B, B ≤ 347 → checkOddPrimesComplete B = true → ∀ n < B, Odd n → n.Prime → n ∈ oddPrimes337.toList := by
    intro B
    induction B with
    | zero => intro _ _ n hn; omega
    | succ B ih =>
      intro hB h n hn hodd hp
      simp only [checkOddPrimesComplete, Bool.and_eq_true] at h
      by_cases hlt : n < B
      · exact ih (by omega) h.2 n hlt hodd hp
      · have hEq : n = B := by omega
        subst hEq
        have h1 := h.1
        rw [Nat.odd_iff] at hodd
        have hps : isPrimeSmall n = true := (isPrimeSmall_iff (by omega)).mpr hp
        have hmod : Nat.beq (Nat.mod n 2) 1 = true := Nat.beq_eq.mpr hodd
        rw [hmod, hps] at h1
        exact List.mem_of_elem_eq_true (by simpa using h1)
  exact aux 347 (le_refl 347) oddPrimes337_complete_bool

theorem factorLoop_spec : ∀ (ps : PList) (prev m : ℕ),
    ps.checkOk prev = true →
    2 ≤ prev →
    1 ≤ m →
    m < 3 ^ 16 →
    (∀ q, q.Prime → q ∣ m → prev < q) →
    (∀ q, q.Prime → q ∣ m → q * q ≤ m → q ∈ ps.toList) →
    IsFactorization m (factorLoop m ps) := by
  intro ps
  induction ps with
  | nil =>
    intro prev m _ _ hm1 _ _ hcov
    simp only [factorLoop]
    by_cases hm2 : 2 ≤ m
    · have hble : Nat.ble 2 m = true := Nat.ble_eq.mpr hm2
      rw [hble]
      have hmp : m.Prime := by
        by_contra hnp
        have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
        have hmin_sq : m.minFac * m.minFac ≤ m := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hmem := hcov m.minFac hmin_p hmin_d hmin_sq
        simp [PList.toList] at hmem
      refine ⟨?_, ?_, by simp, by simp⟩
      · intro pe hpe; simp at hpe; rcases hpe with ⟨rfl, rfl⟩
        exact ⟨hmp, le_refl 1, hmp.factorization_self⟩
      · intro q hq hqm
        have : q = m := (hmp.eq_one_or_self_of_dvd q hqm).resolve_left hq.ne_one
        subst this; simp [hmp.factorization_self]
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      have hble : Nat.ble 2 1 = false := by decide
      rw [hble]
      refine ⟨by simp, ?_, by simp, by simp⟩
      intro q hq hq1
      exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
  | cons p p2 rest ih =>
    intro prev m hok hprev hm1 hmlt hgt hcov
    have hspec := PList.checkOk_spec (.cons p p2 rest) prev hok
    have hp_info := hspec.1 p (by simp [PList.toList])
    have hp_gt : prev < p := hp_info.1
    have hp_prime : p.Prime := hp_info.2
    have ⟨hp2, hrest_ok⟩ := hspec.2.2 p p2 rest rfl
    have hp3 : 3 ≤ p := by omega
    simp only [factorLoop]
    by_cases hp2m : p2 ≤ m
    · have hble : Nat.ble p2 m = true := Nat.ble_eq.mpr hp2m
      simp only [hble]
      by_cases hpdvd : p ∣ m
      · have hmod : Nat.beq (Nat.mod m p) 0 = true := by
          rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hpdvd
        simp only [hmod]
        have hmlt_p : m / p < p ^ 16 := by
          calc m / p ≤ m := Nat.div_le_self m p
            _ < 3 ^ 16 := hmlt
            _ ≤ p ^ 16 := Nat.pow_le_pow_left hp3 16
        have hmp1 : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp_prime.pos
        have hstrip := stripPow_spec 16 (m / p) p hp_prime.two_le hmp1 hmlt_p
        dsimp only at hstrip
        rcases hsr : stripPow (m / p) p 16 with ⟨e, r⟩
        rw [hsr] at hstrip
        dsimp only at hstrip ⊢
        have hm_eq : m = p ^ (e + 1) * r := by
          calc m = p * (m / p) := (Nat.mul_div_cancel' hpdvd).symm
            _ = p * (p ^ e * r) := by rw [hstrip.1]
            _ = p ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have : r = 0 := by omega
          subst this; simp at hm_eq; omega
        have hr_lt : r < 3 ^ 16 := by
          have : r ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left r (Nat.pow_pos hp_prime.pos)
          omega
        have hr_gt : ∀ q, q.Prime → q ∣ r → p < q := by
          intro q hq hqr
          have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqr _
          have hq_ne_p : q ≠ p := by intro h; subst h; exact hstrip.2 hqr
          by_cases hqsq : q * q ≤ m
          · have hmem := hcov q hq hqm hqsq
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd rfl hq_ne_p
            · exact ((PList.checkOk_spec rest p hrest_ok).1 q hmem).1
          · by_contra hle; have h1 : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
        have hr_cov : ∀ q, q.Prime → q ∣ r → q * q ≤ r → q ∈ rest.toList := by
          intro q hq hqr hqsq
          have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqr _
          have hrm : r ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left r (Nat.pow_pos hp_prime.pos)
          have hmem := hcov q hq hqm (le_trans hqsq hrm)
          simp only [PList.toList, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hqr hstrip.2
          · exact hmem
        have ih_r := ih p r hrest_ok (by omega) hr_pos hr_lt hr_gt hr_cov
        have hfac_m : m.factorization = (p ^ (e + 1)).factorization + r.factorization := by
          rw [hm_eq]
          exact Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp_prime.pos)) (by omega)
        have hfac_p : m.factorization p = e + 1 := by
          rw [hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hstrip.2, add_zero]
        have hfac_other : ∀ q, q ≠ p → m.factorization q = r.factorization q := by
          intro q hqp
          rw [hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime,
            Finsupp.single_eq_of_ne hqp, zero_add]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro pe hpe
          simp only [List.mem_cons] at hpe
          rcases hpe with rfl | hpe
          · exact ⟨hp_prime, by omega, hfac_p⟩
          · obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
            have hq_gt_p : p < pe.1 := hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
            exact ⟨hqp, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
        · intro q hq hqm
          by_cases hqp : q = p
          · subst hqp; simp [hfac_p]
          · have hqr : q ∣ r := by
              rw [hm_eq] at hqm
              exact (Nat.Coprime.dvd_of_dvd_mul_left
                ((hq.coprime_iff_not_dvd.mpr fun h => hqp ((hp_prime.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqm)
            have hmem := ih_r.2.1 q hq hqr
            rw [hfac_other q hqp]
            exact List.mem_cons_of_mem _ hmem
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih_r.2.2.1⟩
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨pe, hpe, rfl⟩
          obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
          exact hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
        · simp only [List.map_cons, List.prod_cons]
          rw [← ih_r.2.2.2]
          exact hm_eq
      · have hmod : Nat.beq (Nat.mod m p) 0 = false := by
          cases h : Nat.beq (Nat.mod m p) 0
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hpdvd
        rw [hmod]
        have hm_gt : ∀ q, q.Prime → q ∣ m → p < q := by
          intro q hq hqm
          have hq_ne_p : q ≠ p := by intro h; subst h; exact hpdvd hqm
          by_cases hqsq : q * q ≤ m
          · have hmem := hcov q hq hqm hqsq
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd rfl hq_ne_p
            · exact ((PList.checkOk_spec rest p hrest_ok).1 q hmem).1
          · by_contra hle; have h1 : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
        have hm_cov : ∀ q, q.Prime → q ∣ m → q * q ≤ m → q ∈ rest.toList := by
          intro q hq hqm hqsq
          have hmem := hcov q hq hqm hqsq
          simp only [PList.toList, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hqm hpdvd
          · exact hmem
        exact ih p m hrest_ok (by omega) hm1 hmlt hm_gt hm_cov
    · have hble : Nat.ble p2 m = false := by
        cases h : Nat.ble p2 m
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hp2m
      rw [hble]
      by_cases hm2 : 2 ≤ m
      · have hble2 : Nat.ble 2 m = true := Nat.ble_eq.mpr hm2
        rw [hble2]
        have hmp : m.Prime := by
          by_contra hnp
          have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
          have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
          have hmin_sq : m.minFac * m.minFac ≤ m := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmem := hcov m.minFac hmin_p hmin_d hmin_sq
          have hge_p : p ≤ m.minFac := by
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact le_refl _
            · exact le_of_lt ((PList.checkOk_spec rest p hrest_ok).1 _ hmem).1
          have : p2 ≤ m.minFac * m.minFac := by rw [hp2]; exact Nat.mul_le_mul hge_p hge_p
          omega
        refine ⟨?_, ?_, by simp, by simp⟩
        · intro pe hpe; simp at hpe; rcases hpe with ⟨rfl, rfl⟩
          exact ⟨hmp, le_refl 1, hmp.factorization_self⟩
        · intro q hq hqm
          have : q = m := (hmp.eq_one_or_self_of_dvd q hqm).resolve_left hq.ne_one
          subst this; simp [hmp.factorization_self]
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        have hble2 : Nat.ble 2 1 = false := by decide
        rw [hble2]
        refine ⟨by simp, ?_, by simp, by simp⟩
        intro q hq hq1
        exact absurd (Nat.dvd_one.mp hq1) hq.ne_one

def oddPrimes337Tail : PList :=
  match oddPrimes337 with
  | .cons _ _ rest => rest
  | .nil => .nil

theorem oddPrimes337_eq_cons : oddPrimes337 = .cons 3 9 oddPrimes337Tail := rfl
theorem oddPrimes337Tail_ok : oddPrimes337Tail.checkOk 3 = true := by decide +kernel

theorem factorLoop_cons_dvd {m p p2 : ℕ} {rest : PList}
    (hp2 : p2 ≤ m) (hpdvd : p ∣ m) :
    factorLoop m (.cons p p2 rest) =
      let (e, r) := stripPow (m / p) p 16
      (p, e + 1) :: factorLoop r rest := by
  simp only [factorLoop, nat_mod_eq, nat_div_eq, Nat.ble_eq.mpr hp2, Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hpdvd)]

theorem factorOdd_spec {n : ℕ} (hodd : Odd n) (hn1 : 1 ≤ n)
    (hbound : n ≤ 120408 ∨ (3 ∣ n ∧ n ≤ 361224)) :
    IsFactorization n (factorOdd n) := by
  have hgt : ∀ q, q.Prime → q ∣ n → 2 < q := by
    intro q hq hqn
    have hqodd : Odd q := odd_of_dvd hqn hodd
    have hq2 := hq.two_le
    rw [Nat.odd_iff] at hqodd; omega
  rcases hbound with hle | ⟨h3, hle⟩
  · refine factorLoop_spec oddPrimes337 2 n oddPrimes337_ok_bool (le_refl 2) hn1 (by omega) hgt ?_
    intro q hq hqn hqsq
    have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
    exact mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqn hodd) hq
  · by_cases h9 : 9 ≤ n
    · unfold factorOdd
      rw [oddPrimes337_eq_cons, factorLoop_cons_dvd h9 h3]
      have hn3_1 : 1 ≤ n / 3 := Nat.div_pos (by omega) (by omega)
      have hstrip := stripPow_spec 16 (n / 3) 3 (by decide) hn3_1 (by omega)
      dsimp only at hstrip
      rcases hsr : stripPow (n / 3) 3 16 with ⟨e, r⟩
      rw [hsr] at hstrip
      dsimp only at hstrip ⊢
      have hn_eq : n = 3 ^ (e + 1) * r := by
        calc n = 3 * (n / 3) := (Nat.mul_div_cancel' h3).symm
          _ = 3 * (3 ^ e * r) := by rw [hstrip.1]
          _ = 3 ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
      have hr_le : r ≤ 120408 := by
        have : 3 * r ≤ n := by
          rw [hn_eq]
          have : 3 ≤ 3 ^ (e + 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul_right r this
        omega
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this; simp at hn_eq; omega
      have hr_odd : Odd r := odd_of_dvd (by rw [hn_eq]; exact dvd_mul_left r _) hodd
      have hr_gt : ∀ q, q.Prime → q ∣ r → 3 < q := by
        intro q hq hqr
        have hqodd : Odd q := odd_of_dvd hqr hr_odd
        have hq3 : q ≠ 3 := by intro h; subst h; exact hstrip.2 hqr
        have hq2 := hq.two_le
        rw [Nat.odd_iff] at hqodd; omega
      have hr_cov : ∀ q, q.Prime → q ∣ r → q * q ≤ r → q ∈ oddPrimes337Tail.toList := by
        intro q hq hqr hqsq
        have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
        have hmem := mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqr hr_odd) hq
        have hq3 : q ≠ 3 := by intro h; subst h; exact hstrip.2 hqr
        rw [oddPrimes337_eq_cons] at hmem
        simp only [PList.toList, List.mem_cons] at hmem
        exact hmem.resolve_left hq3
      have ih_r := factorLoop_spec oddPrimes337Tail 3 r oddPrimes337Tail_ok (by omega) hr_pos (by omega) hr_gt hr_cov
      have hp3 : Nat.Prime 3 := by decide
      have hfac_n : n.factorization = (3 ^ (e + 1)).factorization + r.factorization := by
        rw [hn_eq]
        exact Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp3.pos)) (by omega)
      have hfac_3 : n.factorization 3 = e + 1 := by
        rw [hfac_n, Finsupp.add_apply, Nat.Prime.factorization_pow hp3,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hstrip.2, add_zero]
      have hfac_other : ∀ q, q ≠ 3 → n.factorization q = r.factorization q := by
        intro q hq3
        rw [hfac_n, Finsupp.add_apply, Nat.Prime.factorization_pow hp3,
          Finsupp.single_eq_of_ne hq3, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro pe hpe
        simp only [List.mem_cons] at hpe
        rcases hpe with rfl | hpe
        · exact ⟨hp3, by omega, hfac_3⟩
        · obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
          have hq_gt : 3 < pe.1 := hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
          exact ⟨hqp, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
      · intro q hq hqn
        by_cases hq3 : q = 3
        · subst hq3; simp [hfac_3]
        · have hqr : q ∣ r := by
            rw [hn_eq] at hqn
            exact (Nat.Coprime.dvd_of_dvd_mul_left
              ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((hp3.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqn)
          have hmem := ih_r.2.1 q hq hqr
          rw [hfac_other q hq3]
          exact List.mem_cons_of_mem _ hmem
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih_r.2.2.1⟩
        intro q hq
        rw [List.mem_map] at hq
        rcases hq with ⟨pe, hpe, rfl⟩
        obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
        exact hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
      · simp only [List.map_cons, List.prod_cons]
        rw [← ih_r.2.2.2]
        exact hn_eq
    · refine factorLoop_spec oddPrimes337 2 n oddPrimes337_ok_bool (le_refl 2) hn1 (by omega) hgt ?_
      intro q hq hqn hqsq
      have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
      exact mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqn hodd) hq

theorem IsFactorization.minFac_eq {n p e : ℕ} {rest : List (ℕ × ℕ)}
    (hfs : IsFactorization n ((p, e) :: rest)) : n.minFac = p := by
  have hp_info := hfs.1 (p, e) (by simp)
  dsimp only at hp_info
  have hp : p.Prime := hp_info.1
  have hpdvd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hn1 : n ≠ 1 := by
    intro h; subst h; exact hp.ne_one (Nat.dvd_one.mp hpdvd)
  have hmp : n.minFac.Prime := Nat.minFac_prime hn1
  have hmd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem := hfs.2.1 n.minFac hmp hmd
  simp only [List.mem_cons] at hmem
  rcases hmem with heq | hmem
  · exact (Prod.mk.inj heq).1
  · have hlt : p < n.minFac := by
      have hpairs := hfs.2.2.1
      simp only [List.map_cons, List.pairwise_cons] at hpairs
      exact hpairs.1 n.minFac (List.mem_map.mpr ⟨(n.minFac, n.factorization n.minFac), hmem, rfl⟩)
    have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvd
    omega

theorem mem_foldr_mul {acc : ℕ} {ds out : List ℕ} {x : ℕ} :
    x ∈ ds.foldr (fun d l => Nat.mul acc d :: l) out ↔ (∃ d ∈ ds, x = acc * d) ∨ x ∈ out := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨d', hd', rfl⟩ | hout)
      · exact Or.inl ⟨d, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨d', Or.inr hd', rfl⟩
      · exact Or.inr hout
    · rintro (⟨d', rfl | hd', rfl⟩ | hout)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d', hd', rfl⟩)
      · exact Or.inr (Or.inr hout)

theorem mem_mulPowDivs {p : ℕ} : ∀ e acc ds out x,
    (∃ j ≤ e, ∃ d ∈ ds, x = acc * p ^ j * d) ∨ x ∈ out →
    x ∈ mulPowDivs p e acc ds out
  | 0, acc, ds, out, x, h => by
    simp only [mulPowDivs, mem_foldr_mul]
    rcases h with ⟨j, hj, d, hd, rfl⟩ | hout
    · have : j = 0 := by omega
      subst this; exact Or.inl ⟨d, hd, by simp⟩
    · exact Or.inr hout
  | e + 1, acc, ds, out, x, h => by
    simp only [mulPowDivs]
    apply mem_mulPowDivs e (Nat.mul acc p) ds _ x
    rcases h with ⟨j, hj, d, hd, rfl⟩ | hout
    · cases j with
      | zero =>
        right
        rw [mem_foldr_mul]
        exact Or.inl ⟨d, hd, by simp⟩
      | succ j' =>
        left
        refine ⟨j', by omega, d, hd, ?_⟩
        simp only [nat_mul_eq]; rw [Nat.pow_succ']; ring
    · right
      rw [mem_foldr_mul]
      exact Or.inr hout

theorem mem_divsOfFactors : ∀ {fs : List (ℕ × ℕ)} {m d : ℕ},
    (∀ pe ∈ fs, pe.1.Prime) →
    m = (fs.map (fun pe => pe.1 ^ pe.2)).prod →
    d ∣ m → d ∈ divsOfFactors fs
  | [], m, d, _, hm, hd => by
    simp only [List.map_nil, List.prod_nil] at hm
    subst hm
    have : d = 1 := Nat.dvd_one.mp hd
    subst this; simp [divsOfFactors]
  | (p, e) :: rest, m, d, hpr, hm, hd => by
    simp only [List.map_cons, List.prod_cons] at hm
    rw [hm] at hd
    obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    have hp : p.Prime := hpr (p, e) (by simp)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd1
    have hd2_mem := mem_divsOfFactors (fun pe hpe => hpr pe (List.mem_cons_of_mem _ hpe)) rfl hd2
    simp only [divsOfFactors]
    exact mem_mulPowDivs e 1 (divsOfFactors rest) [] (p ^ j * d₂)
      (Or.inl ⟨j, hj, d₂, hd2_mem, by simp⟩)

theorem mem_divisorsOdd {m d : ℕ} (hodd : Odd m) (hm1 : 1 ≤ m) (hle : m ≤ 120408)
    (hd : d ∣ m) : d ∈ divisorsOdd m := by
  have hfs := factorOdd_spec hodd hm1 (Or.inl hle)
  exact mem_divsOfFactors (fun pe hpe => (hfs.1 pe hpe).1) hfs.2.2.2 hd

/-! ## Section 4: Arrow Computations and Soundness -/

def nbBound (t p : Nat) : Nat :=
  Nat.div (Nat.mul t (Nat.sub (Nat.add (Nat.mul p p) p) 1)) (Nat.mul p (Nat.mul p p))

theorem nbBound_eq (t p : ℕ) : nbBound t p = nonabelianBoundArith t p := by
  unfold nbBound nonabelianBoundArith
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  have : p * (p * p) = p ^ 3 := by ring
  rw [this]

def hasArrowExpLoop (t a p q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, qi =>
    match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
    | true =>
      match Nat.ble (Nat.mul (Nat.mul a (Nat.mul p p)) qi) (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) with
      | true => true
      | false => hasArrowExpLoop t a p q rem (Nat.mul qi q)
    | false => hasArrowExpLoop t a p q rem (Nat.mul qi q)

def hasArrowPair (t a p q eq : Nat) : Bool :=
  match Nat.beq p q with
  | true => false
  | false => hasArrowExpLoop t a p q eq q

def hasOutArrow (fs : List (Nat × Nat)) (t a p : Nat) : Bool :=
  listAny (fun (q, eq) => hasArrowPair t a p q eq) fs

def hasInArrow (fs : List (Nat × Nat)) (t a p ep : Nat) : Bool :=
  listAny (fun (q, _) => hasArrowPair t a q p ep) fs

def maxArrowExpLoop (t p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, qi, best =>
    let best' :=
      match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
      | true =>
        let b := Nat.div (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) (Nat.mul (Nat.mul p p) qi)
        match Nat.ble (Nat.add best 1) b with | true => b | false => best
      | false => best
    maxArrowExpLoop t p q rem (Nat.mul qi q) best'

def maxArrowBound (fs : List (Nat × Nat)) (t : Nat) : Nat :=
  fs.foldl (fun acc (p, _) =>
    fs.foldl (fun acc2 (q, eq) =>
      match Nat.beq p q with | true => acc2 | false => maxArrowExpLoop t p q eq q acc2) acc) 0

theorem hasArrowExpLoop_false_spec (t a p q : ℕ) :
    ∀ rem k, hasArrowExpLoop t a p q rem (q ^ k) = false →
    ∀ i, k ≤ i → i < k + rem →
      ¬ (p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1))
  | 0, k, _, i, h1, h2 => by omega
  | rem + 1, k, h, i, h1, h2 => by
    simp only [hasArrowExpLoop] at h
    have hstep : q ^ k * q = q ^ (k + 1) := by rw [Nat.pow_succ]
    by_cases hik : i = k
    · subst hik
      rintro ⟨hdvd, hineq⟩
      have hmod : Nat.beq (Nat.mod (Nat.sub (q ^ i) 1) p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod] at h
      have hble : Nat.ble (Nat.mul (Nat.mul a (Nat.mul p p)) (q ^ i))
          (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1)) = true := by
        rw [Nat.ble_eq]
        have hp2 : p * p = p ^ 2 := by ring
        simpa [hp2] using hineq
      rw [hble] at h; contradiction
    · have hrec : hasArrowExpLoop t a p q rem (q ^ (k + 1)) = false := by
        rw [← hstep]
        split at h
        · split at h
          · contradiction
          · exact h
        · exact h
      exact hasArrowExpLoop_false_spec t a p q rem (k + 1) hrec i (by omega) (by omega)

theorem hasArrowPair_false_of {t a p q eq : ℕ} (ht0 : t ≠ 0)
    (heq : t.factorization q = eq) (h : hasArrowPair t a p q eq = false) :
    ¬ HasArrowArith t a p q := by
  rintro ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  simp only [hasArrowPair] at h
  have hneq : Nat.beq p q = false := by
    cases hb : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
  simp only [hneq] at h
  have hi_le : i ≤ eq := by
    rw [← heq]
    exact (hq.pow_dvd_iff_le_factorization ht0).mp hqi
  have h' : hasArrowExpLoop t a p q eq (q ^ 1) = false := by simpa using h
  exact hasArrowExpLoop_false_spec t a p q eq 1 h' i hi (by omega) ⟨hdvd, hineq⟩

theorem hasOutArrow_false_spec {t a p : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (h : hasOutArrow fs t a p = false) :
    ∀ q, ¬ HasArrowArith t a p q := by
  intro q hq
  have hmem : (q, t.factorization q) ∈ fs := hfs.2.1 q hq.2.1 hq.2.2.2.1
  have hpair := (listAny_eq_false_iff.mp h) (q, t.factorization q) hmem
  exact hasArrowPair_false_of ht0 rfl hpair hq

theorem hasInArrow_false_spec {t a p ep : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (hpe : (p, ep) ∈ fs)
    (h : hasInArrow fs t a p ep = false) :
    ∀ q, ¬ HasArrowArith t a q p := by
  intro q hq
  have hmem : (q, t.factorization q) ∈ fs := hfs.2.1 q hq.1 hq.2.2.1
  have hpair := (listAny_eq_false_iff.mp h) (q, t.factorization q) hmem
  have hep : t.factorization p = ep := (hfs.1 (p, ep) hpe).2.2
  exact hasArrowPair_false_of ht0 hep hpair hq

theorem maxArrowExpLoop_ge_best (t p q : ℕ) :
    ∀ rem qi best, best ≤ maxArrowExpLoop t p q rem qi best
  | 0, _, best => le_refl best
  | rem + 1, qi, best => by
    simp only [maxArrowExpLoop]
    have hle : best ≤ (match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
      | true =>
        let b := Nat.div (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) (Nat.mul (Nat.mul p p) qi)
        match Nat.ble (Nat.add best 1) b with | true => b | false => best
      | false => best) := by
      split
      · dsimp only
        split
        · rename_i hble; have hle' : best + 1 ≤ _ := Nat.le_of_ble_eq_true hble; omega
        · exact le_refl best
      · exact le_refl best
    exact le_trans hle (maxArrowExpLoop_ge_best t p q rem (Nat.mul qi q) _)

theorem maxArrowExpLoop_spec (t p q : ℕ) :
    ∀ rem k best i, k ≤ i → i < k + rem → p ∣ q ^ i - 1 →
      t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) ≤ maxArrowExpLoop t p q rem (q ^ k) best
  | 0, k, _, i, h1, h2, _ => by omega
  | rem + 1, k, best, i, h1, h2, hdvd => by
    simp only [maxArrowExpLoop]
    have hstep : q ^ k * q = q ^ (k + 1) := by rw [Nat.pow_succ]
    by_cases hik : i = k
    · subst hik
      have hmod : Nat.beq (Nat.mod (Nat.sub (q ^ i) 1) p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod]
      dsimp only
      have hp2 : p * p = p ^ 2 := by ring
      have hle_b : t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) ≤
          (match Nat.ble (Nat.add best 1)
            (Nat.div (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1))
              (Nat.mul (Nat.mul p p) (q ^ i))) with
          | true => Nat.div (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1))
              (Nat.mul (Nat.mul p p) (q ^ i))
          | false => best) := by
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
        split
        · simp [hp2]
        · rename_i hble
          have hnot : ¬ (best + 1 ≤ t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i)) := by
            intro h
            have : Nat.ble (best + 1) (t * (q ^ i + p * p - 1) / (p * p * q ^ i)) = true := by
              rw [Nat.ble_eq]; simpa [hp2] using h
            rw [this] at hble; contradiction
          omega
      exact le_trans hle_b (maxArrowExpLoop_ge_best t p q rem _ _)
    · rw [show Nat.mul (q ^ k) q = q ^ (k + 1) from hstep]
      exact maxArrowExpLoop_spec t p q rem (k + 1) _ i (by omega) (by omega) hdvd

theorem foldl_max_mono {α : Type} (f : ℕ → α → ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl f init
  | [], init => le_refl init
  | x :: xs, init => le_trans (hmono init x) (foldl_max_mono f hmono xs (f init x))

theorem foldl_ge_elem {α : Type} (f : ℕ → α → ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x) :
    ∀ (l : List α) (init : ℕ) (x : α), x ∈ l → ∀ b, (∀ a, b ≤ f a x) → b ≤ l.foldl f init
  | [], _, _, hx, _, _ => by simp at hx
  | y :: ys, init, x, hx, b, hb => by
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact le_trans (hb init) (foldl_max_mono f hmono ys (f init x))
    · exact foldl_ge_elem f hmono ys (f init y) x hmem b hb

theorem maxArrowBound_spec {t k p q : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (harr : HasArrowArith t k p q) :
    k ≤ maxArrowBound fs t := by
  rcases harr with ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  have hmem_p : (p, t.factorization p) ∈ fs := hfs.2.1 p hp hpt
  have hmem_q : (q, t.factorization q) ∈ fs := hfs.2.1 q hq hqt
  have hi_le : i ≤ t.factorization q := (hq.pow_dvd_iff_le_factorization ht0).mp hqi
  have hpos : 0 < p ^ 2 * q ^ i := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have hk_le : k ≤ t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) := by
    rw [Nat.le_div_iff_mul_le hpos]
    simpa [Nat.mul_assoc] using hineq
  have hinner_mono : ∀ p' acc (qe : ℕ × ℕ),
      acc ≤ (match Nat.beq p' qe.1 with | true => acc | false => maxArrowExpLoop t p' qe.1 qe.2 qe.1 acc) := by
    intro p' acc qe
    split
    · exact le_refl acc
    · exact maxArrowExpLoop_ge_best t p' qe.1 qe.2 qe.1 acc
  have houter_mono : ∀ acc (pe : ℕ × ℕ),
      acc ≤ fs.foldl (fun acc2 (q', eq') =>
        match Nat.beq pe.1 q' with | true => acc2 | false => maxArrowExpLoop t pe.1 q' eq' q' acc2) acc := by
    intro acc pe
    exact foldl_max_mono _ (hinner_mono pe.1) fs acc
  refine le_trans hk_le ?_
  unfold maxArrowBound
  refine foldl_ge_elem _ houter_mono fs 0 (p, t.factorization p) hmem_p _ ?_
  intro a
  refine foldl_ge_elem _ (hinner_mono p) fs a (q, t.factorization q) hmem_q _ ?_
  intro a2
  dsimp only
  have hneq : Nat.beq p q = false := by
    cases hb : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
  simp only [hneq]
  simpa using maxArrowExpLoop_spec t p q (t.factorization q) 1 a2 i hi (by omega) hdvd

/-! ## Section 5: Backward `inLiftBool` Checker and Soundness -/

def inLiftBool (vt : VTree) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, h, d, c, w =>
    match Nat.beq d 1 with
    | true => Nat.beq w c
    | false =>
      match vt.lookup h with
      | none => true
      | some sh =>
        match sh.mem w with
        | false => false
        | true =>
          listAll (fun (r, _) =>
            let t := Nat.div h r
            let d' := Nat.div d r
            let den := Nat.sub (Nat.mul r r) 1
            match Nat.beq d' 1 with
            | true =>
              let rw := Nat.mul r w
              match Nat.ble c rw with
              | false => false
              | true =>
                let num := Nat.sub rw c
                match Nat.beq (Nat.mod num den) 0 with
                | false => false
                | true =>
                  let f := Nat.div num den
                  if Nat.ble 1 f && Nat.ble f c && Nat.beq (Nat.mod f 2) 1 && Nat.beq (Nat.mod f r) (Nat.mod c r) then
                    match Nat.beq (Nat.mod t r) 0 with
                    | true => true
                    | false =>
                      listAny (fun u =>
                        match Nat.beq (Nat.mod u r) (Nat.mod t r) with
                        | false => false
                        | true =>
                          match vt.lookup u with
                          | none => true
                          | some su => su.mem f) (divisorsOdd t)
                  else false
            | false =>
              match vt.lookup t with
              | none => true
              | some st =>
                let uds := if Nat.beq (Nat.mod t r) 0 then [] else divisorsOdd t
                st.any fun b =>
                  let rw := Nat.mul r w
                  match Nat.ble b rw with
                  | false => false
                  | true =>
                    let num := Nat.sub rw b
                    match Nat.beq (Nat.mod num den) 0 with
                    | false => false
                    | true =>
                      let f := Nat.div num den
                      if Nat.ble 1 f && Nat.ble f b && Nat.beq (Nat.mod f 2) 1 && Nat.beq (Nat.mod f r) (Nat.mod b r) then
                        let fixedOk :=
                          match Nat.beq (Nat.mod t r) 0 with
                          | true => true
                          | false =>
                            listAny (fun u =>
                              match Nat.beq (Nat.mod u r) (Nat.mod t r) with
                              | false => false
                              | true =>
                                match vt.lookup u with
                                | none => true
                                | some su => su.mem f) uds
                        if fixedOk then inLiftBool vt fuel t d' c b else false
                      else false) (factorOdd d)

theorem inLiftBool_sound (M : SieveModel) (vt : VTree) :
    ∀ fuel {h d c w : ℕ}, Odd h → h ≤ 120408 → d ∣ h →
    (∀ t' ≤ h, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true) →
    M.ValidLift h d c w →
    inLiftBool vt fuel h d c w = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, h, d, c, w, hodd, hbound, hd, hv, hlift => by
    simp only [inLiftBool]
    by_cases hd1 : d = 1
    · subst hd1
      have hw : w = c := M.valid_lift_one h c w hlift
      simp [hw]
    · have hd1_f : Nat.beq d 1 = false := by
        cases hb : Nat.beq d 1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hd1
      simp only [hd1_f]
      cases hlu : vt.lookup h with
      | none => rfl
      | some sh =>
        have hwm : sh.mem w = true := hv h (le_refl h) sh hlu w (M.valid_lift_valid h d c w hodd hlift)
        simp only [hwm]
        rw [listAll_iff]
        intro ⟨r, er⟩ hmem
        have hd_odd : Odd d := odd_of_dvd hd hodd
        have hd_pos : 1 ≤ d := by
          rcases hd_odd with ⟨m, rfl⟩; omega
        have hd_le : d ≤ 120408 := le_trans (Nat.le_of_dvd (pos_of_odd hodd) hd) hbound
        have hfs_d := factorOdd_spec hd_odd hd_pos (Or.inl hd_le)
        have hr_info := hfs_d.1 (r, er) hmem
        dsimp only at hr_info
        have hr_prime : r.Prime := hr_info.1
        have hrd : r ∣ d := Nat.dvd_of_factorization_pos (by omega)
        have hr3 : 3 ≤ r := by
          have hro : Odd r := odd_of_dvd hrd hd_odd
          have := hr_prime.two_le
          rw [Nat.odd_iff] at hro; omega
        obtain ⟨b, f, hlift', heq, hf1, hfb, hfodd, hfr, hfixed⟩ :=
          M.valid_lift_step h d c w r hodd hr_prime hrd hd hlift
        have hr2 : r ^ 2 = r * r := by ring
        rw [hr2] at heq
        have hden_pos : 0 < r * r - 1 := by have := Nat.mul_le_mul hr3 hr3; omega
        have hbrw : b ≤ r * w := by omega
        have hnum_eq : r * w - b = (r * r - 1) * f := by omega
        have hmod0 : (r * w - b) % (r * r - 1) = 0 := by
          rw [hnum_eq, Nat.mul_mod_right]
        have hf_eq : (r * w - b) / (r * r - 1) = f := by
          rw [hnum_eq, Nat.mul_div_cancel_left f hden_pos]
        have hhr_dvd : h / r ∣ h := Nat.div_dvd_of_dvd (dvd_trans hrd hd)
        have ht_odd : Odd (h / r) := odd_of_dvd hhr_dvd hodd
        have ht_pos : 1 ≤ h / r := pos_of_odd ht_odd
        have ht_le_h : h / r ≤ h := Nat.div_le_self h r
        have ht_le : h / r ≤ 120408 := le_trans ht_le_h hbound
        have hfixed_bool : (match Nat.beq (Nat.mod (h / r) r) 0 with
            | true => true
            | false =>
              listAny (fun u =>
                match Nat.beq (Nat.mod u r) (Nat.mod (h / r) r) with
                | false => false
                | true =>
                  match vt.lookup u with
                  | none => true
                  | some su => su.mem f) (divisorsOdd (h / r))) = true := by
          cases htr : Nat.beq (Nat.mod (h / r) r) 0
          · have hnotdvd : ¬ r ∣ h / r := by
              intro hdiv
              have : Nat.beq (Nat.mod (h / r) r) 0 = true := by
                rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv
              rw [this] at htr; contradiction
            obtain ⟨u, huh, hur, huv⟩ := hfixed hnotdvd
            rw [listAny_iff]
            refine ⟨u, mem_divisorsOdd ht_odd ht_pos ht_le huh, ?_⟩
            have hbeq : Nat.beq (Nat.mod u r) (Nat.mod (h / r) r) = true := by
              rw [Nat.beq_eq]; exact hur
            rw [hbeq]
            cases hlu_u : vt.lookup u with
            | none => rfl
            | some su =>
              have hu_le : u ≤ h := le_trans (Nat.le_of_dvd (by omega) huh) ht_le_h
              exact hv u hu_le su hlu_u f huv
          · rfl
        have hconds : (Nat.ble 1 f && Nat.ble f b && Nat.beq (Nat.mod f 2) 1 &&
            Nat.beq (Nat.mod f r) (Nat.mod b r)) = true := by
          rw [Nat.odd_iff] at hfodd
          simp [Nat.ble_eq, nat_mod_eq, hf1, hfb, hfodd, hfr]
        dsimp only
        cases hd'1 : Nat.beq (Nat.div d r) 1
        · -- d / r ≠ 1
          simp only [nat_div_eq]
          cases hlu_t : vt.lookup (h / r) with
          | none => rfl
          | some st =>
            have hbm : st.mem b = true :=
              hv (h / r) ht_le_h st hlu_t b (M.valid_lift_valid (h / r) (d / r) c b ht_odd hlift')
            by_contra hfalse
            have hfalse' := Bool.eq_false_iff.mpr hfalse
            have hstep_b := NSet.any_false_of_mem hfalse' hbm
            have hble_b : Nat.ble b (r * w) = true := Nat.ble_eq.mpr hbrw
            have hmod_b : Nat.beq ((r * w - b) % (r * r - 1)) 0 = true := by
              rw [Nat.beq_eq]; exact hmod0
            simp only [nat_mul_eq, nat_sub_eq, nat_mod_eq, hble_b, hmod_b, hf_eq] at hstep_b
            have hconds' : (Nat.ble 1 f && Nat.ble f b && Nat.beq (f % 2) 1 &&
                Nat.beq (f % r) (b % r)) = true := by
              simpa [nat_mod_eq] using hconds
            simp only [hconds', ↓reduceIte] at hstep_b
            have huds_fixed : (match Nat.beq ((h / r) % r) 0 with
                | true => true
                | false =>
                  listAny (fun u =>
                    match Nat.beq (u % r) ((h / r) % r) with
                    | false => false
                    | true =>
                      match vt.lookup u with
                      | none => true
                      | some su => su.mem f)
                    (if Nat.beq ((h / r) % r) 0 then [] else divisorsOdd (h / r))) = true := by
              cases htr : Nat.beq ((h / r) % r) 0
              · simp only [Bool.false_eq_true, ↓reduceIte]
                simpa [nat_mod_eq, htr] using hfixed_bool
              · rfl
            simp only [huds_fixed, ↓reduceIte] at hstep_b
            have hd'_dvd : d / r ∣ h / r := Nat.div_dvd_div hrd hd
            have hrec := inLiftBool_sound M vt fuel ht_odd ht_le hd'_dvd
              (fun t' ht' => hv t' (le_trans ht' ht_le_h)) hlift'
            rw [hrec] at hstep_b; contradiction
        · -- d / r = 1, so b = c!
          have hd'_eq : d / r = 1 := Nat.eq_of_beq_eq_true hd'1
          rw [hd'_eq] at hlift'
          have hbc : b = c := M.valid_lift_one (h / r) c b hlift'
          subst hbc
          have hble_b : Nat.ble b (r * w) = true := Nat.ble_eq.mpr hbrw
          have hmod_b : Nat.beq ((r * w - b) % (r * r - 1)) 0 = true := by
            rw [Nat.beq_eq]; exact hmod0
          have hconds' : (Nat.ble 1 f && Nat.ble f b && Nat.beq (f % 2) 1 &&
              Nat.beq (f % r) (b % r)) = true := by
            simpa [nat_mod_eq] using hconds
          simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_mod_eq, hble_b, hmod_b, hf_eq, hconds', ↓reduceIte]
          simpa [nat_mod_eq] using hfixed_bool

/-! ## Section 6: `V(t)` Verification (`checkVEntry`) and `vTable` -/

def checkAPGo (s : NSet) (step bound : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    match Nat.ble k bound with
    | false => true
    | true => match s.mem k with | true => checkAPGo s step bound fuel (Nat.add k step) | false => false

def checkAP (s : NSet) (rem step bound : Nat) : Bool :=
  checkAPGo s step bound (Nat.add (Nat.div bound step) 2) rem

theorem checkAPGo_sound (s : NSet) (step bound : ℕ) :
    ∀ fuel start j, checkAPGo s step bound fuel start = true →
    j < fuel → start + j * step ≤ bound → s.mem (start + j * step) = true
  | 0, _, _, _, hj, _ => by omega
  | fuel + 1, start, j, h, hj, hle => by
    simp only [checkAPGo, nat_add_eq] at h
    have hble : Nat.ble start bound = true := Nat.ble_eq.mpr (by omega)
    simp only [hble] at h
    cases hsm : s.mem start
    · simp only [hsm] at h; contradiction
    · simp only [hsm] at h
      cases j with
      | zero => simpa using hsm
      | succ j' =>
        have hshift : start + (j' + 1) * step = (start + step) + j' * step := by ring
        rw [hshift] at hle ⊢
        exact checkAPGo_sound s step bound fuel (start + step) j' h (by omega) hle

theorem checkAP_sound (s : NSet) (rem step bound : ℕ)
    (h : checkAP s rem step bound = true) {k : ℕ} (hk_le : k ≤ bound) (hk_mod : k % step = rem) :
    s.mem k = true := by
  have hk_eq : rem + (k / step) * step = k := by
    have := Nat.div_add_mod k step
    rw [hk_mod] at this; linarith
  have hj_lt : k / step < bound / step + 2 := by
    have := Nat.div_le_div_right hk_le (c := step); omega
  have hres := checkAPGo_sound s step bound (bound / step + 2) rem (k / step)
    (by simpa [checkAP, nat_add_eq, nat_div_eq] using h) hj_lt (by omega)
  rwa [hk_eq] at hres

def checkNilpotent (vt : VTree) (s : NSet) (t : Nat) : List (Nat × Nat) → Nat → Bool
  | [], acc => s.mem acc
  | (p, e) :: rest, acc =>
    let pe := Nat.pow p e
    match Nat.ble t pe with
    | true => false
    | false =>
      match vt.lookup pe with
      | none => false
      | some spe => spe.all fun kp => checkNilpotent vt s t rest (Nat.mul acc kp)

theorem checkNilpotent_sound (M : SieveModel) (vt : VTree) (s : NSet) (t : ℕ)
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true) :
    ∀ (fs : List (ℕ × ℕ)) (m acc k : ℕ),
      Odd m → IsFactorization m fs →
      M.Valid m k → (∀ p q, ¬ HasArrowArith m k p q) →
      checkNilpotent vt s t fs acc = true →
      s.mem (acc * k) = true
  | [], m, acc, k, _, hfs, hvk, _, hchk => by
    have hm : m = 1 := by simpa using hfs.2.2.2
    subst hm
    have hk : k = 1 := M.valid_one k hvk
    subst hk
    simpa [checkNilpotent] using hchk
  | (p, e) :: rest, m, acc, k, hodd, hfs, hvk, hnoarr, hchk => by
    simp only [checkNilpotent, nat_pow_eq] at hchk
    cases hle : Nat.ble t (p ^ e)
    · simp only [hle] at hchk
      have hpe_lt : p ^ e < t := by
        by_contra hge
        have : Nat.ble t (p ^ e) = true := Nat.ble_eq.mpr (by omega)
        rw [this] at hle; contradiction
      cases hlu : vt.lookup (p ^ e) with
      | none => rw [hlu] at hchk; contradiction
      | some spe =>
        rw [hlu] at hchk
        set m' := (rest.map (fun pe => pe.1 ^ pe.2)).prod
        have hm_eq : m = p ^ e * m' := by
          have := hfs.2.2.2
          simp only [List.map_cons, List.prod_cons] at this
          exact this
        have hp_info := hfs.1 (p, e) (by simp)
        have hp : p.Prime := hp_info.1
        have hcop : Nat.Coprime (p ^ e) m' := by
          apply Nat.Coprime.pow_left
          apply coprime_list_prod_right
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨q, eq⟩, hqmem, rfl⟩
          have hq : q.Prime := (hfs.1 (q, eq) (List.mem_cons_of_mem _ hqmem)).1
          have hlt : p < q := by
            have hpairs := hfs.2.2.1
            simp only [List.map_cons, List.pairwise_cons] at hpairs
            exact hpairs.1 q (List.mem_map.mpr ⟨(q, eq), hqmem, rfl⟩)
          apply Nat.Coprime.pow_right
          exact hp.coprime_iff_not_dvd.mpr fun h =>
            by have := (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one; omega
        rw [hm_eq] at hodd hvk hnoarr
        obtain ⟨kp, km, hv_p, hv_m', hk_eq⟩ :=
          M.valid_nilpotent_mul (p ^ e) m' k hodd hcop hvk hnoarr
        have hodd_p : Odd (p ^ e) := odd_of_dvd (dvd_mul_right _ _) hodd
        have hodd_m' : Odd m' := odd_of_dvd (dvd_mul_left _ _) hodd
        have hkp_le : kp ≤ p ^ e := (M.valid_pos_le (p ^ e) kp hodd_p hv_p).2.1
        have hkp_mem : spe.mem kp = true := hv (p ^ e) hpe_lt spe hlu kp hv_p
        have hchk_rest := NSet.all_true_of_mem hchk hkp_mem
        have hnoarr' : ∀ p' q', ¬ HasArrowArith m' km p' q' := by
          intro p' q' h
          rw [hk_eq] at hnoarr
          exact hnoarr p' q' (h.of_mul_right hkp_le)
        have hfs_m' : IsFactorization m' rest := by
          have hm'_pos : m' ≠ 0 := by rcases hodd_m' with ⟨u, hu⟩; omega
          have hfac_m : (p ^ e * m').factorization = (p ^ e).factorization + m'.factorization :=
            Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp.pos)) hm'_pos
          refine ⟨?_, ?_, (List.pairwise_cons.mp hfs.2.2.1).2, rfl⟩
          · intro pe hpe
            obtain ⟨hq, hqe, hqf⟩ := hfs.1 pe (List.mem_cons_of_mem _ hpe)
            have hlt : p < pe.1 := by
              have hpairs := hfs.2.2.1
              simp only [List.map_cons, List.pairwise_cons] at hpairs
              exact hpairs.1 pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
            rw [hm_eq, hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
              Finsupp.single_eq_of_ne (by omega : pe.1 ≠ p), zero_add] at hqf
            exact ⟨hq, hqe, hqf⟩
          · intro q hq hqm'
            have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqm' _
            have hmem := hfs.2.1 q hq hqm
            have hqp : q ≠ p := by
              intro h
              have hpm' : p ∣ m' := h ▸ hqm'
              have hd1 : p ∣ Nat.gcd (p ^ e) m' := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm'
              rw [hcop.gcd_eq_one] at hd1; exact hp.ne_one (Nat.dvd_one.mp hd1)
            have hfq : m.factorization q = m'.factorization q := by
              rw [hm_eq, hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
                Finsupp.single_eq_of_ne hqp, zero_add]
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · exact absurd (Prod.mk.inj heq).1 hqp
            · rwa [hfq] at hmem
        have ih := checkNilpotent_sound M vt s t hv rest m' (acc * kp) km hodd_m' hfs_m' hv_m' hnoarr' hchk_rest
        rw [hk_eq, ← Nat.mul_assoc]
        exact ih
    · rw [hle] at hchk; contradiction

def checkSylowContains (vt : VTree) (s : NSet) (t p e : Nat) : Bool :=
  let x := Nat.pow p e
  let h := Nat.div t x
  if Nat.ble t h then false
  else
    let singleOk :=
      listAll (fun d =>
        let hd := Nat.div h d
        if Nat.ble t hd then false
        else
          match vt.lookup hd with
          | none => false
          | some sc =>
            let step := Nat.div (Nat.sub x 1) d
            if Nat.beq d 1 then
              sc.all fun c => s.mem (Nat.add c (Nat.mul step c))
            else
              match vt.lookup h with
              | none => false
              | some sh =>
                sc.all fun c =>
                  sh.all fun w =>
                    if s.mem (Nat.add w (Nat.mul step c)) then true
                    else !(inLiftBool vt 10 h d c w)) (divisorsOdd (Nat.gcd h (Nat.sub x 1)))
    if !singleOk then false
    else if !(Nat.beq e 2) then true
    else
      let ds := divisorsOdd (Nat.gcd h (Nat.sub p 1))
      listAll (fun d =>
        listAll (fun e' =>
          if Nat.ble (Nat.add e' 1) d then true
          else
            listAll (fun z =>
              if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e') 0) then true
              else
                let hz := Nat.div h z
                let hd := Nat.div h d
                let he := Nat.div h e'
                if Nat.ble t hz || Nat.ble t hd || Nat.ble t he then false
                else
                  match vt.lookup hz, vt.lookup hd, vt.lookup he, vt.lookup h with
                  | some sc, some sa, some sb, some sh =>
                    let s1 := Nat.div (Nat.sub p 1) d
                    let s2 := Nat.div (Nat.sub p 1) e'
                    let s3 := Nat.div (Nat.mul (Nat.sub p 1) (Nat.sub p 1)) z
                    let zd := Nat.div z d
                    let ze := Nat.div z e'
                    let checkAB (c a b : Nat) : Bool :=
                      if Nat.beq d 1 then
                        let w := a
                        if s.mem (Nat.add (Nat.add (Nat.add w (Nat.mul s1 a)) (Nat.mul s2 b)) (Nat.mul s3 c)) then true
                        else !(inLiftBool vt 10 h e' b w)
                      else
                        sh.all fun w =>
                          if s.mem (Nat.add (Nat.add (Nat.add w (Nat.mul s1 a)) (Nat.mul s2 b)) (Nat.mul s3 c)) then true
                          else if !(inLiftBool vt 10 h d a w) then true
                          else !(inLiftBool vt 10 h e' b w)
                    let checkA (c a : Nat) : Bool :=
                      if Nat.beq ze 1 then checkAB c a c
                      else sb.all fun b =>
                        if !(inLiftBool vt 10 he ze c b) then true
                        else checkAB c a b
                    sc.all fun c =>
                      if Nat.beq zd 1 then checkA c c
                      else sa.all fun a =>
                        if !(inLiftBool vt 10 hd zd c a) then true
                        else checkA c a
                  | _, _, _, _ => false) (divisorsOdd (Nat.gcd h (Nat.mul d e')))) ds) ds

def findLargestForced (fs : List (Nat × Nat)) (t a : Nat) : Option (Nat × Nat) :=
  fs.foldl (fun acc (p, e) =>
    if Nat.ble e 2 then if hasOutArrow fs t a p then acc else some (p, e) else acc) none

theorem findLargestForced_sound : ∀ (fs l : List (ℕ × ℕ)) (t a : ℕ) (init : Option (ℕ × ℕ)) (p e : ℕ),
    (∀ p' e', init = some (p', e') → (p', e') ∈ fs ∧ e' ≤ 2 ∧ hasOutArrow fs t a p' = false) →
    (∀ x ∈ l, x ∈ fs) →
    l.foldl (fun acc (p, e) =>
      if Nat.ble e 2 then if hasOutArrow fs t a p then acc else some (p, e) else acc) init = some (p, e) →
    (p, e) ∈ fs ∧ e ≤ 2 ∧ hasOutArrow fs t a p = false
  | _, [], _, _, init, p, e, hinit, _, hres => hinit p e hres
  | fs, (p0, e0) :: rest, t, a, init, p, e, hinit, hsub, hres => by
    simp only [List.foldl_cons] at hres
    refine findLargestForced_sound fs rest t a _ p e ?_ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hres
    intro p' e' h'
    by_cases he0 : Nat.ble e0 2 = true
    · rw [he0] at h'; simp only [↓reduceIte] at h'
      by_cases hout : hasOutArrow fs t a p0 = true
      · rw [hout] at h'; simp only [↓reduceIte] at h'; exact hinit p' e' h'
      · have houtf : hasOutArrow fs t a p0 = false := by cases h : hasOutArrow fs t a p0 <;> simp_all
        rw [houtf] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'
        have heq := Option.some.inj h'
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hsub (p0, e0) (by simp), Nat.le_of_ble_eq_true he0, houtf⟩
    · have he0f : Nat.ble e0 2 = false := by cases h : Nat.ble e0 2 <;> simp_all
      rw [he0f] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'
      exact hinit p' e' h'

def checkVEntry (vt : VTree) (t : Nat) (s : NSet) : Bool :=
  if Nat.beq t 1 then s.mem 1
  else if Nat.beq (Nat.mod t 2) 0 || Nat.ble 100000 t then false
  else
    let fs := factorOdd t
    match findLargestForced fs t 0 with
    | some (p, e) => checkSylowContains vt s t p e
    | none =>
      match fs with
      | [] => false
      | [(p, _)] =>
        if s.mem t then checkAP s (Nat.mod t 16) 16 (nbBound t p) else false
      | (pmin, _) :: _ =>
        let b1 := nbBound t pmin
        let b2 := maxArrowBound fs t
        let b := if Nat.ble b1 b2 then b1 else b2
        if checkNilpotent vt s t fs 1 then checkAP s (Nat.mod t 16) 16 b else false

theorem checkSylowContains_sound (M : SieveModel) (vt : VTree) (s : NSet) {t p e k : ℕ}
    (hodd : Odd t) (hle : t ≤ 100000) (hp : p.Prime) (hpt : p ∣ t)
    (heq : t.factorization p = e) (he2 : e ≤ 2)
    (hno : ∀ q, ¬ HasArrowArith t 0 p q)
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true)
    (hvk : M.Valid t k)
    (hchk : checkSylowContains vt s t p e = true) :
    s.mem k = true := by
  have hsylow := M.valid_sylow_of_bound hodd hvk (Nat.zero_le k) hp hpt (by omega) hno
  rw [heq] at hsylow
  set x := p ^ e
  set h := t / x
  have hx_dvd : x ∣ t := by change p ^ e ∣ t; rw [← heq]; exact Nat.ordProj_dvd t p
  have hh_odd : Odd h := odd_div_of_dvd hx_dvd hodd
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hh_le : h ≤ 120408 := le_trans (Nat.div_le_self t x) (by omega)
  simp only [checkSylowContains, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, nat_pow_eq] at hchk
  have hth_f : Nat.ble t h = false := by
    cases hb : Nat.ble t h
    · rfl
    · rw [hb] at hchk; simp at hchk
  have hh_lt_t : h < t := by
    by_contra hge
    have : Nat.ble t h = true := Nat.ble_eq.mpr (by omega)
    rw [this] at hth_f; contradiction
  rw [hth_f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hsingle_ok : listAll (fun d =>
      let hd := h / d
      if Nat.ble t hd then false
      else
        match vt.lookup hd with
        | none => false
        | some sc =>
          let step := (x - 1) / d
          if Nat.beq d 1 then
            sc.all fun c => s.mem (c + step * c)
          else
            match vt.lookup h with
            | none => false
            | some sh =>
              sc.all fun c =>
                sh.all fun w =>
                  if s.mem (w + step * c) then true
                  else !(inLiftBool vt 10 h d c w)) (divisorsOdd (Nat.gcd h (x - 1))) = true := by
    cases hs : listAll _ (divisorsOdd (Nat.gcd h (x - 1)))
    · rw [hs] at hchk; simp at hchk
    · rfl
  rcases hsylow with ⟨d, w, c, hd_gcd, hvc, hlift, hk_eq⟩ | ⟨he2_eq, d, e', z, w, a, b, c, hde, hd_gcd, he_gcd, hdz, hez, hz_gcd, hvc, ha, hb, hwa, hwb, hk_eq⟩
  · have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h (x - 1)) hh_odd
    have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
    have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h (x - 1))) hh_le
    have hd_mem := mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd
    have hd_step := listAll_iff.mp hsingle_ok d hd_mem
    dsimp only at hd_step
    have hhd_f : Nat.ble t (h / d) = false := by
      cases hb : Nat.ble t (h / d)
      · rfl
      · rw [hb] at hd_step; simp at hd_step
    have hhd_lt : h / d < t := by
      by_contra hge
      have : Nat.ble t (h / d) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hhd_f; contradiction
    rw [hhd_f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
    cases hlu_c : vt.lookup (h / d) with
    | none => rw [hlu_c] at hd_step; contradiction
    | some sc =>
      rw [hlu_c] at hd_step
      have hcm : sc.mem c = true := hv (h / d) hhd_lt sc hlu_c c hvc
      by_cases hd1 : d = 1
      · subst hd1
        simp only [nat_beq_self, ↓reduceIte] at hd_step
        have hw_eq : w = c := M.valid_lift_one h c w hlift
        have hres := NSet.all_true_of_mem hd_step hcm
        rw [hk_eq, hw_eq]; exact hres
      · have hd1f : Nat.beq d 1 = false := by
          cases hb : Nat.beq d 1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hd1
        rw [hd1f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
        cases hlu_h : vt.lookup h with
        | none => rw [hlu_h] at hd_step; contradiction
        | some sh =>
          rw [hlu_h] at hd_step
          have hwm : sh.mem w = true := hv h hh_lt_t sh hlu_h w (M.valid_lift_valid h d c w hh_odd hlift)
          have hres := NSet.all_true_of_mem (NSet.all_true_of_mem hd_step hcm) hwm
          have hinl : inLiftBool vt 10 h d c w = true :=
            inLiftBool_sound M vt 10 hh_odd hh_le (dvd_trans hd_gcd (Nat.gcd_dvd_left h _))
              (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hlift
          rw [hinl] at hres
          rw [hk_eq]
          cases hsm : s.mem (w + (x - 1) / d * c)
          · change (if s.mem (w + (x - 1) / d * c) then true else !true) = true at hres
            rw [hsm] at hres; simp at hres
          · rfl
  · rw [hsingle_ok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have he2b : Nat.beq e 2 = true := by rw [Nat.beq_eq]; exact he2_eq
    rw [he2b] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hg1_odd : Odd (Nat.gcd h (p - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
    have hg1_pos : 1 ≤ Nat.gcd h (p - 1) := pos_of_odd hg1_odd
    have hg1_le : Nat.gcd h (p - 1) ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
    have hd_mem := mem_divisorsOdd hg1_odd hg1_pos hg1_le hd_gcd
    have he_mem := mem_divisorsOdd hg1_odd hg1_pos hg1_le he_gcd
    have hstep1 := listAll_iff.mp (listAll_iff.mp hchk d hd_mem) e' he_mem
    have hde_f : Nat.ble (e' + 1) d = false := by
      cases hb : Nat.ble (e' + 1) d
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    rw [hde_f] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
    have hgz_odd : Odd (Nat.gcd h (d * e')) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
    have hgz_pos : 1 ≤ Nat.gcd h (d * e') := pos_of_odd hgz_odd
    have hgz_le : Nat.gcd h (d * e') ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
    have hz_mem := mem_divisorsOdd hgz_odd hgz_pos hgz_le hz_gcd
    have hstep2 := listAll_iff.mp hstep1 z hz_mem
    have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
    have hze0 : Nat.beq (z % e') 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
    rw [hzd0, hze0] at hstep2
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
    have hlt_all : Nat.ble t (h / z) = false ∧ Nat.ble t (h / d) = false ∧ Nat.ble t (h / e') = false := by
      cases h1 : Nat.ble t (h / z) <;> cases h2 : Nat.ble t (h / d) <;> cases h3 : Nat.ble t (h / e')
      · exact ⟨rfl, rfl, rfl⟩
      all_goals (rw [h1, h2, h3] at hstep2; simp at hstep2)
    rw [hlt_all.1, hlt_all.2.1, hlt_all.2.2] at hstep2
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
    have hhz_lt : h / z < t := by
      by_contra hge; have : Nat.ble t (h / z) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.1
    have hhd_lt : h / d < t := by
      by_contra hge; have : Nat.ble t (h / d) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.2.1
    have hhe_lt : h / e' < t := by
      by_contra hge; have : Nat.ble t (h / e') = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.2.2
    cases hlu_z : vt.lookup (h / z) with
    | none => rw [hlu_z] at hstep2; contradiction
    | some sc =>
      cases hlu_d : vt.lookup (h / d) with
      | none => rw [hlu_z, hlu_d] at hstep2; contradiction
      | some sa =>
        cases hlu_e : vt.lookup (h / e') with
        | none => rw [hlu_z, hlu_d, hlu_e] at hstep2; contradiction
        | some sb =>
          cases hlu_h : vt.lookup h with
          | none => rw [hlu_z, hlu_d, hlu_e, hlu_h] at hstep2; contradiction
          | some sh =>
            rw [hlu_z, hlu_d, hlu_e, hlu_h] at hstep2
            have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
            have he_h : e' ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
            have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
            have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
            have hhe_odd : Odd (h / e') := odd_div_of_dvd he_h hh_odd
            have hcm : sc.mem c = true := hv (h / z) hhz_lt sc hlu_z c hvc
            have ham : sa.mem a = true := hv (h / d) hhd_lt sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha)
            have hbm : sb.mem b = true := hv (h / e') hhe_lt sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb)
            have hwm : sh.mem w = true := hv h hh_lt_t sh hlu_h w (M.valid_lift_valid _ _ _ _ hh_odd hwa)
            have hin_a : inLiftBool vt 10 (h / d) (z / d) c a = true :=
              inLiftBool_sound M vt 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
                (Nat.div_dvd_div hdz hz_h)
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hhd_lt)) ha
            have hin_b : inLiftBool vt 10 (h / e') (z / e') c b = true :=
              inLiftBool_sound M vt 10 hhe_odd (le_trans (Nat.div_le_self h e') hh_le)
                (Nat.div_dvd_div hez hz_h)
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hhe_lt)) hb
            have hin_wa : inLiftBool vt 10 h d a w = true :=
              inLiftBool_sound M vt 10 hh_odd hh_le hd_h
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hwa
            have hin_wb : inLiftBool vt 10 h e' b w = true :=
              inLiftBool_sound M vt 10 hh_odd hh_le he_h
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hwb
            have hstep_c := NSet.all_true_of_mem hstep2 hcm
            have hstep_a : (if Nat.beq (z / e') 1 then
                (if Nat.beq d 1 then
                  if s.mem (a + (p - 1) / d * a + (p - 1) / e' * c + (p - 1) * (p - 1) / z * c) then true
                  else !(inLiftBool vt 10 h e' c a)
                else sh.all fun w' =>
                  if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * c + (p - 1) * (p - 1) / z * c) then true
                  else if !(inLiftBool vt 10 h d a w') then true
                  else !(inLiftBool vt 10 h e' c w'))
              else sb.all fun b' =>
                if !(inLiftBool vt 10 (h / e') (z / e') c b') then true
                else if Nat.beq d 1 then
                  if s.mem (a + (p - 1) / d * a + (p - 1) / e' * b' + (p - 1) * (p - 1) / z * c) then true
                  else !(inLiftBool vt 10 h e' b' a)
                else sh.all fun w' =>
                  if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * b' + (p - 1) * (p - 1) / z * c) then true
                  else if !(inLiftBool vt 10 h d a w') then true
                  else !(inLiftBool vt 10 h e' b' w')) = true := by
              by_cases hzd1 : z / d = 1
              · have hzd1b : Nat.beq (z / d) 1 = true := by rw [Nat.beq_eq]; exact hzd1
                rw [hzd1b] at hstep_c; simp only [↓reduceIte] at hstep_c
                rw [hzd1] at ha
                have hac : a = c := M.valid_lift_one (h / d) c a ha
                subst hac; exact hstep_c
              · have hzd1f : Nat.beq (z / d) 1 = false := by
                  cases hb' : Nat.beq (z / d) 1
                  · rfl
                  · exact absurd (Nat.eq_of_beq_eq_true hb') hzd1
                rw [hzd1f] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
                have hres := NSet.all_true_of_mem hstep_c ham
                rw [hin_a] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                exact hres
            have hstep_ab : (if Nat.beq d 1 then
                if s.mem (a + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c) then true
                else !(inLiftBool vt 10 h e' b a)
              else sh.all fun w' =>
                if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c) then true
                else if !(inLiftBool vt 10 h d a w') then true
                else !(inLiftBool vt 10 h e' b w')) = true := by
              by_cases hze1 : z / e' = 1
              · have hze1b : Nat.beq (z / e') 1 = true := by rw [Nat.beq_eq]; exact hze1
                rw [hze1b] at hstep_a; simp only [↓reduceIte] at hstep_a
                rw [hze1] at hb
                have hbc : b = c := M.valid_lift_one (h / e') c b hb
                subst hbc; exact hstep_a
              · have hze1f : Nat.beq (z / e') 1 = false := by
                  cases hb' : Nat.beq (z / e') 1
                  · rfl
                  · exact absurd (Nat.eq_of_beq_eq_true hb') hze1
                rw [hze1f] at hstep_a; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_a
                have hres := NSet.all_true_of_mem hstep_a hbm
                rw [hin_b] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                exact hres
            by_cases hd1 : d = 1
            · subst hd1
              simp only [nat_beq_self, ↓reduceIte] at hstep_ab
              have hwa_eq : w = a := M.valid_lift_one h a w hwa
              subst hwa_eq
              rw [hin_wb] at hstep_ab
              rw [hk_eq]
              cases hsm : s.mem (w + (p - 1) / 1 * w + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c)
              · rw [hsm] at hstep_ab; simp at hstep_ab
              · rfl
            · have hd1f : Nat.beq d 1 = false := by
                cases hb' : Nat.beq d 1
                · rfl
                · exact absurd (Nat.eq_of_beq_eq_true hb') hd1
              rw [hd1f] at hstep_ab; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_ab
              have hres := NSet.all_true_of_mem hstep_ab hwm
              rw [hin_wa, hin_wb] at hres
              rw [hk_eq]
              cases hsm : s.mem (w + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c)
              · rw [hsm] at hres; simp at hres
              · rfl

theorem checkVEntry_sound (M : SieveModel) (vt : VTree) {t : ℕ} {s : NSet}
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true)
    (hchk : checkVEntry vt t s = true) {k : ℕ} (hvk : M.Valid t k) :
    s.mem k = true := by
  simp only [checkVEntry, nat_mod_eq] at hchk
  by_cases ht1 : t = 1
  · subst ht1
    simp only [nat_beq_self, ↓reduceIte] at hchk
    rw [M.valid_one k hvk]; exact hchk
  · have ht1f : Nat.beq t 1 = false := by
      cases hb : Nat.beq t 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) ht1
    rw [ht1f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd_le : Nat.beq (t % 2) 0 = false ∧ Nat.ble 100000 t = false := by
      cases h1 : Nat.beq (t % 2) 0 <;> cases h2 : Nat.ble 100000 t
      · exact ⟨rfl, rfl⟩
      all_goals (rw [h1, h2] at hchk; simp at hchk)
    rw [hodd_le.1, hodd_le.2] at hchk; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd : Odd t := by
      rw [Nat.odd_iff]
      by_contra hne
      have : t % 2 = 0 := by omega
      have : Nat.beq (t % 2) 0 = true := by rw [Nat.beq_eq]; exact this
      rw [this] at hodd_le; exact Bool.noConfusion hodd_le.1
    have hle : t ≤ 100000 := by
      by_contra hgt
      have : Nat.ble 100000 t = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hodd_le; exact Bool.noConfusion hodd_le.2
    have ht_pos : 1 ≤ t := pos_of_odd hodd
    have ht0 : t ≠ 0 := by omega
    have hfs := factorOdd_spec hodd ht_pos (Or.inl (by omega))
    cases hfl : findLargestForced (factorOdd t) t 0 with
    | some pe =>
      rw [hfl] at hchk
      rcases pe with ⟨p, e⟩
      obtain ⟨hmem, he2, hout⟩ := findLargestForced_sound (factorOdd t) (factorOdd t) t 0 none p e
        (fun _ _ h => by simp at h) (fun _ h => h) hfl
      obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
      dsimp only at he1 hfac
      have hpt : p ∣ t := Nat.dvd_of_factorization_pos (by omega)
      have hno := hasOutArrow_false_spec ht0 hfs hout
      exact checkSylowContains_sound M vt s hodd hle hp hpt hfac he2 hno hv hvk hchk
    | none =>
      rw [hfl] at hchk
      have hpos_le := M.valid_pos_le t k hodd hvk
      cases hfs_eq : factorOdd t with
      | nil => rw [hfs_eq] at hchk; contradiction
      | cons pe1 rest =>
        rw [hfs_eq] at hchk hfs
        cases rest with
        | nil =>
          rcases pe1 with ⟨p, e⟩
          have hp_info := hfs.1 (p, e) (by simp)
          have ht_eq : t = p ^ e := by simpa using hfs.2.2.2
          have hmem_t : s.mem t = true := by
            cases hm : s.mem t
            · rw [hm] at hchk; simp at hchk
            · rfl
          rw [hmem_t] at hchk; simp only [↓reduceIte] at hchk
          have hpp := M.valid_prime_pow hp_info.1
            (odd_of_dvd (Nat.dvd_of_factorization_pos (by omega)) hodd) (ht_eq ▸ hvk)
          rw [← ht_eq] at hpp
          rcases hpp with rfl | hkle
          · exact hmem_t
          · rw [← nbBound_eq] at hkle
            exact checkAP_sound s (t % 16) 16 (nbBound t p)
              hchk hkle hpos_le.2.2.2
        | cons pe2 rest' =>
          rcases pe1 with ⟨pmin, emin⟩
          have hnil : checkNilpotent vt s t ((pmin, emin) :: pe2 :: rest') 1 = true := by
            cases hn : checkNilpotent vt s t ((pmin, emin) :: pe2 :: rest') 1
            · rw [hn] at hchk; simp at hchk
            · rfl
          rw [hnil] at hchk; simp only [↓reduceIte] at hchk
          by_cases harr : ∃ p q, HasArrowArith t k p q
          · rcases harr with ⟨p, q, hpq⟩
            have hne_t : k ≠ t := by
              intro hkt; subst hkt
              rcases hpq with ⟨hp, hq, _, _, hneq, i, hi, _, hdvd, hineq⟩
              have hp2 : 2 ≤ p := hp.two_le
              have hqi2 : 2 ≤ q ^ i := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
              have hk1 : 1 ≤ k := ht_pos
              have hineq' : k * p ^ 2 * q ^ i ≤ k * (q ^ i + p ^ 2) :=
                le_trans hineq (Nat.mul_le_mul_left k (Nat.sub_le _ _))
              have hp2sq : 4 ≤ p ^ 2 := by nlinarith only [hp2]
              have hmul_lt : q ^ i + p ^ 2 < p ^ 2 * q ^ i := by nlinarith only [hp2sq, hqi2]
              nlinarith only [hineq', hk1, hmul_lt]
            have hle1 : k ≤ nbBound t pmin := by
              rw [nbBound_eq, ← hfs.minFac_eq]
              exact M.valid_nonabelian t k hodd hvk hne_t
            have hle2 : k ≤ maxArrowBound ((pmin, emin) :: pe2 :: rest') t :=
              maxArrowBound_spec ht0 hfs hpq
            have hle_b : k ≤ (if Nat.ble (nbBound t pmin) (maxArrowBound ((pmin, emin) :: pe2 :: rest') t)
                then nbBound t pmin else maxArrowBound ((pmin, emin) :: pe2 :: rest') t) := by
              split <;> assumption
            exact checkAP_sound s (t % 16) 16 _
              hchk hle_b hpos_le.2.2.2
          · push Not at harr
            have hres := checkNilpotent_sound M vt s t hv ((pmin, emin) :: pe2 :: rest') t 1 k
              hodd hfs hvk harr hnil
            simpa using hres

/-! ### The 426-Entry `vTable` (Split into 16 Balanced Subtrees) -/

def vtLLLL : VTree := (.node 29 (.node 29 .leaf .leaf) (.node 13 (.node 13 .leaf .leaf) (.node 7 (.node 7 .leaf .leaf) (.node 3 (.node 3 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf .leaf) (.node 5 (.node 5 .leaf .leaf) .leaf .leaf)) (.node 11 (.node 11 .leaf .leaf) (.node 9 (.node 9 .leaf .leaf) .leaf .leaf) .leaf)) (.node 21 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 17 (.node 17 .leaf .leaf) (.node 15 (.node 15 .leaf .leaf) .leaf .leaf) (.node 19 (.node 19 .leaf .leaf) .leaf .leaf)) (.node 27 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 25 (.node 25 .leaf .leaf) .leaf .leaf) .leaf))) (.node 43 (.node 43 .leaf .leaf) (.node 37 (.node 37 .leaf .leaf) (.node 33 (.node 33 .leaf .leaf) (.node 31 (.node 31 .leaf .leaf) .leaf .leaf) (.node 35 (.node 35 .leaf .leaf) .leaf .leaf)) (.node 41 (.node 41 .leaf .leaf) (.node 39 (.node 39 (.node 7 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 51 (.node 51 .leaf .leaf) (.node 49 (.node 49 .leaf .leaf) (.node 45 (.node 45 .leaf .leaf) .leaf .leaf) .leaf) (.node 55 (.node 55 (.node 7 .leaf .leaf) .leaf) (.node 53 (.node 53 .leaf .leaf) .leaf .leaf) .leaf))))
def vtLLLR : VTree := (.node 97 (.node 97 .leaf .leaf) (.node 75 (.node 75 (.node 11 .leaf .leaf) .leaf) (.node 67 (.node 67 .leaf .leaf) (.node 63 (.node 63 (.node 15 .leaf .leaf) .leaf) (.node 61 (.node 61 .leaf .leaf) .leaf .leaf) (.node 65 (.node 65 .leaf .leaf) .leaf .leaf)) (.node 73 (.node 73 .leaf .leaf) (.node 71 (.node 71 .leaf .leaf) .leaf .leaf) .leaf)) (.node 91 (.node 91 .leaf .leaf) (.node 79 (.node 79 .leaf .leaf) (.node 77 (.node 77 .leaf .leaf) .leaf .leaf) (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 81 .leaf .leaf)) .leaf .leaf)) (.node 95 (.node 95 .leaf .leaf) (.node 93 (.node 93 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 117 (.node 117 (.node 21 .leaf .leaf) .leaf) (.node 105 (.node 105 (.node 25 .leaf .leaf) .leaf) (.node 101 (.node 101 .leaf .leaf) (.node 99 (.node 99 .leaf .leaf) .leaf .leaf) (.node 103 (.node 103 .leaf .leaf) .leaf .leaf)) (.node 111 (.node 111 (.node 15 .leaf .leaf) .leaf) (.node 109 (.node 109 .leaf .leaf) .leaf .leaf) .leaf)) (.node 125 (.node 29 (.node 13 .leaf .leaf) (.node 125 .leaf .leaf)) (.node 123 (.node 123 .leaf .leaf) (.node 121 (.node 121 .leaf .leaf) .leaf .leaf) .leaf) (.node 129 (.node 129 (.node 17 .leaf .leaf) .leaf) (.node 127 (.node 127 .leaf .leaf) .leaf .leaf) .leaf))))
def vtLLRL : VTree := (.node 183 (.node 183 (.node 23 .leaf .leaf) .leaf) (.node 157 (.node 157 .leaf .leaf) (.node 151 (.node 151 .leaf .leaf) (.node 139 (.node 139 .leaf .leaf) (.node 135 (.node 135 (.node 55 .leaf .leaf) .leaf) .leaf .leaf) (.node 147 (.node 35 (.node 19 .leaf .leaf) (.node 147 .leaf .leaf)) .leaf .leaf)) (.node 155 (.node 155 (.node 11 .leaf .leaf) .leaf) (.node 153 (.node 153 .leaf .leaf) .leaf .leaf) .leaf)) (.node 171 (.node 27 (.node 11 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 165 (.node 165 (.node 21 .leaf .leaf) .leaf) (.node 163 (.node 163 .leaf .leaf) .leaf .leaf) (.node 169 (.node 169 .leaf .leaf) .leaf .leaf)) (.node 181 (.node 181 .leaf .leaf) (.node 175 (.node 175 .leaf .leaf) .leaf .leaf) .leaf))) (.node 205 (.node 205 (.node 13 .leaf .leaf) .leaf) (.node 199 (.node 199 .leaf .leaf) (.node 193 (.node 193 .leaf .leaf) (.node 189 (.node 77 (.node 45 (.node 29 .leaf .leaf) .leaf) (.node 189 .leaf .leaf)) .leaf .leaf) (.node 195 (.node 195 (.node 35 .leaf .leaf) .leaf) .leaf .leaf)) (.node 203 (.node 203 (.node 11 .leaf .leaf) .leaf) (.node 201 (.node 201 (.node 25 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 217 (.node 217 .leaf .leaf) (.node 215 (.node 215 .leaf .leaf) (.node 211 (.node 211 .leaf .leaf) .leaf .leaf) .leaf) (.node 223 (.node 223 .leaf .leaf) (.node 219 (.node 219 (.node 27 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
def vtLLRR : VTree := (.node 277 (.node 277 .leaf .leaf) (.node 247 (.node 247 .leaf .leaf) (.node 241 (.node 241 .leaf .leaf) (.node 231 (.node 231 (.node 55 .leaf .leaf) .leaf) (.node 229 (.node 229 .leaf .leaf) .leaf .leaf) (.node 237 (.node 237 (.node 29 .leaf .leaf) .leaf) .leaf .leaf)) (.node 245 (.node 245 .leaf .leaf) (.node 243 (.node 67 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 51 .leaf .leaf)) (.node 99 (.node 83 .leaf .leaf) (.node 243 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 271 (.node 271 .leaf .leaf) (.node 259 (.node 259 .leaf .leaf) (.node 253 (.node 253 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 275 (.node 275 (.node 35 .leaf .leaf) .leaf) (.node 273 (.node 65 (.node 49 (.node 33 .leaf .leaf) .leaf) (.node 273 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 297 (.node 297 (.node 121 .leaf .leaf) .leaf) (.node 287 (.node 287 .leaf .leaf) (.node 283 (.node 283 .leaf .leaf) (.node 279 (.node 279 (.node 39 .leaf .leaf) .leaf) .leaf .leaf) (.node 285 (.node 285 (.node 45 .leaf .leaf) .leaf) .leaf .leaf)) (.node 291 (.node 291 (.node 35 .leaf .leaf) .leaf) (.node 289 (.node 289 .leaf .leaf) .leaf .leaf) .leaf)) (.node 307 (.node 307 .leaf .leaf) (.node 303 (.node 303 .leaf .leaf) (.node 301 (.node 301 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 315 (.node 315 (.node 75 .leaf .leaf) .leaf) (.node 309 (.node 309 (.node 37 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
def vtLRLL : VTree := (.node 399 (.node 95 (.node 63 (.node 47 .leaf .leaf) .leaf) (.node 399 .leaf .leaf)) (.node 363 (.node 363 (.node 43 .leaf .leaf) .leaf) (.node 343 (.node 39 (.node 23 (.node 7 .leaf .leaf) .leaf) (.node 343 (.node 55 .leaf .leaf) .leaf)) (.node 333 (.node 45 (.node 13 .leaf .leaf) (.node 333 .leaf .leaf)) (.node 327 (.node 327 (.node 39 .leaf .leaf) .leaf) .leaf .leaf) (.node 335 (.node 335 .leaf .leaf) .leaf .leaf)) (.node 361 (.node 361 .leaf .leaf) (.node 351 (.node 63 (.node 31 (.node 15 .leaf .leaf) (.node 47 .leaf .leaf)) (.node 351 (.node 143 .leaf .leaf) .leaf)) .leaf .leaf) .leaf)) (.node 381 (.node 381 (.node 45 .leaf .leaf) .leaf) (.node 369 (.node 369 .leaf .leaf) (.node 365 (.node 365 .leaf .leaf) .leaf .leaf) (.node 375 (.node 55 (.node 23 (.node 7 .leaf .leaf) (.node 39 .leaf .leaf)) (.node 375 (.node 87 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 387 (.node 387 (.node 51 .leaf .leaf) .leaf) (.node 385 (.node 385 (.node 49 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 453 (.node 453 (.node 53 .leaf .leaf) .leaf) (.node 427 (.node 427 .leaf .leaf) (.node 405 (.node 85 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 405 (.node 165 .leaf .leaf) .leaf)) (.node 403 (.node 403 .leaf .leaf) .leaf .leaf) (.node 417 (.node 417 (.node 49 .leaf .leaf) .leaf) .leaf .leaf)) (.node 441 (.node 105 (.node 57 (.node 25 .leaf .leaf) .leaf) (.node 441 .leaf .leaf)) (.node 429 (.node 429 (.node 77 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 471 (.node 471 (.node 55 .leaf .leaf) .leaf) (.node 469 (.node 469 .leaf .leaf) (.node 465 (.node 65 (.node 33 (.node 17 .leaf .leaf) .leaf) (.node 465 .leaf .leaf)) .leaf .leaf) .leaf) (.node 481 (.node 481 .leaf .leaf) (.node 475 (.node 475 .leaf .leaf) .leaf .leaf) .leaf))))
def vtLRLR : VTree := (.node 559 (.node 559 .leaf .leaf) (.node 513 (.node 81 (.node 33 (.node 17 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 513 (.node 209 .leaf .leaf) .leaf)) (.node 505 (.node 505 (.node 25 .leaf .leaf) .leaf) (.node 495 (.node 495 (.node 63 .leaf .leaf) .leaf) (.node 489 (.node 489 (.node 57 .leaf .leaf) .leaf) .leaf .leaf) (.node 497 (.node 497 (.node 17 .leaf .leaf) .leaf) .leaf .leaf)) (.node 511 (.node 511 .leaf .leaf) (.node 507 (.node 91 (.node 59 .leaf .leaf) (.node 507 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 549 (.node 549 (.node 69 .leaf .leaf) .leaf) (.node 529 (.node 529 .leaf .leaf) (.node 525 (.node 125 (.node 77 (.node 61 .leaf .leaf) .leaf) (.node 525 .leaf .leaf)) .leaf .leaf) (.node 543 (.node 543 (.node 63 .leaf .leaf) .leaf) .leaf .leaf)) (.node 555 (.node 555 (.node 75 .leaf .leaf) .leaf) (.node 553 (.node 553 .leaf .leaf) .leaf .leaf) .leaf))) (.node 605 (.node 77 (.node 29 .leaf .leaf) (.node 605 .leaf .leaf)) (.node 589 (.node 589 .leaf .leaf) (.node 579 (.node 579 (.node 67 .leaf .leaf) .leaf) (.node 567 (.node 87 (.node 55 (.node 39 (.node 7 .leaf .leaf) .leaf) (.node 71 .leaf .leaf)) (.node 231 (.node 135 (.node 119 .leaf .leaf) .leaf) (.node 567 .leaf .leaf))) .leaf .leaf) (.node 585 (.node 585 (.node 105 .leaf .leaf) .leaf) .leaf .leaf)) (.node 603 (.node 603 (.node 75 .leaf .leaf) .leaf) (.node 597 (.node 597 (.node 69 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 625 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 625 (.node 145 .leaf .leaf) .leaf))) (.node 615 (.node 615 (.node 39 .leaf .leaf) .leaf) (.node 609 (.node 145 (.node 33 .leaf .leaf) (.node 609 .leaf .leaf)) .leaf .leaf) .leaf) (.node 633 (.node 633 (.node 73 .leaf .leaf) .leaf) (.node 627 (.node 627 (.node 99 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
def vtLRRL : VTree := (.node 723 (.node 723 (.node 83 .leaf .leaf) .leaf) (.node 679 (.node 679 .leaf .leaf) (.node 657 (.node 81 (.node 17 .leaf .leaf) (.node 657 .leaf .leaf)) (.node 651 (.node 155 (.node 91 (.node 75 .leaf .leaf) .leaf) (.node 651 .leaf .leaf)) (.node 645 (.node 645 (.node 85 .leaf .leaf) .leaf) .leaf .leaf) (.node 655 (.node 655 (.node 31 .leaf .leaf) .leaf) .leaf .leaf)) (.node 675 (.node 275 (.node 99 (.node 83 .leaf .leaf) .leaf) (.node 675 .leaf .leaf)) (.node 669 (.node 669 (.node 77 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 711 (.node 711 (.node 87 .leaf .leaf) .leaf) (.node 689 (.node 689 (.node 17 .leaf .leaf) .leaf) (.node 687 (.node 687 (.node 79 .leaf .leaf) .leaf) .leaf .leaf) (.node 703 (.node 703 .leaf .leaf) .leaf .leaf)) (.node 721 (.node 721 .leaf .leaf) (.node 715 (.node 715 (.node 91 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 777 (.node 185 (.node 105 (.node 89 .leaf .leaf) .leaf) (.node 777 .leaf .leaf)) (.node 759 (.node 759 (.node 39 .leaf .leaf) .leaf) (.node 735 (.node 175 (.node 95 .leaf .leaf) (.node 735 .leaf .leaf)) (.node 729 (.node 169 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 153 .leaf .leaf))) (.node 249 (.node 217 (.node 201 (.node 185 .leaf .leaf) .leaf) (.node 233 .leaf .leaf)) (.node 297 (.node 281 (.node 265 .leaf .leaf) .leaf) (.node 729 .leaf .leaf)))) .leaf .leaf) (.node 741 (.node 133 (.node 117 (.node 85 .leaf .leaf) .leaf) (.node 741 .leaf .leaf)) .leaf .leaf)) (.node 775 (.node 775 (.node 55 .leaf .leaf) .leaf) (.node 763 (.node 763 .leaf .leaf) .leaf .leaf) .leaf)) (.node 819 (.node 147 (.node 99 (.node 35 .leaf .leaf) .leaf) (.node 819 (.node 195 .leaf .leaf) .leaf)) (.node 817 (.node 817 .leaf .leaf) (.node 813 (.node 813 (.node 93 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 831 (.node 831 (.node 95 .leaf .leaf) .leaf) (.node 825 (.node 121 (.node 105 .leaf .leaf) (.node 825 .leaf .leaf)) .leaf .leaf) .leaf))))
def vtLRRR : VTree := (.node 921 (.node 921 (.node 105 .leaf .leaf) .leaf) (.node 871 (.node 871 .leaf .leaf) (.node 855 (.node 135 (.node 55 .leaf .leaf) (.node 855 .leaf .leaf)) (.node 847 (.node 847 .leaf .leaf) (.node 841 (.node 841 .leaf .leaf) .leaf .leaf) (.node 849 (.node 849 (.node 97 .leaf .leaf) .leaf) .leaf .leaf)) (.node 867 (.node 867 (.node 99 .leaf .leaf) .leaf) (.node 861 (.node 861 (.node 205 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 891 (.node 363 (.node 187 (.node 11 .leaf .leaf) .leaf) (.node 891 .leaf .leaf)) (.node 875 (.node 203 (.node 91 .leaf .leaf) (.node 875 .leaf .leaf)) (.node 873 (.node 873 (.node 105 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 915 (.node 115 (.node 51 (.node 19 .leaf .leaf) .leaf) (.node 915 .leaf .leaf)) (.node 903 (.node 119 (.node 39 (.node 23 .leaf .leaf) (.node 103 .leaf .leaf)) (.node 903 (.node 215 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))) (.node 975 (.node 175 (.node 143 (.node 111 .leaf .leaf) .leaf) (.node 975 .leaf .leaf)) (.node 945 (.node 385 (.node 225 (.node 145 .leaf .leaf) .leaf) (.node 945 .leaf .leaf)) (.node 927 (.node 927 (.node 111 .leaf .leaf) .leaf) (.node 925 (.node 925 .leaf .leaf) .leaf .leaf) (.node 931 (.node 931 .leaf .leaf) .leaf .leaf)) (.node 961 (.node 961 .leaf .leaf) (.node 949 (.node 949 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1005 (.node 1005 (.node 125 .leaf .leaf) .leaf) (.node 999 (.node 135 (.node 39 (.node 23 .leaf .leaf) (.node 119 .leaf .leaf)) (.node 999 (.node 407 .leaf .leaf) .leaf)) (.node 981 (.node 117 (.node 21 .leaf .leaf) (.node 981 .leaf .leaf)) .leaf .leaf) .leaf) (.node 1053 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 429 (.node 221 .leaf .leaf) (.node 1053 .leaf .leaf)))) (.node 1029 (.node 133 (.node 69 (.node 37 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 53 .leaf .leaf)) (.node 101 (.node 85 .leaf .leaf) (.node 117 .leaf .leaf))) (.node 213 (.node 181 (.node 165 (.node 149 .leaf .leaf) .leaf) (.node 197 .leaf .leaf)) (.node 245 (.node 229 .leaf .leaf) (.node 1029 .leaf .leaf)))) .leaf .leaf) .leaf))))
def vtRLLL : VTree := (.node 1225 (.node 1225 .leaf .leaf) (.node 1155 (.node 275 (.node 147 (.node 35 .leaf .leaf) .leaf) (.node 1155 .leaf .leaf)) (.node 1131 (.node 1131 (.node 203 .leaf .leaf) .leaf) (.node 1095 (.node 1095 (.node 135 .leaf .leaf) .leaf) (.node 1089 (.node 1089 (.node 129 .leaf .leaf) .leaf) .leaf .leaf) (.node 1125 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 165 (.node 133 (.node 117 .leaf .leaf) (.node 149 .leaf .leaf)) (.node 1125 (.node 261 .leaf .leaf) .leaf))) .leaf .leaf)) (.node 1147 (.node 1147 .leaf .leaf) (.node 1143 (.node 135 (.node 23 .leaf .leaf) (.node 1143 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 1197 (.node 141 (.node 45 (.node 29 .leaf .leaf) (.node 77 .leaf .leaf)) (.node 285 (.node 189 .leaf .leaf) (.node 1197 .leaf .leaf))) (.node 1161 (.node 473 (.node 153 (.node 137 .leaf .leaf) .leaf) (.node 1161 .leaf .leaf)) (.node 1159 (.node 1159 .leaf .leaf) .leaf .leaf) (.node 1183 (.node 1183 (.node 31 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1215 (.node 175 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 95 (.node 63 .leaf .leaf) .leaf)) (.node 415 (.node 335 (.node 255 .leaf .leaf) .leaf) (.node 1215 (.node 495 .leaf .leaf) .leaf))) (.node 1209 (.node 217 (.node 169 (.node 137 .leaf .leaf) .leaf) (.node 1209 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 1333 (.node 1333 .leaf .leaf) (.node 1287 (.node 1287 (.node 231 .leaf .leaf) .leaf) (.node 1273 (.node 1273 .leaf .leaf) (.node 1251 (.node 1251 (.node 147 .leaf .leaf) .leaf) .leaf .leaf) (.node 1281 (.node 305 (.node 161 (.node 145 .leaf .leaf) .leaf) (.node 1281 .leaf .leaf)) .leaf .leaf)) (.node 1331 (.node 83 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 67 (.node 51 .leaf .leaf) .leaf)) (.node 131 (.node 115 (.node 99 .leaf .leaf) .leaf) (.node 1331 .leaf .leaf))) (.node 1323 (.node 203 (.node 155 (.node 75 (.node 59 .leaf .leaf) .leaf) (.node 171 .leaf .leaf)) (.node 539 (.node 315 .leaf .leaf) (.node 1323 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 1369 (.node 1369 .leaf .leaf) (.node 1365 (.node 325 (.node 245 (.node 165 .leaf .leaf) .leaf) (.node 1365 .leaf .leaf)) (.node 1359 (.node 1359 (.node 159 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 1395 (.node 195 (.node 99 (.node 51 .leaf .leaf) .leaf) (.node 1395 .leaf .leaf)) (.node 1375 (.node 175 (.node 143 (.node 79 .leaf .leaf) .leaf) (.node 1375 (.node 319 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
def vtRLLR : VTree := (.node 1533 (.node 365 (.node 189 (.node 173 .leaf .leaf) .leaf) (.node 1533 .leaf .leaf)) (.node 1467 (.node 171 (.node 27 .leaf .leaf) (.node 1467 .leaf .leaf)) (.node 1443 (.node 259 (.node 195 (.node 163 .leaf .leaf) .leaf) (.node 1443 .leaf .leaf)) (.node 1425 (.node 225 (.node 209 (.node 161 .leaf .leaf) .leaf) (.node 1425 .leaf .leaf)) (.node 1413 (.node 1413 (.node 165 .leaf .leaf) .leaf) .leaf .leaf) (.node 1435 (.node 1435 (.node 91 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1455 (.node 1455 (.node 175 .leaf .leaf) .leaf) (.node 1445 (.node 1445 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1515 (.node 1515 (.node 75 .leaf .leaf) .leaf) (.node 1491 (.node 355 (.node 51 .leaf .leaf) (.node 1491 .leaf .leaf)) (.node 1485 (.node 605 (.node 189 (.node 77 .leaf .leaf) .leaf) (.node 1485 .leaf .leaf)) .leaf .leaf) (.node 1505 (.node 1505 (.node 65 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1521 (.node 273 (.node 177 (.node 49 .leaf .leaf) .leaf) (.node 1521 .leaf .leaf)) (.node 1519 (.node 1519 .leaf .leaf) .leaf .leaf) .leaf))) (.node 1647 (.node 671 (.node 207 (.node 191 .leaf .leaf) .leaf) (.node 1647 .leaf .leaf)) (.node 1587 (.node 1587 (.node 179 .leaf .leaf) .leaf) (.node 1573 (.node 1573 .leaf .leaf) (.node 1539 (.node 179 (.node 51 (.node 35 (.node 19 .leaf .leaf) .leaf) (.node 99 (.node 83 .leaf .leaf) .leaf)) (.node 323 (.node 243 (.node 195 .leaf .leaf) .leaf) (.node 1539 (.node 627 .leaf .leaf) .leaf))) .leaf .leaf) (.node 1575 (.node 231 (.node 183 (.node 55 .leaf .leaf) .leaf) (.node 1575 (.node 375 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 1625 (.node 377 (.node 169 .leaf .leaf) (.node 1625 .leaf .leaf)) (.node 1591 (.node 1591 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1701 (.node 197 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 149 (.node 133 (.node 117 .leaf .leaf) .leaf) (.node 165 .leaf .leaf))) (.node 405 (.node 245 (.node 229 (.node 213 .leaf .leaf) .leaf) (.node 357 (.node 261 .leaf .leaf) .leaf)) (.node 693 (.node 581 (.node 469 .leaf .leaf) .leaf) (.node 1701 .leaf .leaf)))) (.node 1677 (.node 301 (.node 221 (.node 189 .leaf .leaf) .leaf) (.node 1677 .leaf .leaf)) (.node 1659 (.node 395 (.node 203 (.node 187 .leaf .leaf) .leaf) (.node 1659 .leaf .leaf)) .leaf .leaf) .leaf) (.node 1767 (.node 279 (.node 247 (.node 199 .leaf .leaf) .leaf) (.node 1767 .leaf .leaf)) (.node 1755 (.node 315 (.node 155 (.node 75 .leaf .leaf) (.node 235 .leaf .leaf)) (.node 1755 (.node 715 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
def vtRLRL : VTree := (.node 2109 (.node 333 (.node 285 (.node 237 .leaf .leaf) .leaf) (.node 2109 .leaf .leaf)) (.node 1953 (.node 273 (.node 225 (.node 65 .leaf .leaf) .leaf) (.node 1953 (.node 465 .leaf .leaf) .leaf)) (.node 1875 (.node 179 (.node 83 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 67 (.node 51 .leaf .leaf) .leaf)) (.node 131 (.node 115 (.node 99 .leaf .leaf) .leaf) (.node 163 (.node 147 .leaf .leaf) .leaf))) (.node 275 (.node 227 (.node 211 (.node 195 .leaf .leaf) .leaf) (.node 259 (.node 243 .leaf .leaf) .leaf)) (.node 387 (.node 339 (.node 291 .leaf .leaf) .leaf) (.node 1875 (.node 435 .leaf .leaf) .leaf)))) (.node 1827 (.node 435 (.node 99 .leaf .leaf) (.node 1827 .leaf .leaf)) (.node 1815 (.node 215 (.node 87 (.node 23 .leaf .leaf) .leaf) (.node 1815 (.node 231 .leaf .leaf) .leaf)) .leaf .leaf) (.node 1845 (.node 1845 (.node 117 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1911 (.node 343 (.node 231 (.node 215 .leaf .leaf) (.node 247 .leaf .leaf)) (.node 1911 (.node 455 .leaf .leaf) .leaf)) (.node 1881 (.node 297 (.node 121 .leaf .leaf) (.node 1881 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 2035 (.node 2035 (.node 259 .leaf .leaf) .leaf) (.node 1971 (.node 243 (.node 51 (.node 35 .leaf .leaf) (.node 227 .leaf .leaf)) (.node 1971 (.node 803 .leaf .leaf) .leaf)) (.node 1965 (.node 1965 (.node 93 .leaf .leaf) .leaf) .leaf .leaf) (.node 2025 (.node 185 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 169 (.node 153 .leaf .leaf) .leaf))) (.node 281 (.node 233 (.node 217 (.node 201 .leaf .leaf) .leaf) (.node 265 (.node 249 .leaf .leaf) .leaf)) (.node 825 (.node 425 (.node 297 .leaf .leaf) .leaf) (.node 2025 .leaf .leaf)))) .leaf .leaf)) (.node 2067 (.node 371 (.node 51 .leaf .leaf) (.node 2067 .leaf .leaf)) (.node 2037 (.node 485 (.node 245 (.node 229 .leaf .leaf) .leaf) (.node 2037 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 2223 (.node 255 (.node 63 (.node 47 .leaf .leaf) (.node 143 .leaf .leaf)) (.node 399 (.node 351 .leaf .leaf) (.node 2223 .leaf .leaf))) (.node 2187 (.node 459 (.node 235 (.node 123 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) (.node 107 .leaf .leaf))) (.node 187 (.node 155 (.node 139 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 219 (.node 203 .leaf .leaf) .leaf))) (.node 347 (.node 299 (.node 267 (.node 251 .leaf .leaf) (.node 283 .leaf .leaf)) (.node 331 (.node 315 .leaf .leaf) .leaf)) (.node 411 (.node 379 (.node 363 .leaf .leaf) (.node 395 .leaf .leaf)) (.node 443 (.node 427 .leaf .leaf) .leaf)))) (.node 699 (.node 587 (.node 523 (.node 491 (.node 475 .leaf .leaf) (.node 507 .leaf .leaf)) (.node 555 (.node 539 .leaf .leaf) (.node 571 .leaf .leaf))) (.node 651 (.node 619 (.node 603 .leaf .leaf) (.node 635 .leaf .leaf)) (.node 683 (.node 667 .leaf .leaf) .leaf))) (.node 811 (.node 763 (.node 731 (.node 715 .leaf .leaf) (.node 747 .leaf .leaf)) (.node 795 (.node 779 .leaf .leaf) .leaf)) (.node 875 (.node 843 (.node 827 .leaf .leaf) (.node 859 .leaf .leaf)) (.node 2187 (.node 891 .leaf .leaf) .leaf))))) (.node 2145 (.node 273 (.node 241 (.node 49 .leaf .leaf) .leaf) (.node 2145 (.node 385 .leaf .leaf) .leaf)) (.node 2133 (.node 869 (.node 261 (.node 245 .leaf .leaf) .leaf) (.node 2133 .leaf .leaf)) .leaf .leaf) (.node 2163 (.node 515 (.node 259 (.node 243 .leaf .leaf) .leaf) (.node 2163 .leaf .leaf)) .leaf .leaf)) (.node 2205 (.node 525 (.node 285 (.node 125 .leaf .leaf) .leaf) (.node 2205 .leaf .leaf)) (.node 2197 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 165 (.node 133 (.node 117 .leaf .leaf) (.node 149 .leaf .leaf)) (.node 2197 (.node 181 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 2299 (.node 2299 .leaf .leaf) (.node 2289 (.node 545 (.node 273 (.node 257 .leaf .leaf) .leaf) (.node 2289 .leaf .leaf)) (.node 2275 (.node 2275 .leaf .leaf) .leaf .leaf) .leaf) (.node 2331 (.node 267 (.node 75 (.node 43 .leaf .leaf) (.node 91 .leaf .leaf)) (.node 555 (.node 315 .leaf .leaf) (.node 2331 .leaf .leaf))) (.node 2325 (.node 325 (.node 165 (.node 85 .leaf .leaf) (.node 261 .leaf .leaf)) (.node 2325 (.node 341 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
def vtRLRR : VTree := (.node 2695 (.node 2695 (.node 343 .leaf .leaf) .leaf) (.node 2527 (.node 2527 .leaf .leaf) (.node 2475 (.node 363 (.node 315 (.node 123 .leaf .leaf) .leaf) (.node 2475 .leaf .leaf)) (.node 2451 (.node 387 (.node 323 (.node 275 .leaf .leaf) .leaf) (.node 2451 .leaf .leaf)) (.node 2401 (.node 209 (.node 97 (.node 49 (.node 17 (.node 1 .leaf .leaf) (.node 33 .leaf .leaf)) (.node 81 (.node 65 .leaf .leaf) .leaf)) (.node 161 (.node 129 (.node 113 .leaf .leaf) (.node 145 .leaf .leaf)) (.node 193 (.node 177 .leaf .leaf) .leaf))) (.node 321 (.node 273 (.node 241 (.node 225 .leaf .leaf) (.node 257 .leaf .leaf)) (.node 305 (.node 289 .leaf .leaf) .leaf)) (.node 369 (.node 353 (.node 337 .leaf .leaf) .leaf) (.node 2401 (.node 385 .leaf .leaf) .leaf)))) .leaf .leaf) (.node 2457 (.node 297 (.node 105 (.node 73 (.node 57 .leaf .leaf) (.node 89 .leaf .leaf)) (.node 281 (.node 217 .leaf .leaf) .leaf)) (.node 585 (.node 377 (.node 329 .leaf .leaf) (.node 441 .leaf .leaf)) (.node 2457 (.node 1001 .leaf .leaf) .leaf))) .leaf .leaf)) (.node 2523 (.node 2523 (.node 283 .leaf .leaf) .leaf) (.node 2511 (.node 303 (.node 143 (.node 127 (.node 31 .leaf .leaf) .leaf) (.node 287 .leaf .leaf)) (.node 1023 (.node 527 (.node 351 .leaf .leaf) .leaf) (.node 2511 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 2613 (.node 469 (.node 325 (.node 293 .leaf .leaf) .leaf) (.node 2613 .leaf .leaf)) (.node 2601 (.node 297 (.node 41 .leaf .leaf) (.node 2601 .leaf .leaf)) (.node 2541 (.node 605 (.node 301 (.node 285 .leaf .leaf) .leaf) (.node 2541 .leaf .leaf)) .leaf .leaf) .leaf) (.node 2625 (.node 273 (.node 81 (.node 65 (.node 49 .leaf .leaf) .leaf) (.node 161 (.node 145 .leaf .leaf) .leaf)) (.node 609 (.node 385 (.node 305 .leaf .leaf) .leaf) (.node 2625 (.node 625 .leaf .leaf) .leaf))) (.node 2619 (.node 1067 (.node 315 (.node 299 .leaf .leaf) .leaf) (.node 2619 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 2883 (.node 403 (.node 323 .leaf .leaf) (.node 2883 .leaf .leaf)) (.node 2793 (.node 441 (.node 329 (.node 313 .leaf .leaf) (.node 361 .leaf .leaf)) (.node 2793 (.node 665 .leaf .leaf) .leaf)) (.node 2745 (.node 345 (.node 153 (.node 57 .leaf .leaf) .leaf) (.node 2745 .leaf .leaf)) (.node 2709 (.node 309 (.node 85 (.node 69 .leaf .leaf) (.node 117 .leaf .leaf)) (.node 645 (.node 357 .leaf .leaf) (.node 2709 .leaf .leaf))) .leaf .leaf) (.node 2775 (.node 407 (.node 375 (.node 311 .leaf .leaf) .leaf) (.node 2775 .leaf .leaf)) .leaf .leaf)) (.node 2847 (.node 511 (.node 351 (.node 319 .leaf .leaf) .leaf) (.node 2847 .leaf .leaf)) (.node 2835 (.node 355 (.node 147 (.node 131 (.node 35 .leaf .leaf) .leaf) (.node 275 (.node 195 .leaf .leaf) .leaf)) (.node 675 (.node 595 (.node 435 .leaf .leaf) .leaf) (.node 2835 (.node 1155 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 3003 (.node 715 (.node 539 (.node 363 .leaf .leaf) .leaf) (.node 3003 .leaf .leaf)) (.node 2997 (.node 341 (.node 117 (.node 53 (.node 37 .leaf .leaf) (.node 69 .leaf .leaf)) (.node 165 (.node 149 .leaf .leaf) .leaf)) (.node 629 (.node 405 (.node 357 .leaf .leaf) .leaf) (.node 2997 (.node 1221 .leaf .leaf) .leaf))) (.node 2925 (.node 429 (.node 333 (.node 77 .leaf .leaf) .leaf) (.node 2925 (.node 525 .leaf .leaf) .leaf)) .leaf .leaf) .leaf) (.node 3087 (.node 383 (.node 191 (.node 95 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 79 (.node 63 .leaf .leaf) .leaf)) (.node 143 (.node 127 (.node 111 .leaf .leaf) .leaf) (.node 175 (.node 159 .leaf .leaf) .leaf))) (.node 287 (.node 239 (.node 223 (.node 207 .leaf .leaf) .leaf) (.node 271 (.node 255 .leaf .leaf) .leaf)) (.node 335 (.node 319 (.node 303 .leaf .leaf) .leaf) (.node 367 (.node 351 .leaf .leaf) .leaf)))) (.node 575 (.node 479 (.node 431 (.node 415 (.node 399 .leaf .leaf) .leaf) (.node 463 (.node 447 .leaf .leaf) .leaf)) (.node 527 (.node 511 (.node 495 .leaf .leaf) .leaf) (.node 559 (.node 543 .leaf .leaf) .leaf))) (.node 671 (.node 623 (.node 607 (.node 591 .leaf .leaf) .leaf) (.node 655 (.node 639 .leaf .leaf) .leaf)) (.node 719 (.node 703 (.node 687 .leaf .leaf) .leaf) (.node 3087 (.node 735 .leaf .leaf) .leaf))))) (.node 3025 (.node 385 (.node 145 (.node 49 .leaf .leaf) .leaf) (.node 3025 .leaf .leaf)) .leaf .leaf) .leaf))))
def vtRRLL : VTree := (.node 3675 (.node 539 (.node 427 (.node 411 .leaf .leaf) (.node 475 .leaf .leaf)) (.node 3675 (.node 875 .leaf .leaf) .leaf)) (.node 3465 (.node 825 (.node 441 (.node 105 .leaf .leaf) .leaf) (.node 3465 .leaf .leaf)) (.node 3249 (.node 209 (.node 65 (.node 49 .leaf .leaf) (.node 81 .leaf .leaf)) (.node 513 (.node 369 .leaf .leaf) (.node 3249 .leaf .leaf))) (.node 3159 (.node 327 (.node 167 (.node 87 (.node 39 (.node 23 (.node 7 .leaf .leaf) .leaf) (.node 71 (.node 55 .leaf .leaf) .leaf)) (.node 135 (.node 119 (.node 103 .leaf .leaf) .leaf) (.node 151 .leaf .leaf))) (.node 247 (.node 215 (.node 199 (.node 183 .leaf .leaf) .leaf) (.node 231 .leaf .leaf)) (.node 295 (.node 279 (.node 263 .leaf .leaf) .leaf) (.node 311 .leaf .leaf)))) (.node 503 (.node 423 (.node 375 (.node 359 (.node 343 .leaf .leaf) .leaf) (.node 407 (.node 391 .leaf .leaf) .leaf)) (.node 471 (.node 455 (.node 439 .leaf .leaf) .leaf) (.node 487 .leaf .leaf))) (.node 663 (.node 551 (.node 535 (.node 519 .leaf .leaf) .leaf) (.node 567 .leaf .leaf)) (.node 1287 (.node 1079 (.node 871 .leaf .leaf) .leaf) (.node 3159 .leaf .leaf))))) (.node 3135 (.node 399 (.node 351 (.node 63 .leaf .leaf) .leaf) (.node 3135 (.node 495 .leaf .leaf) .leaf)) .leaf .leaf) (.node 3211 (.node 3211 .leaf .leaf) .leaf .leaf)) (.node 3441 (.node 481 (.node 465 (.node 385 .leaf .leaf) .leaf) (.node 3441 .leaf .leaf)) (.node 3375 (.node 287 (.node 143 (.node 79 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 63 .leaf .leaf)) (.node 111 (.node 95 .leaf .leaf) (.node 127 .leaf .leaf))) (.node 223 (.node 191 (.node 175 (.node 159 .leaf .leaf) .leaf) (.node 207 .leaf .leaf)) (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf)))) (.node 431 (.node 367 (.node 335 (.node 319 (.node 303 .leaf .leaf) .leaf) (.node 351 .leaf .leaf)) (.node 399 (.node 383 .leaf .leaf) (.node 415 .leaf .leaf))) (.node 495 (.node 463 (.node 447 .leaf .leaf) (.node 479 .leaf .leaf)) (.node 1375 (.node 783 .leaf .leaf) (.node 3375 .leaf .leaf))))) .leaf .leaf) .leaf)) (.node 3591 (.node 407 (.node 87 (.node 55 (.node 39 .leaf .leaf) (.node 71 .leaf .leaf)) (.node 135 (.node 119 .leaf .leaf) (.node 231 .leaf .leaf))) (.node 567 (.node 455 (.node 423 .leaf .leaf) (.node 551 .leaf .leaf)) (.node 1463 (.node 855 .leaf .leaf) (.node 3591 .leaf .leaf)))) (.node 3483 (.node 411 (.node 187 (.node 171 (.node 43 .leaf .leaf) .leaf) (.node 395 .leaf .leaf)) (.node 1419 (.node 731 (.node 459 .leaf .leaf) .leaf) (.node 3483 .leaf .leaf))) (.node 3477 (.node 549 (.node 437 (.node 389 .leaf .leaf) .leaf) (.node 3477 .leaf .leaf)) .leaf .leaf) (.node 3549 (.node 429 (.node 397 (.node 93 (.node 29 .leaf .leaf) .leaf) (.node 413 .leaf .leaf)) (.node 845 (.node 637 .leaf .leaf) (.node 3549 .leaf .leaf))) .leaf .leaf)) (.node 3645 (.node 445 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 285 (.node 205 .leaf .leaf) (.node 365 .leaf .leaf)))) (.node 1085 (.node 765 (.node 605 (.node 525 .leaf .leaf) (.node 685 .leaf .leaf)) (.node 925 (.node 845 .leaf .leaf) (.node 1005 .leaf .leaf))) (.node 1405 (.node 1245 (.node 1165 .leaf .leaf) (.node 1325 .leaf .leaf)) (.node 3645 (.node 1485 .leaf .leaf) .leaf)))) (.node 3627 (.node 507 (.node 411 (.node 91 .leaf .leaf) .leaf) (.node 3627 (.node 651 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))) (.node 3999 (.node 559 (.node 527 (.node 447 .leaf .leaf) .leaf) (.node 3999 .leaf .leaf)) (.node 3885 (.node 925 (.node 525 (.node 445 .leaf .leaf) .leaf) (.node 3885 .leaf .leaf)) (.node 3819 (.node 603 (.node 475 (.node 427 .leaf .leaf) .leaf) (.node 3819 .leaf .leaf)) (.node 3705 (.node 665 (.node 585 (.node 425 .leaf .leaf) .leaf) (.node 3705 .leaf .leaf)) .leaf .leaf) (.node 3843 (.node 483 (.node 435 (.node 115 .leaf .leaf) .leaf) (.node 3843 (.node 915 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 3993 (.node 249 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) (.node 233 .leaf .leaf)))) (.node 377 (.node 313 (.node 281 (.node 265 .leaf .leaf) (.node 297 .leaf .leaf)) (.node 345 (.node 329 .leaf .leaf) (.node 361 .leaf .leaf))) (.node 441 (.node 409 (.node 393 .leaf .leaf) (.node 425 .leaf .leaf)) (.node 473 (.node 457 .leaf .leaf) (.node 3993 .leaf .leaf))))) (.node 3969 (.node 273 (.node 161 (.node 113 (.node 97 (.node 49 .leaf .leaf) .leaf) (.node 145 (.node 129 .leaf .leaf) .leaf)) (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 225 .leaf .leaf))) (.node 609 (.node 465 (.node 449 (.node 385 .leaf .leaf) .leaf) (.node 513 (.node 497 .leaf .leaf) .leaf)) (.node 1617 (.node 945 (.node 833 .leaf .leaf) .leaf) (.node 3969 .leaf .leaf)))) .leaf .leaf) .leaf)) (.node 4185 (.node 505 (.node 153 (.node 121 (.node 73 .leaf .leaf) .leaf) (.node 297 .leaf .leaf)) (.node 1705 (.node 585 .leaf .leaf) (.node 4185 .leaf .leaf))) (.node 4125 (.node 429 (.node 189 (.node 77 (.node 29 .leaf .leaf) .leaf) (.node 253 (.node 237 .leaf .leaf) .leaf)) (.node 957 (.node 605 (.node 525 .leaf .leaf) .leaf) (.node 4125 .leaf .leaf))) (.node 4107 (.node 555 (.node 459 .leaf .leaf) (.node 4107 .leaf .leaf)) .leaf .leaf) .leaf) (.node 4305 (.node 1025 (.node 273 (.node 65 .leaf .leaf) .leaf) (.node 4305 .leaf .leaf)) (.node 4275 (.node 483 (.node 99 (.node 83 .leaf .leaf) (.node 275 .leaf .leaf)) (.node 675 (.node 627 .leaf .leaf) (.node 4275 .leaf .leaf))) .leaf .leaf) .leaf))))
def vtRRLR : VTree := (.node 5005 (.node 5005 (.node 637 .leaf .leaf) .leaf) (.node 4719 (.node 847 (.node 559 (.node 527 .leaf .leaf) .leaf) (.node 4719 .leaf .leaf)) (.node 4557 (.node 637 (.node 525 (.node 509 .leaf .leaf) (.node 589 .leaf .leaf)) (.node 4557 (.node 1085 .leaf .leaf) .leaf)) (.node 4455 (.node 231 (.node 119 (.node 55 (.node 7 .leaf .leaf) .leaf) (.node 183 .leaf .leaf)) (.node 1815 (.node 935 (.node 567 .leaf .leaf) .leaf) (.node 4455 .leaf .leaf))) (.node 4335 (.node 4335 (.node 495 .leaf .leaf) .leaf) .leaf .leaf) (.node 4515 (.node 595 (.node 195 (.node 115 .leaf .leaf) (.node 515 .leaf .leaf)) (.node 4515 (.node 1075 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 4617 (.node 297 (.node 137 (.node 73 (.node 41 (.node 9 .leaf .leaf) (.node 57 .leaf .leaf)) (.node 105 (.node 89 .leaf .leaf) (.node 121 .leaf .leaf))) (.node 249 (.node 217 (.node 153 .leaf .leaf) (.node 233 .leaf .leaf)) (.node 281 (.node 265 .leaf .leaf) .leaf))) (.node 665 (.node 553 (.node 521 (.node 361 .leaf .leaf) (.node 537 .leaf .leaf)) (.node 585 (.node 569 .leaf .leaf) .leaf)) (.node 1577 (.node 969 (.node 729 .leaf .leaf) (.node 1273 .leaf .leaf)) (.node 4617 (.node 1881 .leaf .leaf) .leaf)))) (.node 4563 (.node 435 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 387 (.node 355 (.node 339 .leaf .leaf) (.node 371 .leaf .leaf)) (.node 419 (.node 403 .leaf .leaf) .leaf)))) (.node 659 (.node 547 (.node 499 (.node 467 (.node 451 .leaf .leaf) (.node 483 .leaf .leaf)) (.node 531 (.node 515 .leaf .leaf) .leaf)) (.node 611 (.node 579 (.node 563 .leaf .leaf) (.node 595 .leaf .leaf)) (.node 643 (.node 627 .leaf .leaf) .leaf))) (.node 771 (.node 723 (.node 691 (.node 675 .leaf .leaf) (.node 707 .leaf .leaf)) (.node 755 (.node 739 .leaf .leaf) .leaf)) (.node 819 (.node 803 (.node 787 .leaf .leaf) .leaf) (.node 4563 (.node 1859 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf)) (.node 4773 (.node 645 (.node 629 (.node 533 .leaf .leaf) .leaf) (.node 4773 .leaf .leaf)) (.node 4761 (.node 4761 (.node 537 .leaf .leaf) .leaf) (.node 4725 (.node 693 (.node 533 (.node 165 (.node 149 .leaf .leaf) .leaf) (.node 581 (.node 549 .leaf .leaf) .leaf)) (.node 1925 (.node 1125 (.node 725 .leaf .leaf) .leaf) (.node 4725 .leaf .leaf))) .leaf .leaf) .leaf) (.node 4913 (.node 161 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 145 .leaf .leaf))) (.node 257 (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf)) (.node 305 (.node 289 (.node 273 .leaf .leaf) .leaf) (.node 4913 .leaf .leaf)))) (.node 4875 (.node 555 (.node 203 (.node 139 (.node 91 .leaf .leaf) .leaf) (.node 507 (.node 299 .leaf .leaf) .leaf)) (.node 1131 (.node 875 (.node 715 .leaf .leaf) .leaf) (.node 4875 .leaf .leaf))) .leaf .leaf) .leaf))) (.node 6105 (.node 777 (.node 681 (.node 105 .leaf .leaf) .leaf) (.node 6105 (.node 825 .leaf .leaf) .leaf)) (.node 5589 (.node 1541 (.node 805 (.node 437 (.node 69 .leaf .leaf) .leaf) (.node 1173 .leaf .leaf)) (.node 2277 (.node 1909 .leaf .leaf) (.node 5589 .leaf .leaf))) (.node 5103 (.node 687 (.node 351 (.node 175 (.node 95 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 79 (.node 63 .leaf .leaf) .leaf)) (.node 143 (.node 127 (.node 111 .leaf .leaf) .leaf) (.node 159 .leaf .leaf))) (.node 271 (.node 223 (.node 207 (.node 191 .leaf .leaf) .leaf) (.node 255 (.node 239 .leaf .leaf) .leaf)) (.node 319 (.node 303 (.node 287 .leaf .leaf) .leaf) (.node 335 .leaf .leaf)))) (.node 527 (.node 447 (.node 399 (.node 383 (.node 367 .leaf .leaf) .leaf) (.node 431 (.node 415 .leaf .leaf) .leaf)) (.node 495 (.node 479 (.node 463 .leaf .leaf) .leaf) (.node 511 .leaf .leaf))) (.node 607 (.node 575 (.node 559 (.node 543 .leaf .leaf) .leaf) (.node 591 .leaf .leaf)) (.node 655 (.node 639 (.node 623 .leaf .leaf) .leaf) (.node 671 .leaf .leaf))))) (.node 1039 (.node 863 (.node 783 (.node 735 (.node 719 (.node 703 .leaf .leaf) .leaf) (.node 767 (.node 751 .leaf .leaf) .leaf)) (.node 831 (.node 815 (.node 799 .leaf .leaf) .leaf) (.node 847 .leaf .leaf))) (.node 959 (.node 911 (.node 895 (.node 879 .leaf .leaf) .leaf) (.node 943 (.node 927 .leaf .leaf) .leaf)) (.node 1007 (.node 991 (.node 975 .leaf .leaf) .leaf) (.node 1023 .leaf .leaf)))) (.node 1215 (.node 1135 (.node 1087 (.node 1071 (.node 1055 .leaf .leaf) .leaf) (.node 1119 (.node 1103 .leaf .leaf) .leaf)) (.node 1183 (.node 1167 (.node 1151 .leaf .leaf) .leaf) (.node 1199 .leaf .leaf))) (.node 1743 (.node 1519 (.node 1407 (.node 1295 .leaf .leaf) .leaf) (.node 1631 .leaf .leaf)) (.node 2079 (.node 1967 (.node 1855 .leaf .leaf) .leaf) (.node 5103 .leaf .leaf)))))) (.node 5031 (.node 663 (.node 567 (.node 119 .leaf .leaf) .leaf) (.node 5031 (.node 903 .leaf .leaf) .leaf)) .leaf .leaf) (.node 5145 (.node 665 (.node 345 (.node 185 (.node 105 (.node 25 .leaf .leaf) .leaf) (.node 265 .leaf .leaf)) (.node 505 (.node 425 .leaf .leaf) (.node 585 .leaf .leaf))) (.node 1065 (.node 905 (.node 825 (.node 745 .leaf .leaf) .leaf) (.node 985 .leaf .leaf)) (.node 1225 (.node 1145 .leaf .leaf) (.node 5145 .leaf .leaf)))) .leaf .leaf)) (.node 6075 (.node 491 (.node 251 (.node 123 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) (.node 107 .leaf .leaf))) (.node 187 (.node 155 (.node 139 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 219 (.node 203 .leaf .leaf) (.node 235 .leaf .leaf)))) (.node 379 (.node 315 (.node 283 (.node 267 .leaf .leaf) (.node 299 .leaf .leaf)) (.node 347 (.node 331 .leaf .leaf) (.node 363 .leaf .leaf))) (.node 443 (.node 411 (.node 395 .leaf .leaf) (.node 427 .leaf .leaf)) (.node 475 (.node 459 .leaf .leaf) .leaf)))) (.node 747 (.node 619 (.node 555 (.node 523 (.node 507 .leaf .leaf) (.node 539 .leaf .leaf)) (.node 587 (.node 571 .leaf .leaf) (.node 603 .leaf .leaf))) (.node 683 (.node 651 (.node 635 .leaf .leaf) (.node 667 .leaf .leaf)) (.node 715 (.node 699 .leaf .leaf) (.node 731 .leaf .leaf)))) (.node 875 (.node 811 (.node 779 (.node 763 .leaf .leaf) (.node 795 .leaf .leaf)) (.node 843 (.node 827 .leaf .leaf) (.node 859 .leaf .leaf))) (.node 2075 (.node 1275 (.node 891 .leaf .leaf) (.node 1675 .leaf .leaf)) (.node 6075 (.node 2475 .leaf .leaf) .leaf))))) (.node 5625 (.node 457 (.node 233 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 345 (.node 297 (.node 265 (.node 249 .leaf .leaf) (.node 281 .leaf .leaf)) (.node 329 (.node 313 .leaf .leaf) .leaf)) (.node 409 (.node 377 (.node 361 .leaf .leaf) (.node 393 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) .leaf)))) (.node 697 (.node 585 (.node 521 (.node 489 (.node 473 .leaf .leaf) (.node 505 .leaf .leaf)) (.node 553 (.node 537 .leaf .leaf) (.node 569 .leaf .leaf))) (.node 649 (.node 617 (.node 601 .leaf .leaf) (.node 633 .leaf .leaf)) (.node 681 (.node 665 .leaf .leaf) .leaf))) (.node 809 (.node 761 (.node 729 (.node 713 .leaf .leaf) (.node 745 .leaf .leaf)) (.node 793 (.node 777 .leaf .leaf) .leaf)) (.node 1161 (.node 873 (.node 825 .leaf .leaf) (.node 1017 .leaf .leaf)) (.node 5625 (.node 1305 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf)) (.node 6561 (.node 1345 (.node 673 (.node 337 (.node 161 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 145 .leaf .leaf))) (.node 257 (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf)) (.node 305 (.node 289 (.node 273 .leaf .leaf) .leaf) (.node 321 .leaf .leaf)))) (.node 513 (.node 433 (.node 385 (.node 369 (.node 353 .leaf .leaf) .leaf) (.node 417 (.node 401 .leaf .leaf) .leaf)) (.node 481 (.node 465 (.node 449 .leaf .leaf) .leaf) (.node 497 .leaf .leaf))) (.node 593 (.node 561 (.node 545 (.node 529 .leaf .leaf) .leaf) (.node 577 .leaf .leaf)) (.node 641 (.node 625 (.node 609 .leaf .leaf) .leaf) (.node 657 .leaf .leaf))))) (.node 1009 (.node 849 (.node 769 (.node 721 (.node 705 (.node 689 .leaf .leaf) .leaf) (.node 753 (.node 737 .leaf .leaf) .leaf)) (.node 817 (.node 801 (.node 785 .leaf .leaf) .leaf) (.node 833 .leaf .leaf))) (.node 929 (.node 897 (.node 881 (.node 865 .leaf .leaf) .leaf) (.node 913 .leaf .leaf)) (.node 977 (.node 961 (.node 945 .leaf .leaf) .leaf) (.node 993 .leaf .leaf)))) (.node 1185 (.node 1105 (.node 1057 (.node 1041 (.node 1025 .leaf .leaf) .leaf) (.node 1089 (.node 1073 .leaf .leaf) .leaf)) (.node 1153 (.node 1137 (.node 1121 .leaf .leaf) .leaf) (.node 1169 .leaf .leaf))) (.node 1265 (.node 1233 (.node 1217 (.node 1201 .leaf .leaf) .leaf) (.node 1249 .leaf .leaf)) (.node 1313 (.node 1297 (.node 1281 .leaf .leaf) .leaf) (.node 1329 .leaf .leaf)))))) (.node 2033 (.node 1697 (.node 1521 (.node 1441 (.node 1393 (.node 1377 (.node 1361 .leaf .leaf) .leaf) (.node 1425 (.node 1409 .leaf .leaf) .leaf)) (.node 1489 (.node 1473 (.node 1457 .leaf .leaf) .leaf) (.node 1505 .leaf .leaf))) (.node 1617 (.node 1569 (.node 1553 (.node 1537 .leaf .leaf) .leaf) (.node 1601 (.node 1585 .leaf .leaf) .leaf)) (.node 1665 (.node 1649 (.node 1633 .leaf .leaf) .leaf) (.node 1681 .leaf .leaf)))) (.node 1873 (.node 1793 (.node 1745 (.node 1729 (.node 1713 .leaf .leaf) .leaf) (.node 1777 (.node 1761 .leaf .leaf) .leaf)) (.node 1841 (.node 1825 (.node 1809 .leaf .leaf) .leaf) (.node 1857 .leaf .leaf))) (.node 1953 (.node 1921 (.node 1905 (.node 1889 .leaf .leaf) .leaf) (.node 1937 .leaf .leaf)) (.node 2001 (.node 1985 (.node 1969 .leaf .leaf) .leaf) (.node 2017 .leaf .leaf))))) (.node 2369 (.node 2209 (.node 2129 (.node 2081 (.node 2065 (.node 2049 .leaf .leaf) .leaf) (.node 2113 (.node 2097 .leaf .leaf) .leaf)) (.node 2177 (.node 2161 (.node 2145 .leaf .leaf) .leaf) (.node 2193 .leaf .leaf))) (.node 2289 (.node 2257 (.node 2241 (.node 2225 .leaf .leaf) .leaf) (.node 2273 .leaf .leaf)) (.node 2337 (.node 2321 (.node 2305 .leaf .leaf) .leaf) (.node 2353 .leaf .leaf)))) (.node 2545 (.node 2465 (.node 2417 (.node 2401 (.node 2385 .leaf .leaf) .leaf) (.node 2449 (.node 2433 .leaf .leaf) .leaf)) (.node 2513 (.node 2497 (.node 2481 .leaf .leaf) .leaf) (.node 2529 .leaf .leaf))) (.node 2625 (.node 2593 (.node 2577 (.node 2561 .leaf .leaf) .leaf) (.node 2609 .leaf .leaf)) (.node 2673 (.node 2657 (.node 2641 .leaf .leaf) .leaf) (.node 6561 .leaf .leaf))))))) (.node 6435 (.node 819 (.node 723 (.node 147 .leaf .leaf) .leaf) (.node 6435 (.node 1155 .leaf .leaf) .leaf)) (.node 6327 (.node 407 (.node 119 (.node 103 (.node 87 .leaf .leaf) .leaf) (.node 247 (.node 135 .leaf .leaf) .leaf)) (.node 999 (.node 855 (.node 711 .leaf .leaf) .leaf) (.node 6327 .leaf .leaf))) .leaf .leaf) .leaf) (.node 6615 (.node 1015 (.node 775 (.node 375 (.node 295 .leaf .leaf) .leaf) (.node 855 .leaf .leaf)) (.node 2695 (.node 1575 .leaf .leaf) (.node 6615 .leaf .leaf))) (.node 6591 (.node 607 (.node 303 (.node 159 (.node 79 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 63 .leaf .leaf)) (.node 127 (.node 111 (.node 95 .leaf .leaf) .leaf) (.node 143 .leaf .leaf))) (.node 239 (.node 207 (.node 191 (.node 175 .leaf .leaf) .leaf) (.node 223 .leaf .leaf)) (.node 271 (.node 255 .leaf .leaf) (.node 287 .leaf .leaf)))) (.node 463 (.node 383 (.node 351 (.node 335 (.node 319 .leaf .leaf) .leaf) (.node 367 .leaf .leaf)) (.node 431 (.node 415 (.node 399 .leaf .leaf) .leaf) (.node 447 .leaf .leaf))) (.node 543 (.node 511 (.node 495 (.node 479 .leaf .leaf) .leaf) (.node 527 .leaf .leaf)) (.node 575 (.node 559 .leaf .leaf) (.node 591 .leaf .leaf))))) (.node 911 (.node 767 (.node 687 (.node 655 (.node 639 (.node 623 .leaf .leaf) .leaf) (.node 671 .leaf .leaf)) (.node 735 (.node 719 (.node 703 .leaf .leaf) .leaf) (.node 751 .leaf .leaf))) (.node 847 (.node 815 (.node 799 (.node 783 .leaf .leaf) .leaf) (.node 831 .leaf .leaf)) (.node 879 (.node 863 .leaf .leaf) (.node 895 .leaf .leaf)))) (.node 1071 (.node 991 (.node 959 (.node 943 (.node 927 .leaf .leaf) .leaf) (.node 975 .leaf .leaf)) (.node 1039 (.node 1023 (.node 1007 .leaf .leaf) .leaf) (.node 1055 .leaf .leaf))) (.node 1151 (.node 1119 (.node 1103 (.node 1087 .leaf .leaf) .leaf) (.node 1135 .leaf .leaf)) (.node 1183 (.node 1167 .leaf .leaf) (.node 6591 .leaf .leaf)))))) .leaf .leaf) .leaf))))
def vtRRRL : VTree := (.node 7623 (.node 903 (.node 855 (.node 215 .leaf .leaf) .leaf) (.node 7623 (.node 1815 .leaf .leaf) .leaf)) (.node 7125 (.node 741 (.node 197 (.node 133 (.node 117 .leaf .leaf) .leaf) (.node 437 (.node 261 .leaf .leaf) .leaf)) (.node 1125 (.node 1045 (.node 805 .leaf .leaf) .leaf) (.node 7125 (.node 1653 .leaf .leaf) .leaf))) (.node 6897 (.node 1089 (.node 817 (.node 769 .leaf .leaf) .leaf) (.node 6897 .leaf .leaf)) (.node 6859 (.node 203 (.node 107 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) .leaf)) (.node 155 (.node 139 (.node 123 .leaf .leaf) .leaf) (.node 187 (.node 171 .leaf .leaf) .leaf))) (.node 315 (.node 267 (.node 235 (.node 219 .leaf .leaf) (.node 251 .leaf .leaf)) (.node 299 (.node 283 .leaf .leaf) .leaf)) (.node 363 (.node 347 (.node 331 .leaf .leaf) .leaf) (.node 6859 (.node 379 .leaf .leaf) .leaf)))) (.node 6825 (.node 1001 (.node 793 (.node 777 (.node 761 .leaf .leaf) .leaf) (.node 825 .leaf .leaf)) (.node 1625 (.node 1225 .leaf .leaf) (.node 6825 .leaf .leaf))) .leaf .leaf) (.node 6875 (.node 395 (.node 187 (.node 91 (.node 43 (.node 11 .leaf .leaf) .leaf) (.node 155 (.node 107 .leaf .leaf) .leaf)) (.node 347 (.node 299 (.node 203 .leaf .leaf) .leaf) (.node 363 .leaf .leaf))) (.node 1067 (.node 875 (.node 715 (.node 539 .leaf .leaf) .leaf) (.node 891 .leaf .leaf)) (.node 1595 (.node 1419 (.node 1243 .leaf .leaf) .leaf) (.node 6875 .leaf .leaf)))) .leaf .leaf)) (.node 6993 (.node 785 (.node 161 (.node 113 (.node 65 (.node 49 .leaf .leaf) .leaf) (.node 129 .leaf .leaf)) (.node 225 (.node 209 .leaf .leaf) (.node 273 .leaf .leaf))) (.node 1073 (.node 833 (.node 801 .leaf .leaf) (.node 945 .leaf .leaf)) (.node 2849 (.node 1665 .leaf .leaf) (.node 6993 .leaf .leaf)))) (.node 6975 (.node 495 (.node 255 (.node 143 (.node 63 .leaf .leaf) .leaf) (.node 303 .leaf .leaf)) (.node 1023 (.node 975 (.node 783 .leaf .leaf) .leaf) (.node 6975 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 7533 (.node 845 (.node 365 (.node 205 (.node 93 (.node 13 .leaf .leaf) (.node 189 .leaf .leaf)) (.node 349 (.node 221 .leaf .leaf) .leaf)) (.node 413 (.node 397 (.node 381 .leaf .leaf) .leaf) (.node 589 (.node 429 .leaf .leaf) .leaf))) (.node 1085 (.node 893 (.node 877 (.node 861 .leaf .leaf) .leaf) (.node 1053 (.node 909 .leaf .leaf) .leaf)) (.node 2573 (.node 2077 (.node 1581 .leaf .leaf) .leaf) (.node 7533 (.node 3069 .leaf .leaf) .leaf)))) (.node 7371 (.node 427 (.node 219 (.node 123 (.node 75 (.node 59 (.node 43 .leaf .leaf) .leaf) (.node 107 (.node 91 .leaf .leaf) .leaf)) (.node 171 (.node 155 (.node 139 .leaf .leaf) .leaf) (.node 203 (.node 187 .leaf .leaf) .leaf))) (.node 315 (.node 267 (.node 251 (.node 235 .leaf .leaf) .leaf) (.node 299 (.node 283 .leaf .leaf) .leaf)) (.node 379 (.node 363 (.node 347 .leaf .leaf) .leaf) (.node 411 (.node 395 .leaf .leaf) .leaf)))) (.node 875 (.node 651 (.node 475 (.node 459 (.node 443 .leaf .leaf) .leaf) (.node 539 (.node 507 .leaf .leaf) .leaf)) (.node 827 (.node 763 (.node 715 .leaf .leaf) .leaf) (.node 859 (.node 843 .leaf .leaf) .leaf))) (.node 1211 (.node 987 (.node 923 (.node 891 .leaf .leaf) .leaf) (.node 1131 (.node 1099 .leaf .leaf) .leaf)) (.node 1755 (.node 1547 (.node 1323 .leaf .leaf) .leaf) (.node 7371 (.node 3003 .leaf .leaf) .leaf))))) (.node 7203 (.node 867 (.node 435 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 387 (.node 355 (.node 339 .leaf .leaf) (.node 371 .leaf .leaf)) (.node 419 (.node 403 .leaf .leaf) .leaf)))) (.node 659 (.node 547 (.node 499 (.node 467 (.node 451 .leaf .leaf) (.node 483 .leaf .leaf)) (.node 531 (.node 515 .leaf .leaf) .leaf)) (.node 611 (.node 579 (.node 563 .leaf .leaf) (.node 595 .leaf .leaf)) (.node 643 (.node 627 .leaf .leaf) .leaf))) (.node 771 (.node 723 (.node 691 (.node 675 .leaf .leaf) (.node 707 .leaf .leaf)) (.node 755 (.node 739 .leaf .leaf) .leaf)) (.node 819 (.node 803 (.node 787 .leaf .leaf) .leaf) (.node 851 (.node 835 .leaf .leaf) .leaf))))) (.node 1315 (.node 1091 (.node 979 (.node 931 (.node 899 (.node 883 .leaf .leaf) (.node 915 .leaf .leaf)) (.node 963 (.node 947 .leaf .leaf) .leaf)) (.node 1043 (.node 1011 (.node 995 .leaf .leaf) (.node 1027 .leaf .leaf)) (.node 1075 (.node 1059 .leaf .leaf) .leaf))) (.node 1203 (.node 1155 (.node 1123 (.node 1107 .leaf .leaf) (.node 1139 .leaf .leaf)) (.node 1187 (.node 1171 .leaf .leaf) .leaf)) (.node 1267 (.node 1235 (.node 1219 .leaf .leaf) (.node 1251 .leaf .leaf)) (.node 1299 (.node 1283 .leaf .leaf) .leaf)))) (.node 1539 (.node 1427 (.node 1379 (.node 1347 (.node 1331 .leaf .leaf) (.node 1363 .leaf .leaf)) (.node 1411 (.node 1395 .leaf .leaf) .leaf)) (.node 1491 (.node 1459 (.node 1443 .leaf .leaf) (.node 1475 .leaf .leaf)) (.node 1523 (.node 1507 .leaf .leaf) .leaf))) (.node 1651 (.node 1603 (.node 1571 (.node 1555 .leaf .leaf) (.node 1587 .leaf .leaf)) (.node 1635 (.node 1619 .leaf .leaf) .leaf)) (.node 1699 (.node 1683 (.node 1667 .leaf .leaf) .leaf) (.node 7203 (.node 1715 .leaf .leaf) .leaf)))))) .leaf .leaf) (.node 7425 (.node 945 (.node 385 (.node 369 (.node 193 .leaf .leaf) .leaf) (.node 913 .leaf .leaf)) (.node 3025 (.node 1089 .leaf .leaf) (.node 7425 .leaf .leaf))) .leaf .leaf)) (.node 7581 (.node 1197 (.node 861 (.node 845 .leaf .leaf) (.node 893 .leaf .leaf)) (.node 7581 (.node 1805 .leaf .leaf) .leaf)) (.node 7569 (.node 7569 (.node 849 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 9261 (.node 1133 (.node 573 (.node 285 (.node 141 (.node 77 (.node 45 (.node 29 (.node 13 .leaf .leaf) .leaf) (.node 61 .leaf .leaf)) (.node 109 (.node 93 .leaf .leaf) (.node 125 .leaf .leaf))) (.node 221 (.node 189 (.node 173 (.node 157 .leaf .leaf) .leaf) (.node 205 .leaf .leaf)) (.node 253 (.node 237 .leaf .leaf) (.node 269 .leaf .leaf)))) (.node 429 (.node 365 (.node 333 (.node 317 (.node 301 .leaf .leaf) .leaf) (.node 349 .leaf .leaf)) (.node 397 (.node 381 .leaf .leaf) (.node 413 .leaf .leaf))) (.node 509 (.node 477 (.node 461 (.node 445 .leaf .leaf) .leaf) (.node 493 .leaf .leaf)) (.node 541 (.node 525 .leaf .leaf) (.node 557 .leaf .leaf))))) (.node 861 (.node 717 (.node 653 (.node 621 (.node 605 (.node 589 .leaf .leaf) .leaf) (.node 637 .leaf .leaf)) (.node 685 (.node 669 .leaf .leaf) (.node 701 .leaf .leaf))) (.node 797 (.node 765 (.node 749 (.node 733 .leaf .leaf) .leaf) (.node 781 .leaf .leaf)) (.node 829 (.node 813 .leaf .leaf) (.node 845 .leaf .leaf)))) (.node 1005 (.node 941 (.node 909 (.node 893 (.node 877 .leaf .leaf) .leaf) (.node 925 .leaf .leaf)) (.node 973 (.node 957 .leaf .leaf) (.node 989 .leaf .leaf))) (.node 1069 (.node 1037 (.node 1021 .leaf .leaf) (.node 1053 .leaf .leaf)) (.node 1101 (.node 1085 .leaf .leaf) (.node 1117 .leaf .leaf)))))) (.node 1693 (.node 1421 (.node 1277 (.node 1213 (.node 1181 (.node 1165 (.node 1149 .leaf .leaf) .leaf) (.node 1197 .leaf .leaf)) (.node 1245 (.node 1229 .leaf .leaf) (.node 1261 .leaf .leaf))) (.node 1357 (.node 1325 (.node 1309 (.node 1293 .leaf .leaf) .leaf) (.node 1341 .leaf .leaf)) (.node 1389 (.node 1373 .leaf .leaf) (.node 1405 .leaf .leaf)))) (.node 1565 (.node 1501 (.node 1469 (.node 1453 (.node 1437 .leaf .leaf) .leaf) (.node 1485 .leaf .leaf)) (.node 1533 (.node 1517 .leaf .leaf) (.node 1549 .leaf .leaf))) (.node 1629 (.node 1597 (.node 1581 .leaf .leaf) (.node 1613 .leaf .leaf)) (.node 1661 (.node 1645 .leaf .leaf) (.node 1677 .leaf .leaf))))) (.node 1981 (.node 1837 (.node 1773 (.node 1741 (.node 1725 (.node 1709 .leaf .leaf) .leaf) (.node 1757 .leaf .leaf)) (.node 1805 (.node 1789 .leaf .leaf) (.node 1821 .leaf .leaf))) (.node 1917 (.node 1885 (.node 1869 (.node 1853 .leaf .leaf) .leaf) (.node 1901 .leaf .leaf)) (.node 1949 (.node 1933 .leaf .leaf) (.node 1965 .leaf .leaf)))) (.node 2125 (.node 2061 (.node 2029 (.node 2013 (.node 1997 .leaf .leaf) .leaf) (.node 2045 .leaf .leaf)) (.node 2093 (.node 2077 .leaf .leaf) (.node 2109 .leaf .leaf))) (.node 2189 (.node 2157 (.node 2141 .leaf .leaf) (.node 2173 .leaf .leaf)) (.node 3773 (.node 2205 .leaf .leaf) (.node 9261 .leaf .leaf))))))) (.node 8505 (.node 585 (.node 233 (.node 89 (.node 57 (.node 25 .leaf .leaf) (.node 73 .leaf .leaf)) (.node 201 (.node 105 .leaf .leaf) (.node 217 .leaf .leaf))) (.node 393 (.node 329 (.node 265 .leaf .leaf) (.node 345 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) (.node 505 .leaf .leaf)))) (.node 1305 (.node 985 (.node 745 (.node 665 .leaf .leaf) (.node 825 .leaf .leaf)) (.node 1145 (.node 1065 .leaf .leaf) (.node 1225 .leaf .leaf))) (.node 2905 (.node 2025 (.node 1785 .leaf .leaf) (.node 2345 .leaf .leaf)) (.node 8505 (.node 3465 .leaf .leaf) .leaf)))) (.node 7875 (.node 323 (.node 179 (.node 99 (.node 67 (.node 35 (.node 19 .leaf .leaf) .leaf) (.node 83 .leaf .leaf)) (.node 147 (.node 131 (.node 115 .leaf .leaf) .leaf) (.node 163 .leaf .leaf))) (.node 259 (.node 227 (.node 211 (.node 195 .leaf .leaf) .leaf) (.node 243 .leaf .leaf)) (.node 291 (.node 275 .leaf .leaf) (.node 307 .leaf .leaf)))) (.node 899 (.node 595 (.node 435 (.node 371 (.node 339 .leaf .leaf) .leaf) (.node 483 .leaf .leaf)) (.node 819 (.node 707 .leaf .leaf) (.node 883 .leaf .leaf))) (.node 1155 (.node 1011 (.node 931 (.node 915 .leaf .leaf) .leaf) (.node 1043 .leaf .leaf)) (.node 1875 (.node 1827 .leaf .leaf) (.node 7875 .leaf .leaf))))) (.node 7803 (.node 891 (.node 123 (.node 107 .leaf .leaf) (.node 875 .leaf .leaf)) (.node 7803 (.node 3179 .leaf .leaf) .leaf)) .leaf .leaf) (.node 8085 (.node 1045 (.node 245 (.node 133 .leaf .leaf) (.node 1029 .leaf .leaf)) (.node 8085 (.node 1925 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 9075 (.node 1075 (.node 435 (.node 147 (.node 115 .leaf .leaf) .leaf) (.node 1011 .leaf .leaf)) (.node 1331 (.node 1155 .leaf .leaf) (.node 9075 .leaf .leaf))) (.node 8775 (.node 999 (.node 231 (.node 199 (.node 183 .leaf .leaf) (.node 215 .leaf .leaf)) (.node 775 (.node 375 .leaf .leaf) (.node 983 .leaf .leaf))) (.node 1575 (.node 1175 (.node 1079 .leaf .leaf) (.node 1287 .leaf .leaf)) (.node 8775 (.node 3575 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 9477 (.node 949 (.node 469 (.node 229 (.node 117 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) (.node 101 .leaf .leaf))) (.node 181 (.node 149 (.node 133 .leaf .leaf) (.node 165 .leaf .leaf)) (.node 213 (.node 197 .leaf .leaf) .leaf))) (.node 357 (.node 293 (.node 261 (.node 245 .leaf .leaf) (.node 277 .leaf .leaf)) (.node 325 (.node 309 .leaf .leaf) (.node 341 .leaf .leaf))) (.node 421 (.node 389 (.node 373 .leaf .leaf) (.node 405 .leaf .leaf)) (.node 453 (.node 437 .leaf .leaf) .leaf)))) (.node 709 (.node 597 (.node 533 (.node 501 (.node 485 .leaf .leaf) (.node 517 .leaf .leaf)) (.node 565 (.node 549 .leaf .leaf) (.node 581 .leaf .leaf))) (.node 661 (.node 629 (.node 613 .leaf .leaf) (.node 645 .leaf .leaf)) (.node 693 (.node 677 .leaf .leaf) .leaf))) (.node 837 (.node 773 (.node 741 (.node 725 .leaf .leaf) (.node 757 .leaf .leaf)) (.node 805 (.node 789 .leaf .leaf) (.node 821 .leaf .leaf))) (.node 901 (.node 869 (.node 853 .leaf .leaf) (.node 885 .leaf .leaf)) (.node 933 (.node 917 .leaf .leaf) .leaf))))) (.node 1429 (.node 1189 (.node 1077 (.node 1013 (.node 981 (.node 965 .leaf .leaf) (.node 997 .leaf .leaf)) (.node 1045 (.node 1029 .leaf .leaf) (.node 1061 .leaf .leaf))) (.node 1141 (.node 1109 (.node 1093 .leaf .leaf) (.node 1125 .leaf .leaf)) (.node 1173 (.node 1157 .leaf .leaf) .leaf))) (.node 1317 (.node 1253 (.node 1221 (.node 1205 .leaf .leaf) (.node 1237 .leaf .leaf)) (.node 1285 (.node 1269 .leaf .leaf) (.node 1301 .leaf .leaf))) (.node 1381 (.node 1349 (.node 1333 .leaf .leaf) (.node 1365 .leaf .leaf)) (.node 1413 (.node 1397 .leaf .leaf) .leaf)))) (.node 1669 (.node 1557 (.node 1493 (.node 1461 (.node 1445 .leaf .leaf) (.node 1477 .leaf .leaf)) (.node 1525 (.node 1509 .leaf .leaf) (.node 1541 .leaf .leaf))) (.node 1621 (.node 1589 (.node 1573 .leaf .leaf) (.node 1605 .leaf .leaf)) (.node 1653 (.node 1637 .leaf .leaf) .leaf))) (.node 2821 (.node 1989 (.node 1701 (.node 1685 .leaf .leaf) (.node 1781 .leaf .leaf)) (.node 2405 (.node 2197 .leaf .leaf) (.node 2613 .leaf .leaf))) (.node 3653 (.node 3237 (.node 3029 .leaf .leaf) (.node 3445 .leaf .leaf)) (.node 9477 (.node 3861 .leaf .leaf) .leaf)))))) (.node 9405 (.node 1053 (.node 189 (.node 173 (.node 77 .leaf .leaf) .leaf) (.node 605 .leaf .leaf)) (.node 1485 (.node 1197 .leaf .leaf) (.node 9405 .leaf .leaf))) (.node 9375 (.node 847 (.node 431 (.node 223 (.node 111 (.node 63 (.node 31 (.node 15 .leaf .leaf) (.node 47 .leaf .leaf)) (.node 95 (.node 79 .leaf .leaf) .leaf)) (.node 175 (.node 143 (.node 127 .leaf .leaf) (.node 159 .leaf .leaf)) (.node 207 (.node 191 .leaf .leaf) .leaf))) (.node 335 (.node 287 (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf)) (.node 319 (.node 303 .leaf .leaf) .leaf)) (.node 383 (.node 367 (.node 351 .leaf .leaf) .leaf) (.node 415 (.node 399 .leaf .leaf) .leaf)))) (.node 639 (.node 543 (.node 495 (.node 463 (.node 447 .leaf .leaf) (.node 479 .leaf .leaf)) (.node 527 (.node 511 .leaf .leaf) .leaf)) (.node 591 (.node 575 (.node 559 .leaf .leaf) .leaf) (.node 623 (.node 607 .leaf .leaf) .leaf))) (.node 751 (.node 703 (.node 671 (.node 655 .leaf .leaf) (.node 687 .leaf .leaf)) (.node 735 (.node 719 .leaf .leaf) .leaf)) (.node 799 (.node 783 (.node 767 .leaf .leaf) .leaf) (.node 831 (.node 815 .leaf .leaf) .leaf))))) (.node 1263 (.node 1055 (.node 959 (.node 911 (.node 879 (.node 863 .leaf .leaf) (.node 895 .leaf .leaf)) (.node 943 (.node 927 .leaf .leaf) .leaf)) (.node 1007 (.node 991 (.node 975 .leaf .leaf) .leaf) (.node 1039 (.node 1023 .leaf .leaf) .leaf))) (.node 1167 (.node 1119 (.node 1087 (.node 1071 .leaf .leaf) (.node 1103 .leaf .leaf)) (.node 1151 (.node 1135 .leaf .leaf) .leaf)) (.node 1215 (.node 1199 (.node 1183 .leaf .leaf) .leaf) (.node 1247 (.node 1231 .leaf .leaf) .leaf)))) (.node 1647 (.node 1375 (.node 1327 (.node 1295 (.node 1279 .leaf .leaf) (.node 1311 .leaf .leaf)) (.node 1359 (.node 1343 .leaf .leaf) .leaf)) (.node 1503 (.node 1455 (.node 1407 .leaf .leaf) .leaf) (.node 1599 (.node 1551 .leaf .leaf) .leaf))) (.node 1983 (.node 1839 (.node 1743 (.node 1695 .leaf .leaf) (.node 1791 .leaf .leaf)) (.node 1935 (.node 1887 .leaf .leaf) .leaf)) (.node 2127 (.node 2079 (.node 2031 .leaf .leaf) .leaf) (.node 9375 (.node 2175 .leaf .leaf) .leaf)))))) .leaf .leaf) .leaf) (.node 9747 (.node 243 (.node 131 (.node 83 (.node 51 (.node 35 .leaf .leaf) .leaf) (.node 99 .leaf .leaf)) (.node 195 (.node 179 (.node 147 .leaf .leaf) .leaf) (.node 227 .leaf .leaf))) (.node 1235 (.node 1091 (.node 627 (.node 323 .leaf .leaf) .leaf) (.node 1107 .leaf .leaf)) (.node 3971 (.node 1539 .leaf .leaf) (.node 9747 .leaf .leaf)))) (.node 9633 (.node 1521 (.node 1105 (.node 1073 .leaf .leaf) (.node 1121 .leaf .leaf)) (.node 9633 (.node 1729 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
def vtRRRR : VTree := (.node 15625 (.node 1833 (.node 921 (.node 457 (.node 233 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 345 (.node 297 (.node 265 (.node 249 .leaf .leaf) (.node 281 .leaf .leaf)) (.node 329 (.node 313 .leaf .leaf) .leaf)) (.node 409 (.node 377 (.node 361 .leaf .leaf) (.node 393 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) .leaf)))) (.node 697 (.node 585 (.node 521 (.node 489 (.node 473 .leaf .leaf) (.node 505 .leaf .leaf)) (.node 553 (.node 537 .leaf .leaf) (.node 569 .leaf .leaf))) (.node 649 (.node 617 (.node 601 .leaf .leaf) (.node 633 .leaf .leaf)) (.node 681 (.node 665 .leaf .leaf) .leaf))) (.node 809 (.node 761 (.node 729 (.node 713 .leaf .leaf) (.node 745 .leaf .leaf)) (.node 793 (.node 777 .leaf .leaf) .leaf)) (.node 873 (.node 841 (.node 825 .leaf .leaf) (.node 857 .leaf .leaf)) (.node 905 (.node 889 .leaf .leaf) .leaf))))) (.node 1385 (.node 1161 (.node 1049 (.node 985 (.node 953 (.node 937 .leaf .leaf) (.node 969 .leaf .leaf)) (.node 1017 (.node 1001 .leaf .leaf) (.node 1033 .leaf .leaf))) (.node 1113 (.node 1081 (.node 1065 .leaf .leaf) (.node 1097 .leaf .leaf)) (.node 1145 (.node 1129 .leaf .leaf) .leaf))) (.node 1273 (.node 1225 (.node 1193 (.node 1177 .leaf .leaf) (.node 1209 .leaf .leaf)) (.node 1257 (.node 1241 .leaf .leaf) .leaf)) (.node 1337 (.node 1305 (.node 1289 .leaf .leaf) (.node 1321 .leaf .leaf)) (.node 1369 (.node 1353 .leaf .leaf) .leaf)))) (.node 1609 (.node 1497 (.node 1449 (.node 1417 (.node 1401 .leaf .leaf) (.node 1433 .leaf .leaf)) (.node 1481 (.node 1465 .leaf .leaf) .leaf)) (.node 1561 (.node 1529 (.node 1513 .leaf .leaf) (.node 1545 .leaf .leaf)) (.node 1593 (.node 1577 .leaf .leaf) .leaf))) (.node 1721 (.node 1673 (.node 1641 (.node 1625 .leaf .leaf) (.node 1657 .leaf .leaf)) (.node 1705 (.node 1689 .leaf .leaf) .leaf)) (.node 1785 (.node 1753 (.node 1737 .leaf .leaf) (.node 1769 .leaf .leaf)) (.node 1817 (.node 1801 .leaf .leaf) .leaf)))))) (.node 2745 (.node 2297 (.node 2073 (.node 1961 (.node 1897 (.node 1865 (.node 1849 .leaf .leaf) (.node 1881 .leaf .leaf)) (.node 1929 (.node 1913 .leaf .leaf) (.node 1945 .leaf .leaf))) (.node 2025 (.node 1993 (.node 1977 .leaf .leaf) (.node 2009 .leaf .leaf)) (.node 2057 (.node 2041 .leaf .leaf) .leaf))) (.node 2185 (.node 2137 (.node 2105 (.node 2089 .leaf .leaf) (.node 2121 .leaf .leaf)) (.node 2169 (.node 2153 .leaf .leaf) .leaf)) (.node 2249 (.node 2217 (.node 2201 .leaf .leaf) (.node 2233 .leaf .leaf)) (.node 2281 (.node 2265 .leaf .leaf) .leaf)))) (.node 2521 (.node 2409 (.node 2361 (.node 2329 (.node 2313 .leaf .leaf) (.node 2345 .leaf .leaf)) (.node 2393 (.node 2377 .leaf .leaf) .leaf)) (.node 2473 (.node 2441 (.node 2425 .leaf .leaf) (.node 2457 .leaf .leaf)) (.node 2505 (.node 2489 .leaf .leaf) .leaf))) (.node 2633 (.node 2585 (.node 2553 (.node 2537 .leaf .leaf) (.node 2569 .leaf .leaf)) (.node 2617 (.node 2601 .leaf .leaf) .leaf)) (.node 2697 (.node 2665 (.node 2649 .leaf .leaf) (.node 2681 .leaf .leaf)) (.node 2729 (.node 2713 .leaf .leaf) .leaf))))) (.node 3209 (.node 2985 (.node 2873 (.node 2809 (.node 2777 (.node 2761 .leaf .leaf) (.node 2793 .leaf .leaf)) (.node 2841 (.node 2825 .leaf .leaf) (.node 2857 .leaf .leaf))) (.node 2937 (.node 2905 (.node 2889 .leaf .leaf) (.node 2921 .leaf .leaf)) (.node 2969 (.node 2953 .leaf .leaf) .leaf))) (.node 3097 (.node 3049 (.node 3017 (.node 3001 .leaf .leaf) (.node 3033 .leaf .leaf)) (.node 3081 (.node 3065 .leaf .leaf) .leaf)) (.node 3161 (.node 3129 (.node 3113 .leaf .leaf) (.node 3145 .leaf .leaf)) (.node 3193 (.node 3177 .leaf .leaf) .leaf)))) (.node 3433 (.node 3321 (.node 3273 (.node 3241 (.node 3225 .leaf .leaf) (.node 3257 .leaf .leaf)) (.node 3305 (.node 3289 .leaf .leaf) .leaf)) (.node 3385 (.node 3353 (.node 3337 .leaf .leaf) (.node 3369 .leaf .leaf)) (.node 3417 (.node 3401 .leaf .leaf) .leaf))) (.node 3545 (.node 3497 (.node 3465 (.node 3449 .leaf .leaf) (.node 3481 .leaf .leaf)) (.node 3529 (.node 3513 .leaf .leaf) .leaf)) (.node 3609 (.node 3577 (.node 3561 .leaf .leaf) (.node 3593 .leaf .leaf)) (.node 15625 (.node 3625 .leaf .leaf) .leaf))))))) (.node 14157 (.node 1677 (.node 1581 (.node 301 .leaf .leaf) .leaf) (.node 14157 (.node 2541 .leaf .leaf) .leaf)) (.node 12555 (.node 635 (.node 219 (.node 139 (.node 107 (.node 11 .leaf .leaf) .leaf) (.node 187 (.node 155 .leaf .leaf) .leaf)) (.node 507 (.node 459 (.node 363 .leaf .leaf) .leaf) (.node 571 .leaf .leaf))) (.node 1515 (.node 891 (.node 715 (.node 651 .leaf .leaf) .leaf) (.node 1435 .leaf .leaf)) (.node 5115 (.node 2635 (.node 1755 .leaf .leaf) .leaf) (.node 12555 .leaf .leaf)))) (.node 11913 (.node 1881 (.node 1353 .leaf .leaf) (.node 11913 .leaf .leaf)) (.node 11583 (.node 1375 (.node 671 (.node 319 (.node 143 .leaf .leaf) (.node 495 .leaf .leaf)) (.node 1023 (.node 847 .leaf .leaf) (.node 1199 .leaf .leaf))) (.node 2079 (.node 1727 (.node 1551 .leaf .leaf) (.node 1903 .leaf .leaf)) (.node 4719 (.node 2431 .leaf .leaf) (.node 11583 .leaf .leaf)))) .leaf .leaf) (.node 11979 (.node 731 (.node 363 (.node 187 (.node 91 (.node 43 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 75 (.node 59 .leaf .leaf) .leaf)) (.node 139 (.node 123 (.node 107 .leaf .leaf) .leaf) (.node 171 (.node 155 .leaf .leaf) .leaf))) (.node 283 (.node 235 (.node 219 (.node 203 .leaf .leaf) .leaf) (.node 267 (.node 251 .leaf .leaf) .leaf)) (.node 331 (.node 315 (.node 299 .leaf .leaf) .leaf) (.node 347 .leaf .leaf)))) (.node 555 (.node 459 (.node 411 (.node 395 (.node 379 .leaf .leaf) .leaf) (.node 443 (.node 427 .leaf .leaf) .leaf)) (.node 507 (.node 491 (.node 475 .leaf .leaf) .leaf) (.node 539 (.node 523 .leaf .leaf) .leaf))) (.node 651 (.node 603 (.node 587 (.node 571 .leaf .leaf) .leaf) (.node 635 (.node 619 .leaf .leaf) .leaf)) (.node 699 (.node 683 (.node 667 .leaf .leaf) .leaf) (.node 715 .leaf .leaf))))) (.node 1099 (.node 923 (.node 827 (.node 779 (.node 763 (.node 747 .leaf .leaf) .leaf) (.node 811 (.node 795 .leaf .leaf) .leaf)) (.node 875 (.node 859 (.node 843 .leaf .leaf) .leaf) (.node 907 (.node 891 .leaf .leaf) .leaf))) (.node 1019 (.node 971 (.node 955 (.node 939 .leaf .leaf) .leaf) (.node 1003 (.node 987 .leaf .leaf) .leaf)) (.node 1067 (.node 1051 (.node 1035 .leaf .leaf) .leaf) (.node 1083 .leaf .leaf)))) (.node 1275 (.node 1195 (.node 1147 (.node 1131 (.node 1115 .leaf .leaf) .leaf) (.node 1179 (.node 1163 .leaf .leaf) .leaf)) (.node 1243 (.node 1227 (.node 1211 .leaf .leaf) .leaf) (.node 1259 .leaf .leaf))) (.node 1371 (.node 1323 (.node 1307 (.node 1291 .leaf .leaf) .leaf) (.node 1355 (.node 1339 .leaf .leaf) .leaf)) (.node 1419 (.node 1403 (.node 1387 .leaf .leaf) .leaf) (.node 11979 .leaf .leaf)))))) .leaf .leaf)) (.node 12825 (.node 1433 (.node 281 (.node 233 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 249 .leaf .leaf)) (.node 425 (.node 297 .leaf .leaf) (.node 825 .leaf .leaf))) (.node 1881 (.node 1577 (.node 1449 .leaf .leaf) (.node 1625 .leaf .leaf)) (.node 5225 (.node 2025 .leaf .leaf) (.node 12825 .leaf .leaf)))) (.node 12753 (.node 1521 (.node 273 (.node 177 .leaf .leaf) (.node 1425 .leaf .leaf)) (.node 12753 (.node 2289 .leaf .leaf) .leaf)) .leaf .leaf) .leaf)) (.node 14739 (.node 851 (.node 419 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 371 (.node 355 (.node 339 .leaf .leaf) .leaf) (.node 403 (.node 387 .leaf .leaf) .leaf)))) (.node 643 (.node 531 (.node 483 (.node 451 (.node 435 .leaf .leaf) (.node 467 .leaf .leaf)) (.node 515 (.node 499 .leaf .leaf) .leaf)) (.node 595 (.node 563 (.node 547 .leaf .leaf) (.node 579 .leaf .leaf)) (.node 627 (.node 611 .leaf .leaf) .leaf))) (.node 755 (.node 707 (.node 675 (.node 659 .leaf .leaf) (.node 691 .leaf .leaf)) (.node 739 (.node 723 .leaf .leaf) .leaf)) (.node 803 (.node 787 (.node 771 .leaf .leaf) .leaf) (.node 835 (.node 819 .leaf .leaf) .leaf))))) (.node 1283 (.node 1075 (.node 963 (.node 915 (.node 883 (.node 867 .leaf .leaf) (.node 899 .leaf .leaf)) (.node 947 (.node 931 .leaf .leaf) .leaf)) (.node 1027 (.node 995 (.node 979 .leaf .leaf) (.node 1011 .leaf .leaf)) (.node 1059 (.node 1043 .leaf .leaf) .leaf))) (.node 1187 (.node 1139 (.node 1107 (.node 1091 .leaf .leaf) (.node 1123 .leaf .leaf)) (.node 1171 (.node 1155 .leaf .leaf) .leaf)) (.node 1235 (.node 1219 (.node 1203 .leaf .leaf) .leaf) (.node 1267 (.node 1251 .leaf .leaf) .leaf)))) (.node 1507 (.node 1395 (.node 1347 (.node 1315 (.node 1299 .leaf .leaf) (.node 1331 .leaf .leaf)) (.node 1379 (.node 1363 .leaf .leaf) .leaf)) (.node 1459 (.node 1427 (.node 1411 .leaf .leaf) (.node 1443 .leaf .leaf)) (.node 1491 (.node 1475 .leaf .leaf) .leaf))) (.node 1619 (.node 1571 (.node 1539 (.node 1523 .leaf .leaf) (.node 1555 .leaf .leaf)) (.node 1603 (.node 1587 .leaf .leaf) .leaf)) (.node 1667 (.node 1651 (.node 1635 .leaf .leaf) .leaf) (.node 14739 (.node 1683 .leaf .leaf) .leaf)))))) (.node 14625 (.node 417 (.node 241 (.node 145 (.node 65 (.node 49 (.node 33 .leaf .leaf) .leaf) (.node 129 (.node 113 .leaf .leaf) .leaf)) (.node 193 (.node 177 (.node 161 .leaf .leaf) .leaf) (.node 225 (.node 209 .leaf .leaf) .leaf))) (.node 337 (.node 289 (.node 273 (.node 257 .leaf .leaf) .leaf) (.node 321 (.node 305 .leaf .leaf) .leaf)) (.node 385 (.node 369 (.node 353 .leaf .leaf) .leaf) (.node 401 .leaf .leaf)))) (.node 1521 (.node 513 (.node 465 (.node 449 (.node 433 .leaf .leaf) .leaf) (.node 497 (.node 481 .leaf .leaf) .leaf)) (.node 897 (.node 689 (.node 609 .leaf .leaf) .leaf) (.node 1313 (.node 1105 .leaf .leaf) .leaf))) (.node 1937 (.node 1665 (.node 1649 (.node 1633 .leaf .leaf) .leaf) (.node 1761 (.node 1729 .leaf .leaf) .leaf)) (.node 3393 (.node 2625 (.node 2145 .leaf .leaf) .leaf) (.node 14625 .leaf .leaf))))) (.node 14175 (.node 751 (.node 399 (.node 287 (.node 223 (.node 175 (.node 63 .leaf .leaf) (.node 207 .leaf .leaf)) (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf))) (.node 351 (.node 319 (.node 303 .leaf .leaf) (.node 335 .leaf .leaf)) (.node 383 (.node 367 .leaf .leaf) .leaf))) (.node 623 (.node 463 (.node 431 (.node 415 .leaf .leaf) (.node 447 .leaf .leaf)) (.node 495 (.node 479 .leaf .leaf) (.node 511 .leaf .leaf))) (.node 703 (.node 671 (.node 655 .leaf .leaf) (.node 687 .leaf .leaf)) (.node 735 (.node 719 .leaf .leaf) .leaf)))) (.node 1583 (.node 975 (.node 815 (.node 783 (.node 767 .leaf .leaf) (.node 799 .leaf .leaf)) (.node 847 (.node 831 .leaf .leaf) (.node 959 .leaf .leaf))) (.node 1375 (.node 1183 (.node 1071 .leaf .leaf) (.node 1295 .leaf .leaf)) (.node 1519 (.node 1407 .leaf .leaf) .leaf))) (.node 1967 (.node 1647 (.node 1615 (.node 1599 .leaf .leaf) (.node 1631 .leaf .leaf)) (.node 1775 (.node 1743 .leaf .leaf) (.node 1855 .leaf .leaf))) (.node 3375 (.node 2175 (.node 2079 .leaf .leaf) (.node 2975 .leaf .leaf)) (.node 14175 (.node 5775 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf) (.node 15309 (.node 2029 (.node 1021 (.node 509 (.node 253 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 221 (.node 205 .leaf .leaf) (.node 237 .leaf .leaf)))) (.node 381 (.node 317 (.node 285 (.node 269 .leaf .leaf) (.node 301 .leaf .leaf)) (.node 349 (.node 333 .leaf .leaf) (.node 365 .leaf .leaf))) (.node 445 (.node 413 (.node 397 .leaf .leaf) (.node 429 .leaf .leaf)) (.node 477 (.node 461 .leaf .leaf) (.node 493 .leaf .leaf))))) (.node 765 (.node 637 (.node 573 (.node 541 (.node 525 .leaf .leaf) (.node 557 .leaf .leaf)) (.node 605 (.node 589 .leaf .leaf) (.node 621 .leaf .leaf))) (.node 701 (.node 669 (.node 653 .leaf .leaf) (.node 685 .leaf .leaf)) (.node 733 (.node 717 .leaf .leaf) (.node 749 .leaf .leaf)))) (.node 893 (.node 829 (.node 797 (.node 781 .leaf .leaf) (.node 813 .leaf .leaf)) (.node 861 (.node 845 .leaf .leaf) (.node 877 .leaf .leaf))) (.node 957 (.node 925 (.node 909 .leaf .leaf) (.node 941 .leaf .leaf)) (.node 989 (.node 973 .leaf .leaf) (.node 1005 .leaf .leaf)))))) (.node 1533 (.node 1277 (.node 1149 (.node 1085 (.node 1053 (.node 1037 .leaf .leaf) (.node 1069 .leaf .leaf)) (.node 1117 (.node 1101 .leaf .leaf) (.node 1133 .leaf .leaf))) (.node 1213 (.node 1181 (.node 1165 .leaf .leaf) (.node 1197 .leaf .leaf)) (.node 1245 (.node 1229 .leaf .leaf) (.node 1261 .leaf .leaf)))) (.node 1405 (.node 1341 (.node 1309 (.node 1293 .leaf .leaf) (.node 1325 .leaf .leaf)) (.node 1373 (.node 1357 .leaf .leaf) (.node 1389 .leaf .leaf))) (.node 1469 (.node 1437 (.node 1421 .leaf .leaf) (.node 1453 .leaf .leaf)) (.node 1501 (.node 1485 .leaf .leaf) (.node 1517 .leaf .leaf))))) (.node 1789 (.node 1661 (.node 1597 (.node 1565 (.node 1549 .leaf .leaf) (.node 1581 .leaf .leaf)) (.node 1629 (.node 1613 .leaf .leaf) (.node 1645 .leaf .leaf))) (.node 1725 (.node 1693 (.node 1677 .leaf .leaf) (.node 1709 .leaf .leaf)) (.node 1757 (.node 1741 .leaf .leaf) (.node 1773 .leaf .leaf)))) (.node 1917 (.node 1853 (.node 1821 (.node 1805 .leaf .leaf) (.node 1837 .leaf .leaf)) (.node 1885 (.node 1869 .leaf .leaf) (.node 1901 .leaf .leaf))) (.node 1981 (.node 1949 (.node 1933 .leaf .leaf) (.node 1965 .leaf .leaf)) (.node 2013 (.node 1997 .leaf .leaf) .leaf)))))) (.node 3053 (.node 2541 (.node 2285 (.node 2157 (.node 2093 (.node 2061 (.node 2045 .leaf .leaf) (.node 2077 .leaf .leaf)) (.node 2125 (.node 2109 .leaf .leaf) (.node 2141 .leaf .leaf))) (.node 2221 (.node 2189 (.node 2173 .leaf .leaf) (.node 2205 .leaf .leaf)) (.node 2253 (.node 2237 .leaf .leaf) (.node 2269 .leaf .leaf)))) (.node 2413 (.node 2349 (.node 2317 (.node 2301 .leaf .leaf) (.node 2333 .leaf .leaf)) (.node 2381 (.node 2365 .leaf .leaf) (.node 2397 .leaf .leaf))) (.node 2477 (.node 2445 (.node 2429 .leaf .leaf) (.node 2461 .leaf .leaf)) (.node 2509 (.node 2493 .leaf .leaf) (.node 2525 .leaf .leaf))))) (.node 2797 (.node 2669 (.node 2605 (.node 2573 (.node 2557 .leaf .leaf) (.node 2589 .leaf .leaf)) (.node 2637 (.node 2621 .leaf .leaf) (.node 2653 .leaf .leaf))) (.node 2733 (.node 2701 (.node 2685 .leaf .leaf) (.node 2717 .leaf .leaf)) (.node 2765 (.node 2749 .leaf .leaf) (.node 2781 .leaf .leaf)))) (.node 2925 (.node 2861 (.node 2829 (.node 2813 .leaf .leaf) (.node 2845 .leaf .leaf)) (.node 2893 (.node 2877 .leaf .leaf) (.node 2909 .leaf .leaf))) (.node 2989 (.node 2957 (.node 2941 .leaf .leaf) (.node 2973 .leaf .leaf)) (.node 3021 (.node 3005 .leaf .leaf) (.node 3037 .leaf .leaf)))))) (.node 3565 (.node 3309 (.node 3181 (.node 3117 (.node 3085 (.node 3069 .leaf .leaf) (.node 3101 .leaf .leaf)) (.node 3149 (.node 3133 .leaf .leaf) (.node 3165 .leaf .leaf))) (.node 3245 (.node 3213 (.node 3197 .leaf .leaf) (.node 3229 .leaf .leaf)) (.node 3277 (.node 3261 .leaf .leaf) (.node 3293 .leaf .leaf)))) (.node 3437 (.node 3373 (.node 3341 (.node 3325 .leaf .leaf) (.node 3357 .leaf .leaf)) (.node 3405 (.node 3389 .leaf .leaf) (.node 3421 .leaf .leaf))) (.node 3501 (.node 3469 (.node 3453 .leaf .leaf) (.node 3485 .leaf .leaf)) (.node 3533 (.node 3517 .leaf .leaf) (.node 3549 .leaf .leaf))))) (.node 4781 (.node 3885 (.node 3629 (.node 3597 (.node 3581 .leaf .leaf) (.node 3613 .leaf .leaf)) (.node 3661 (.node 3645 .leaf .leaf) (.node 3773 .leaf .leaf))) (.node 4333 (.node 4109 (.node 3997 .leaf .leaf) (.node 4221 .leaf .leaf)) (.node 4557 (.node 4445 .leaf .leaf) (.node 4669 .leaf .leaf)))) (.node 5677 (.node 5229 (.node 5005 (.node 4893 .leaf .leaf) (.node 5117 .leaf .leaf)) (.node 5453 (.node 5341 .leaf .leaf) (.node 5565 .leaf .leaf))) (.node 6125 (.node 5901 (.node 5789 .leaf .leaf) (.node 6013 .leaf .leaf)) (.node 15309 (.node 6237 .leaf .leaf) .leaf))))))) (.node 15015 (.node 1815 (.node 455 (.node 343 (.node 231 .leaf .leaf) .leaf) (.node 1687 .leaf .leaf)) (.node 3575 (.node 2695 (.node 1911 .leaf .leaf) .leaf) (.node 15015 .leaf .leaf))) .leaf .leaf) .leaf))) (.node 25515 (.node 3115 (.node 1563 (.node 779 (.node 395 (.node 203 (.node 107 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) .leaf)) (.node 155 (.node 139 (.node 123 .leaf .leaf) .leaf) (.node 187 (.node 171 .leaf .leaf) .leaf))) (.node 299 (.node 251 (.node 235 (.node 219 .leaf .leaf) .leaf) (.node 283 (.node 267 .leaf .leaf) .leaf)) (.node 347 (.node 331 (.node 315 .leaf .leaf) .leaf) (.node 379 (.node 363 .leaf .leaf) .leaf)))) (.node 587 (.node 491 (.node 443 (.node 427 (.node 411 .leaf .leaf) .leaf) (.node 475 (.node 459 .leaf .leaf) .leaf)) (.node 539 (.node 523 (.node 507 .leaf .leaf) .leaf) (.node 571 (.node 555 .leaf .leaf) .leaf))) (.node 683 (.node 635 (.node 619 (.node 603 .leaf .leaf) .leaf) (.node 667 (.node 651 .leaf .leaf) .leaf)) (.node 731 (.node 715 (.node 699 .leaf .leaf) .leaf) (.node 763 (.node 747 .leaf .leaf) .leaf))))) (.node 1179 (.node 987 (.node 891 (.node 843 (.node 811 (.node 795 .leaf .leaf) (.node 827 .leaf .leaf)) (.node 875 (.node 859 .leaf .leaf) .leaf)) (.node 939 (.node 923 (.node 907 .leaf .leaf) .leaf) (.node 971 (.node 955 .leaf .leaf) .leaf))) (.node 1083 (.node 1035 (.node 1019 (.node 1003 .leaf .leaf) .leaf) (.node 1067 (.node 1051 .leaf .leaf) .leaf)) (.node 1131 (.node 1115 (.node 1099 .leaf .leaf) .leaf) (.node 1163 (.node 1147 .leaf .leaf) .leaf)))) (.node 1371 (.node 1275 (.node 1227 (.node 1211 (.node 1195 .leaf .leaf) .leaf) (.node 1259 (.node 1243 .leaf .leaf) .leaf)) (.node 1323 (.node 1307 (.node 1291 .leaf .leaf) .leaf) (.node 1355 (.node 1339 .leaf .leaf) .leaf))) (.node 1467 (.node 1419 (.node 1403 (.node 1387 .leaf .leaf) .leaf) (.node 1451 (.node 1435 .leaf .leaf) .leaf)) (.node 1515 (.node 1499 (.node 1483 .leaf .leaf) .leaf) (.node 1547 (.node 1531 .leaf .leaf) .leaf)))))) (.node 2347 (.node 1963 (.node 1771 (.node 1675 (.node 1627 (.node 1595 (.node 1579 .leaf .leaf) (.node 1611 .leaf .leaf)) (.node 1659 (.node 1643 .leaf .leaf) .leaf)) (.node 1723 (.node 1707 (.node 1691 .leaf .leaf) .leaf) (.node 1755 (.node 1739 .leaf .leaf) .leaf))) (.node 1867 (.node 1819 (.node 1803 (.node 1787 .leaf .leaf) .leaf) (.node 1851 (.node 1835 .leaf .leaf) .leaf)) (.node 1915 (.node 1899 (.node 1883 .leaf .leaf) .leaf) (.node 1947 (.node 1931 .leaf .leaf) .leaf)))) (.node 2155 (.node 2059 (.node 2011 (.node 1995 (.node 1979 .leaf .leaf) .leaf) (.node 2043 (.node 2027 .leaf .leaf) .leaf)) (.node 2107 (.node 2091 (.node 2075 .leaf .leaf) .leaf) (.node 2139 (.node 2123 .leaf .leaf) .leaf))) (.node 2251 (.node 2203 (.node 2187 (.node 2171 .leaf .leaf) .leaf) (.node 2235 (.node 2219 .leaf .leaf) .leaf)) (.node 2299 (.node 2283 (.node 2267 .leaf .leaf) .leaf) (.node 2331 (.node 2315 .leaf .leaf) .leaf))))) (.node 2731 (.node 2539 (.node 2443 (.node 2395 (.node 2379 (.node 2363 .leaf .leaf) .leaf) (.node 2427 (.node 2411 .leaf .leaf) .leaf)) (.node 2491 (.node 2475 (.node 2459 .leaf .leaf) .leaf) (.node 2523 (.node 2507 .leaf .leaf) .leaf))) (.node 2635 (.node 2587 (.node 2571 (.node 2555 .leaf .leaf) .leaf) (.node 2619 (.node 2603 .leaf .leaf) .leaf)) (.node 2683 (.node 2667 (.node 2651 .leaf .leaf) .leaf) (.node 2715 (.node 2699 .leaf .leaf) .leaf)))) (.node 2923 (.node 2827 (.node 2779 (.node 2763 (.node 2747 .leaf .leaf) .leaf) (.node 2811 (.node 2795 .leaf .leaf) .leaf)) (.node 2875 (.node 2859 (.node 2843 .leaf .leaf) .leaf) (.node 2907 (.node 2891 .leaf .leaf) .leaf))) (.node 3019 (.node 2971 (.node 2955 (.node 2939 .leaf .leaf) .leaf) (.node 3003 (.node 2987 .leaf .leaf) .leaf)) (.node 3067 (.node 3051 (.node 3035 .leaf .leaf) .leaf) (.node 3099 (.node 3083 .leaf .leaf) .leaf))))))) (.node 4683 (.node 3899 (.node 3515 (.node 3323 (.node 3227 (.node 3179 (.node 3147 (.node 3131 .leaf .leaf) (.node 3163 .leaf .leaf)) (.node 3211 (.node 3195 .leaf .leaf) .leaf)) (.node 3275 (.node 3259 (.node 3243 .leaf .leaf) .leaf) (.node 3307 (.node 3291 .leaf .leaf) .leaf))) (.node 3419 (.node 3371 (.node 3355 (.node 3339 .leaf .leaf) .leaf) (.node 3403 (.node 3387 .leaf .leaf) .leaf)) (.node 3467 (.node 3451 (.node 3435 .leaf .leaf) .leaf) (.node 3499 (.node 3483 .leaf .leaf) .leaf)))) (.node 3707 (.node 3611 (.node 3563 (.node 3547 (.node 3531 .leaf .leaf) .leaf) (.node 3595 (.node 3579 .leaf .leaf) .leaf)) (.node 3659 (.node 3643 (.node 3627 .leaf .leaf) .leaf) (.node 3691 (.node 3675 .leaf .leaf) .leaf))) (.node 3803 (.node 3755 (.node 3739 (.node 3723 .leaf .leaf) .leaf) (.node 3787 (.node 3771 .leaf .leaf) .leaf)) (.node 3851 (.node 3835 (.node 3819 .leaf .leaf) .leaf) (.node 3883 (.node 3867 .leaf .leaf) .leaf))))) (.node 4299 (.node 4107 (.node 4011 (.node 3963 (.node 3931 (.node 3915 .leaf .leaf) (.node 3947 .leaf .leaf)) (.node 3995 (.node 3979 .leaf .leaf) .leaf)) (.node 4059 (.node 4043 (.node 4027 .leaf .leaf) .leaf) (.node 4091 (.node 4075 .leaf .leaf) .leaf))) (.node 4203 (.node 4155 (.node 4139 (.node 4123 .leaf .leaf) .leaf) (.node 4187 (.node 4171 .leaf .leaf) .leaf)) (.node 4251 (.node 4235 (.node 4219 .leaf .leaf) .leaf) (.node 4283 (.node 4267 .leaf .leaf) .leaf)))) (.node 4491 (.node 4395 (.node 4347 (.node 4331 (.node 4315 .leaf .leaf) .leaf) (.node 4379 (.node 4363 .leaf .leaf) .leaf)) (.node 4443 (.node 4427 (.node 4411 .leaf .leaf) .leaf) (.node 4475 (.node 4459 .leaf .leaf) .leaf))) (.node 4587 (.node 4539 (.node 4523 (.node 4507 .leaf .leaf) .leaf) (.node 4571 (.node 4555 .leaf .leaf) .leaf)) (.node 4635 (.node 4619 (.node 4603 .leaf .leaf) .leaf) (.node 4667 (.node 4651 .leaf .leaf) .leaf)))))) (.node 5467 (.node 5083 (.node 4891 (.node 4795 (.node 4747 (.node 4715 (.node 4699 .leaf .leaf) (.node 4731 .leaf .leaf)) (.node 4779 (.node 4763 .leaf .leaf) .leaf)) (.node 4843 (.node 4827 (.node 4811 .leaf .leaf) .leaf) (.node 4875 (.node 4859 .leaf .leaf) .leaf))) (.node 4987 (.node 4939 (.node 4923 (.node 4907 .leaf .leaf) .leaf) (.node 4971 (.node 4955 .leaf .leaf) .leaf)) (.node 5035 (.node 5019 (.node 5003 .leaf .leaf) .leaf) (.node 5067 (.node 5051 .leaf .leaf) .leaf)))) (.node 5275 (.node 5179 (.node 5131 (.node 5115 (.node 5099 .leaf .leaf) .leaf) (.node 5163 (.node 5147 .leaf .leaf) .leaf)) (.node 5227 (.node 5211 (.node 5195 .leaf .leaf) .leaf) (.node 5259 (.node 5243 .leaf .leaf) .leaf))) (.node 5371 (.node 5323 (.node 5307 (.node 5291 .leaf .leaf) .leaf) (.node 5355 (.node 5339 .leaf .leaf) .leaf)) (.node 5419 (.node 5403 (.node 5387 .leaf .leaf) .leaf) (.node 5451 (.node 5435 .leaf .leaf) .leaf))))) (.node 5851 (.node 5659 (.node 5563 (.node 5515 (.node 5499 (.node 5483 .leaf .leaf) .leaf) (.node 5547 (.node 5531 .leaf .leaf) .leaf)) (.node 5611 (.node 5595 (.node 5579 .leaf .leaf) .leaf) (.node 5643 (.node 5627 .leaf .leaf) .leaf))) (.node 5755 (.node 5707 (.node 5691 (.node 5675 .leaf .leaf) .leaf) (.node 5739 (.node 5723 .leaf .leaf) .leaf)) (.node 5803 (.node 5787 (.node 5771 .leaf .leaf) .leaf) (.node 5835 (.node 5819 .leaf .leaf) .leaf)))) (.node 6043 (.node 5947 (.node 5899 (.node 5883 (.node 5867 .leaf .leaf) .leaf) (.node 5931 (.node 5915 .leaf .leaf) .leaf)) (.node 5995 (.node 5979 (.node 5963 .leaf .leaf) .leaf) (.node 6027 (.node 6011 .leaf .leaf) .leaf))) (.node 8155 (.node 6475 (.node 6075 (.node 6059 .leaf .leaf) .leaf) (.node 7595 (.node 7035 .leaf .leaf) .leaf)) (.node 9835 (.node 9275 (.node 8715 .leaf .leaf) .leaf) (.node 25515 (.node 10395 .leaf .leaf) .leaf)))))))) (.node 22275 (.node 979 (.node 403 (.node 259 (.node 99 (.node 51 (.node 35 .leaf .leaf) .leaf) (.node 211 (.node 147 .leaf .leaf) .leaf)) (.node 355 (.node 307 (.node 275 .leaf .leaf) .leaf) (.node 387 .leaf .leaf))) (.node 595 (.node 483 (.node 451 (.node 435 .leaf .leaf) .leaf) (.node 579 (.node 531 .leaf .leaf) .leaf)) (.node 915 (.node 803 (.node 627 .leaf .leaf) .leaf) (.node 963 .leaf .leaf)))) (.node 2211 (.node 1507 (.node 1107 (.node 1059 (.node 1011 .leaf .leaf) .leaf) (.node 1331 (.node 1155 .leaf .leaf) .leaf)) (.node 1859 (.node 1683 (.node 1635 .leaf .leaf) .leaf) (.node 2035 .leaf .leaf))) (.node 3091 (.node 2739 (.node 2563 (.node 2387 .leaf .leaf) .leaf) (.node 2915 (.node 2835 .leaf .leaf) .leaf)) (.node 9075 (.node 4675 (.node 3267 .leaf .leaf) .leaf) (.node 22275 .leaf .leaf))))) (.node 20625 (.node 897 (.node 273 (.node 161 (.node 113 (.node 49 (.node 33 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 145 (.node 129 .leaf .leaf) .leaf)) (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf))) (.node 465 (.node 369 (.node 321 (.node 289 .leaf .leaf) (.node 337 .leaf .leaf)) (.node 417 (.node 385 .leaf .leaf) .leaf)) (.node 609 (.node 561 (.node 513 .leaf .leaf) .leaf) (.node 849 (.node 737 .leaf .leaf) .leaf)))) (.node 2145 (.node 1185 (.node 1041 (.node 945 (.node 913 .leaf .leaf) (.node 993 .leaf .leaf)) (.node 1137 (.node 1089 .leaf .leaf) .leaf)) (.node 1617 (.node 1441 (.node 1265 .leaf .leaf) .leaf) (.node 1969 (.node 1793 .leaf .leaf) .leaf))) (.node 3025 (.node 2625 (.node 2497 (.node 2321 .leaf .leaf) .leaf) (.node 2849 (.node 2673 .leaf .leaf) .leaf)) (.node 4257 (.node 3729 (.node 3201 .leaf .leaf) .leaf) (.node 20625 (.node 4785 .leaf .leaf) .leaf))))) (.node 20577 (.node 1633 (.node 817 (.node 401 (.node 193 (.node 97 (.node 49 (.node 17 (.node 1 .leaf .leaf) (.node 33 .leaf .leaf)) (.node 81 (.node 65 .leaf .leaf) .leaf)) (.node 145 (.node 129 (.node 113 .leaf .leaf) .leaf) (.node 177 (.node 161 .leaf .leaf) .leaf))) (.node 305 (.node 257 (.node 225 (.node 209 .leaf .leaf) (.node 241 .leaf .leaf)) (.node 289 (.node 273 .leaf .leaf) .leaf)) (.node 353 (.node 337 (.node 321 .leaf .leaf) .leaf) (.node 385 (.node 369 .leaf .leaf) .leaf)))) (.node 609 (.node 513 (.node 465 (.node 433 (.node 417 .leaf .leaf) (.node 449 .leaf .leaf)) (.node 497 (.node 481 .leaf .leaf) .leaf)) (.node 561 (.node 545 (.node 529 .leaf .leaf) .leaf) (.node 593 (.node 577 .leaf .leaf) .leaf))) (.node 721 (.node 673 (.node 641 (.node 625 .leaf .leaf) (.node 657 .leaf .leaf)) (.node 705 (.node 689 .leaf .leaf) .leaf)) (.node 769 (.node 753 (.node 737 .leaf .leaf) .leaf) (.node 801 (.node 785 .leaf .leaf) .leaf))))) (.node 1233 (.node 1025 (.node 929 (.node 881 (.node 849 (.node 833 .leaf .leaf) (.node 865 .leaf .leaf)) (.node 913 (.node 897 .leaf .leaf) .leaf)) (.node 977 (.node 961 (.node 945 .leaf .leaf) .leaf) (.node 1009 (.node 993 .leaf .leaf) .leaf))) (.node 1137 (.node 1089 (.node 1057 (.node 1041 .leaf .leaf) (.node 1073 .leaf .leaf)) (.node 1121 (.node 1105 .leaf .leaf) .leaf)) (.node 1185 (.node 1169 (.node 1153 .leaf .leaf) .leaf) (.node 1217 (.node 1201 .leaf .leaf) .leaf)))) (.node 1441 (.node 1345 (.node 1297 (.node 1265 (.node 1249 .leaf .leaf) (.node 1281 .leaf .leaf)) (.node 1329 (.node 1313 .leaf .leaf) .leaf)) (.node 1393 (.node 1377 (.node 1361 .leaf .leaf) .leaf) (.node 1425 (.node 1409 .leaf .leaf) .leaf))) (.node 1537 (.node 1489 (.node 1473 (.node 1457 .leaf .leaf) .leaf) (.node 1521 (.node 1505 .leaf .leaf) .leaf)) (.node 1585 (.node 1569 (.node 1553 .leaf .leaf) .leaf) (.node 1617 (.node 1601 .leaf .leaf) .leaf)))))) (.node 2465 (.node 2049 (.node 1841 (.node 1745 (.node 1697 (.node 1665 (.node 1649 .leaf .leaf) (.node 1681 .leaf .leaf)) (.node 1729 (.node 1713 .leaf .leaf) .leaf)) (.node 1793 (.node 1777 (.node 1761 .leaf .leaf) .leaf) (.node 1825 (.node 1809 .leaf .leaf) .leaf))) (.node 1953 (.node 1905 (.node 1873 (.node 1857 .leaf .leaf) (.node 1889 .leaf .leaf)) (.node 1937 (.node 1921 .leaf .leaf) .leaf)) (.node 2001 (.node 1985 (.node 1969 .leaf .leaf) .leaf) (.node 2033 (.node 2017 .leaf .leaf) .leaf)))) (.node 2257 (.node 2161 (.node 2113 (.node 2081 (.node 2065 .leaf .leaf) (.node 2097 .leaf .leaf)) (.node 2145 (.node 2129 .leaf .leaf) .leaf)) (.node 2209 (.node 2193 (.node 2177 .leaf .leaf) .leaf) (.node 2241 (.node 2225 .leaf .leaf) .leaf))) (.node 2369 (.node 2321 (.node 2289 (.node 2273 .leaf .leaf) (.node 2305 .leaf .leaf)) (.node 2353 (.node 2337 .leaf .leaf) .leaf)) (.node 2417 (.node 2401 (.node 2385 .leaf .leaf) .leaf) (.node 2449 (.node 2433 .leaf .leaf) .leaf))))) (.node 2881 (.node 2673 (.node 2577 (.node 2529 (.node 2497 (.node 2481 .leaf .leaf) (.node 2513 .leaf .leaf)) (.node 2561 (.node 2545 .leaf .leaf) .leaf)) (.node 2625 (.node 2609 (.node 2593 .leaf .leaf) .leaf) (.node 2657 (.node 2641 .leaf .leaf) .leaf))) (.node 2785 (.node 2737 (.node 2705 (.node 2689 .leaf .leaf) (.node 2721 .leaf .leaf)) (.node 2769 (.node 2753 .leaf .leaf) .leaf)) (.node 2833 (.node 2817 (.node 2801 .leaf .leaf) .leaf) (.node 2865 (.node 2849 .leaf .leaf) .leaf)))) (.node 3089 (.node 2993 (.node 2945 (.node 2913 (.node 2897 .leaf .leaf) (.node 2929 .leaf .leaf)) (.node 2977 (.node 2961 .leaf .leaf) .leaf)) (.node 3041 (.node 3025 (.node 3009 .leaf .leaf) .leaf) (.node 3073 (.node 3057 .leaf .leaf) .leaf))) (.node 3185 (.node 3137 (.node 3121 (.node 3105 .leaf .leaf) .leaf) (.node 3169 (.node 3153 .leaf .leaf) .leaf)) (.node 3233 (.node 3217 (.node 3201 .leaf .leaf) .leaf) (.node 20577 (.node 3249 .leaf .leaf) .leaf))))))) .leaf .leaf) (.node 21609 (.node 2585 (.node 1289 (.node 649 (.node 329 (.node 169 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 153 .leaf .leaf))) (.node 249 (.node 217 (.node 201 (.node 185 .leaf .leaf) .leaf) (.node 233 .leaf .leaf)) (.node 297 (.node 281 (.node 265 .leaf .leaf) .leaf) (.node 313 .leaf .leaf)))) (.node 489 (.node 409 (.node 377 (.node 361 (.node 345 .leaf .leaf) .leaf) (.node 393 .leaf .leaf)) (.node 457 (.node 441 (.node 425 .leaf .leaf) .leaf) (.node 473 .leaf .leaf))) (.node 569 (.node 537 (.node 521 (.node 505 .leaf .leaf) .leaf) (.node 553 .leaf .leaf)) (.node 617 (.node 601 (.node 585 .leaf .leaf) .leaf) (.node 633 .leaf .leaf))))) (.node 969 (.node 809 (.node 729 (.node 697 (.node 681 (.node 665 .leaf .leaf) .leaf) (.node 713 .leaf .leaf)) (.node 777 (.node 761 (.node 745 .leaf .leaf) .leaf) (.node 793 .leaf .leaf))) (.node 889 (.node 857 (.node 841 (.node 825 .leaf .leaf) .leaf) (.node 873 .leaf .leaf)) (.node 937 (.node 921 (.node 905 .leaf .leaf) .leaf) (.node 953 .leaf .leaf)))) (.node 1129 (.node 1049 (.node 1017 (.node 1001 (.node 985 .leaf .leaf) .leaf) (.node 1033 .leaf .leaf)) (.node 1097 (.node 1081 (.node 1065 .leaf .leaf) .leaf) (.node 1113 .leaf .leaf))) (.node 1209 (.node 1177 (.node 1161 (.node 1145 .leaf .leaf) .leaf) (.node 1193 .leaf .leaf)) (.node 1257 (.node 1241 (.node 1225 .leaf .leaf) .leaf) (.node 1273 .leaf .leaf)))))) (.node 1945 (.node 1625 (.node 1465 (.node 1385 (.node 1337 (.node 1321 (.node 1305 .leaf .leaf) .leaf) (.node 1369 (.node 1353 .leaf .leaf) .leaf)) (.node 1433 (.node 1417 (.node 1401 .leaf .leaf) .leaf) (.node 1449 .leaf .leaf))) (.node 1545 (.node 1513 (.node 1497 (.node 1481 .leaf .leaf) .leaf) (.node 1529 .leaf .leaf)) (.node 1593 (.node 1577 (.node 1561 .leaf .leaf) .leaf) (.node 1609 .leaf .leaf)))) (.node 1785 (.node 1705 (.node 1673 (.node 1657 (.node 1641 .leaf .leaf) .leaf) (.node 1689 .leaf .leaf)) (.node 1753 (.node 1737 (.node 1721 .leaf .leaf) .leaf) (.node 1769 .leaf .leaf))) (.node 1865 (.node 1833 (.node 1817 (.node 1801 .leaf .leaf) .leaf) (.node 1849 .leaf .leaf)) (.node 1913 (.node 1897 (.node 1881 .leaf .leaf) .leaf) (.node 1929 .leaf .leaf))))) (.node 2265 (.node 2105 (.node 2025 (.node 1993 (.node 1977 (.node 1961 .leaf .leaf) .leaf) (.node 2009 .leaf .leaf)) (.node 2073 (.node 2057 (.node 2041 .leaf .leaf) .leaf) (.node 2089 .leaf .leaf))) (.node 2185 (.node 2153 (.node 2137 (.node 2121 .leaf .leaf) .leaf) (.node 2169 .leaf .leaf)) (.node 2233 (.node 2217 (.node 2201 .leaf .leaf) .leaf) (.node 2249 .leaf .leaf)))) (.node 2425 (.node 2345 (.node 2313 (.node 2297 (.node 2281 .leaf .leaf) .leaf) (.node 2329 .leaf .leaf)) (.node 2393 (.node 2377 (.node 2361 .leaf .leaf) .leaf) (.node 2409 .leaf .leaf))) (.node 2505 (.node 2473 (.node 2457 (.node 2441 .leaf .leaf) .leaf) (.node 2489 .leaf .leaf)) (.node 2553 (.node 2537 (.node 2521 .leaf .leaf) .leaf) (.node 2569 .leaf .leaf))))))) (.node 3881 (.node 3241 (.node 2921 (.node 2761 (.node 2681 (.node 2633 (.node 2617 (.node 2601 .leaf .leaf) .leaf) (.node 2665 (.node 2649 .leaf .leaf) .leaf)) (.node 2729 (.node 2713 (.node 2697 .leaf .leaf) .leaf) (.node 2745 .leaf .leaf))) (.node 2841 (.node 2809 (.node 2793 (.node 2777 .leaf .leaf) .leaf) (.node 2825 .leaf .leaf)) (.node 2889 (.node 2873 (.node 2857 .leaf .leaf) .leaf) (.node 2905 .leaf .leaf)))) (.node 3081 (.node 3001 (.node 2969 (.node 2953 (.node 2937 .leaf .leaf) .leaf) (.node 2985 .leaf .leaf)) (.node 3049 (.node 3033 (.node 3017 .leaf .leaf) .leaf) (.node 3065 .leaf .leaf))) (.node 3161 (.node 3129 (.node 3113 (.node 3097 .leaf .leaf) .leaf) (.node 3145 .leaf .leaf)) (.node 3209 (.node 3193 (.node 3177 .leaf .leaf) .leaf) (.node 3225 .leaf .leaf))))) (.node 3561 (.node 3401 (.node 3321 (.node 3289 (.node 3273 (.node 3257 .leaf .leaf) .leaf) (.node 3305 .leaf .leaf)) (.node 3369 (.node 3353 (.node 3337 .leaf .leaf) .leaf) (.node 3385 .leaf .leaf))) (.node 3481 (.node 3449 (.node 3433 (.node 3417 .leaf .leaf) .leaf) (.node 3465 .leaf .leaf)) (.node 3529 (.node 3513 (.node 3497 .leaf .leaf) .leaf) (.node 3545 .leaf .leaf)))) (.node 3721 (.node 3641 (.node 3609 (.node 3593 (.node 3577 .leaf .leaf) .leaf) (.node 3625 .leaf .leaf)) (.node 3689 (.node 3673 (.node 3657 .leaf .leaf) .leaf) (.node 3705 .leaf .leaf))) (.node 3801 (.node 3769 (.node 3753 (.node 3737 .leaf .leaf) .leaf) (.node 3785 .leaf .leaf)) (.node 3849 (.node 3833 (.node 3817 .leaf .leaf) .leaf) (.node 3865 .leaf .leaf)))))) (.node 4537 (.node 4217 (.node 4057 (.node 3977 (.node 3929 (.node 3913 (.node 3897 .leaf .leaf) .leaf) (.node 3961 (.node 3945 .leaf .leaf) .leaf)) (.node 4025 (.node 4009 (.node 3993 .leaf .leaf) .leaf) (.node 4041 .leaf .leaf))) (.node 4137 (.node 4105 (.node 4089 (.node 4073 .leaf .leaf) .leaf) (.node 4121 .leaf .leaf)) (.node 4185 (.node 4169 (.node 4153 .leaf .leaf) .leaf) (.node 4201 .leaf .leaf)))) (.node 4377 (.node 4297 (.node 4265 (.node 4249 (.node 4233 .leaf .leaf) .leaf) (.node 4281 .leaf .leaf)) (.node 4345 (.node 4329 (.node 4313 .leaf .leaf) .leaf) (.node 4361 .leaf .leaf))) (.node 4457 (.node 4425 (.node 4409 (.node 4393 .leaf .leaf) .leaf) (.node 4441 .leaf .leaf)) (.node 4505 (.node 4489 (.node 4473 .leaf .leaf) .leaf) (.node 4521 .leaf .leaf))))) (.node 4857 (.node 4697 (.node 4617 (.node 4585 (.node 4569 (.node 4553 .leaf .leaf) .leaf) (.node 4601 .leaf .leaf)) (.node 4665 (.node 4649 (.node 4633 .leaf .leaf) .leaf) (.node 4681 .leaf .leaf))) (.node 4777 (.node 4745 (.node 4729 (.node 4713 .leaf .leaf) .leaf) (.node 4761 .leaf .leaf)) (.node 4825 (.node 4809 (.node 4793 .leaf .leaf) .leaf) (.node 4841 .leaf .leaf)))) (.node 5017 (.node 4937 (.node 4905 (.node 4889 (.node 4873 .leaf .leaf) .leaf) (.node 4921 .leaf .leaf)) (.node 4985 (.node 4969 (.node 4953 .leaf .leaf) .leaf) (.node 5001 .leaf .leaf))) (.node 5097 (.node 5065 (.node 5049 (.node 5033 .leaf .leaf) .leaf) (.node 5081 .leaf .leaf)) (.node 5145 (.node 5129 (.node 5113 .leaf .leaf) .leaf) (.node 21609 .leaf .leaf)))))))) .leaf .leaf)) (.node 23625 (.node 825 (.node 425 (.node 233 (.node 137 (.node 89 (.node 57 (.node 25 .leaf .leaf) (.node 73 .leaf .leaf)) (.node 121 (.node 105 .leaf .leaf) .leaf)) (.node 185 (.node 169 (.node 153 .leaf .leaf) .leaf) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 329 (.node 281 (.node 265 (.node 249 .leaf .leaf) .leaf) (.node 313 (.node 297 .leaf .leaf) .leaf)) (.node 377 (.node 361 (.node 345 .leaf .leaf) .leaf) (.node 409 (.node 393 .leaf .leaf) .leaf)))) (.node 633 (.node 537 (.node 489 (.node 457 (.node 441 .leaf .leaf) (.node 473 .leaf .leaf)) (.node 521 (.node 505 .leaf .leaf) .leaf)) (.node 585 (.node 569 (.node 553 .leaf .leaf) .leaf) (.node 617 (.node 601 .leaf .leaf) .leaf))) (.node 729 (.node 681 (.node 665 (.node 649 .leaf .leaf) .leaf) (.node 713 (.node 697 .leaf .leaf) .leaf)) (.node 777 (.node 761 (.node 745 .leaf .leaf) .leaf) (.node 809 (.node 793 .leaf .leaf) .leaf))))) (.node 2345 (.node 1113 (.node 937 (.node 889 (.node 857 (.node 841 .leaf .leaf) (.node 873 .leaf .leaf)) (.node 921 (.node 905 .leaf .leaf) .leaf)) (.node 985 (.node 969 (.node 953 .leaf .leaf) .leaf) (.node 1017 (.node 1001 .leaf .leaf) .leaf))) (.node 1673 (.node 1337 (.node 1305 (.node 1225 .leaf .leaf) .leaf) (.node 1561 (.node 1449 .leaf .leaf) .leaf)) (.node 2009 (.node 1897 (.node 1785 .leaf .leaf) .leaf) (.node 2233 (.node 2121 .leaf .leaf) .leaf)))) (.node 2905 (.node 2681 (.node 2633 (.node 2569 (.node 2457 .leaf .leaf) .leaf) (.node 2665 (.node 2649 .leaf .leaf) .leaf)) (.node 2729 (.node 2713 (.node 2697 .leaf .leaf) .leaf) (.node 2793 (.node 2745 .leaf .leaf) .leaf))) (.node 3465 (.node 3129 (.node 3033 (.node 3017 .leaf .leaf) .leaf) (.node 3353 (.node 3241 .leaf .leaf) .leaf)) (.node 5625 (.node 5481 (.node 3625 .leaf .leaf) .leaf) (.node 23625 (.node 9625 .leaf .leaf) .leaf)))))) (.node 22869 (.node 2709 (.node 2549 (.node 645 (.node 629 .leaf .leaf) .leaf) (.node 2597 (.node 2565 .leaf .leaf) .leaf)) (.node 9317 (.node 5445 (.node 3509 .leaf .leaf) .leaf) (.node 22869 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 38259 (.node 771 (.node 195 (.node 115 (.node 83 (.node 67 .leaf .leaf) (.node 99 .leaf .leaf)) (.node 147 (.node 131 .leaf .leaf) .leaf)) (.node 515 (.node 483 (.node 403 .leaf .leaf) (.node 499 .leaf .leaf)) (.node 611 (.node 531 .leaf .leaf) .leaf))) (.node 4275 (.node 1635 (.node 803 (.node 787 .leaf .leaf) (.node 819 .leaf .leaf)) (.node 4259 (.node 3379 .leaf .leaf) .leaf)) (.node 6867 (.node 4563 (.node 4355 .leaf .leaf) (.node 5123 .leaf .leaf)) (.node 38259 (.node 15587 .leaf .leaf) .leaf)))) (.node 37665 (.node 961 (.node 385 (.node 225 (.node 129 (.node 33 (.node 17 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 193 (.node 161 .leaf .leaf) (.node 209 .leaf .leaf))) (.node 289 (.node 257 (.node 241 .leaf .leaf) (.node 273 .leaf .leaf)) (.node 337 (.node 321 .leaf .leaf) .leaf))) (.node 577 (.node 481 (.node 417 (.node 401 .leaf .leaf) (.node 465 .leaf .leaf)) (.node 529 (.node 497 .leaf .leaf) (.node 561 .leaf .leaf))) (.node 897 (.node 737 (.node 657 .leaf .leaf) (.node 881 .leaf .leaf)) (.node 945 (.node 913 .leaf .leaf) .leaf)))) (.node 2673 (.node 1745 (.node 1377 (.node 1089 (.node 1025 .leaf .leaf) (.node 1105 .leaf .leaf)) (.node 1521 (.node 1457 .leaf .leaf) (.node 1713 .leaf .leaf))) (.node 1985 (.node 1905 (.node 1825 .leaf .leaf) (.node 1953 .leaf .leaf)) (.node 2145 (.node 2065 .leaf .leaf) .leaf))) (.node 5265 (.node 4385 (.node 4225 (.node 2945 .leaf .leaf) (.node 4305 .leaf .leaf)) (.node 4545 (.node 4465 .leaf .leaf) .leaf)) (.node 12865 (.node 7905 (.node 5425 .leaf .leaf) (.node 10385 .leaf .leaf)) (.node 37665 (.node 15345 .leaf .leaf) .leaf))))) (.node 25725 (.node 2525 (.node 525 (.node 253 (.node 77 (.node 61 .leaf .leaf) (.node 125 .leaf .leaf)) (.node 461 (.node 429 .leaf .leaf) (.node 477 .leaf .leaf))) (.node 1325 (.node 605 (.node 589 .leaf .leaf) (.node 925 .leaf .leaf)) (.node 2125 (.node 1725 .leaf .leaf) .leaf))) (.node 4125 (.node 2989 (.node 2877 (.node 2861 .leaf .leaf) (.node 2925 .leaf .leaf)) (.node 3725 (.node 3325 .leaf .leaf) (.node 3773 .leaf .leaf))) (.node 5725 (.node 4925 (.node 4525 .leaf .leaf) (.node 5325 .leaf .leaf)) (.node 25725 (.node 6125 .leaf .leaf) .leaf)))) .leaf .leaf) .leaf) (.node 46875 (.node 4123 (.node 2059 (.node 1035 (.node 523 (.node 267 (.node 139 (.node 75 (.node 43 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 59 .leaf .leaf)) (.node 107 (.node 91 .leaf .leaf) (.node 123 .leaf .leaf))) (.node 203 (.node 171 (.node 155 .leaf .leaf) (.node 187 .leaf .leaf)) (.node 235 (.node 219 .leaf .leaf) (.node 251 .leaf .leaf)))) (.node 395 (.node 331 (.node 299 (.node 283 .leaf .leaf) (.node 315 .leaf .leaf)) (.node 363 (.node 347 .leaf .leaf) (.node 379 .leaf .leaf))) (.node 459 (.node 427 (.node 411 .leaf .leaf) (.node 443 .leaf .leaf)) (.node 491 (.node 475 .leaf .leaf) (.node 507 .leaf .leaf))))) (.node 779 (.node 651 (.node 587 (.node 555 (.node 539 .leaf .leaf) (.node 571 .leaf .leaf)) (.node 619 (.node 603 .leaf .leaf) (.node 635 .leaf .leaf))) (.node 715 (.node 683 (.node 667 .leaf .leaf) (.node 699 .leaf .leaf)) (.node 747 (.node 731 .leaf .leaf) (.node 763 .leaf .leaf)))) (.node 907 (.node 843 (.node 811 (.node 795 .leaf .leaf) (.node 827 .leaf .leaf)) (.node 875 (.node 859 .leaf .leaf) (.node 891 .leaf .leaf))) (.node 971 (.node 939 (.node 923 .leaf .leaf) (.node 955 .leaf .leaf)) (.node 1003 (.node 987 .leaf .leaf) (.node 1019 .leaf .leaf)))))) (.node 1547 (.node 1291 (.node 1163 (.node 1099 (.node 1067 (.node 1051 .leaf .leaf) (.node 1083 .leaf .leaf)) (.node 1131 (.node 1115 .leaf .leaf) (.node 1147 .leaf .leaf))) (.node 1227 (.node 1195 (.node 1179 .leaf .leaf) (.node 1211 .leaf .leaf)) (.node 1259 (.node 1243 .leaf .leaf) (.node 1275 .leaf .leaf)))) (.node 1419 (.node 1355 (.node 1323 (.node 1307 .leaf .leaf) (.node 1339 .leaf .leaf)) (.node 1387 (.node 1371 .leaf .leaf) (.node 1403 .leaf .leaf))) (.node 1483 (.node 1451 (.node 1435 .leaf .leaf) (.node 1467 .leaf .leaf)) (.node 1515 (.node 1499 .leaf .leaf) (.node 1531 .leaf .leaf))))) (.node 1803 (.node 1675 (.node 1611 (.node 1579 (.node 1563 .leaf .leaf) (.node 1595 .leaf .leaf)) (.node 1643 (.node 1627 .leaf .leaf) (.node 1659 .leaf .leaf))) (.node 1739 (.node 1707 (.node 1691 .leaf .leaf) (.node 1723 .leaf .leaf)) (.node 1771 (.node 1755 .leaf .leaf) (.node 1787 .leaf .leaf)))) (.node 1931 (.node 1867 (.node 1835 (.node 1819 .leaf .leaf) (.node 1851 .leaf .leaf)) (.node 1899 (.node 1883 .leaf .leaf) (.node 1915 .leaf .leaf))) (.node 1995 (.node 1963 (.node 1947 .leaf .leaf) (.node 1979 .leaf .leaf)) (.node 2027 (.node 2011 .leaf .leaf) (.node 2043 .leaf .leaf))))))) (.node 3099 (.node 2587 (.node 2331 (.node 2203 (.node 2139 (.node 2107 (.node 2091 (.node 2075 .leaf .leaf) .leaf) (.node 2123 .leaf .leaf)) (.node 2171 (.node 2155 .leaf .leaf) (.node 2187 .leaf .leaf))) (.node 2267 (.node 2235 (.node 2219 .leaf .leaf) (.node 2251 .leaf .leaf)) (.node 2299 (.node 2283 .leaf .leaf) (.node 2315 .leaf .leaf)))) (.node 2459 (.node 2395 (.node 2363 (.node 2347 .leaf .leaf) (.node 2379 .leaf .leaf)) (.node 2427 (.node 2411 .leaf .leaf) (.node 2443 .leaf .leaf))) (.node 2523 (.node 2491 (.node 2475 .leaf .leaf) (.node 2507 .leaf .leaf)) (.node 2555 (.node 2539 .leaf .leaf) (.node 2571 .leaf .leaf))))) (.node 2843 (.node 2715 (.node 2651 (.node 2619 (.node 2603 .leaf .leaf) (.node 2635 .leaf .leaf)) (.node 2683 (.node 2667 .leaf .leaf) (.node 2699 .leaf .leaf))) (.node 2779 (.node 2747 (.node 2731 .leaf .leaf) (.node 2763 .leaf .leaf)) (.node 2811 (.node 2795 .leaf .leaf) (.node 2827 .leaf .leaf)))) (.node 2971 (.node 2907 (.node 2875 (.node 2859 .leaf .leaf) (.node 2891 .leaf .leaf)) (.node 2939 (.node 2923 .leaf .leaf) (.node 2955 .leaf .leaf))) (.node 3035 (.node 3003 (.node 2987 .leaf .leaf) (.node 3019 .leaf .leaf)) (.node 3067 (.node 3051 .leaf .leaf) (.node 3083 .leaf .leaf)))))) (.node 3611 (.node 3355 (.node 3227 (.node 3163 (.node 3131 (.node 3115 .leaf .leaf) (.node 3147 .leaf .leaf)) (.node 3195 (.node 3179 .leaf .leaf) (.node 3211 .leaf .leaf))) (.node 3291 (.node 3259 (.node 3243 .leaf .leaf) (.node 3275 .leaf .leaf)) (.node 3323 (.node 3307 .leaf .leaf) (.node 3339 .leaf .leaf)))) (.node 3483 (.node 3419 (.node 3387 (.node 3371 .leaf .leaf) (.node 3403 .leaf .leaf)) (.node 3451 (.node 3435 .leaf .leaf) (.node 3467 .leaf .leaf))) (.node 3547 (.node 3515 (.node 3499 .leaf .leaf) (.node 3531 .leaf .leaf)) (.node 3579 (.node 3563 .leaf .leaf) (.node 3595 .leaf .leaf))))) (.node 3867 (.node 3739 (.node 3675 (.node 3643 (.node 3627 .leaf .leaf) (.node 3659 .leaf .leaf)) (.node 3707 (.node 3691 .leaf .leaf) (.node 3723 .leaf .leaf))) (.node 3803 (.node 3771 (.node 3755 .leaf .leaf) (.node 3787 .leaf .leaf)) (.node 3835 (.node 3819 .leaf .leaf) (.node 3851 .leaf .leaf)))) (.node 3995 (.node 3931 (.node 3899 (.node 3883 .leaf .leaf) (.node 3915 .leaf .leaf)) (.node 3963 (.node 3947 .leaf .leaf) (.node 3979 .leaf .leaf))) (.node 4059 (.node 4027 (.node 4011 .leaf .leaf) (.node 4043 .leaf .leaf)) (.node 4091 (.node 4075 .leaf .leaf) (.node 4107 .leaf .leaf)))))))) (.node 6187 (.node 5163 (.node 4651 (.node 4395 (.node 4267 (.node 4203 (.node 4171 (.node 4155 (.node 4139 .leaf .leaf) .leaf) (.node 4187 .leaf .leaf)) (.node 4235 (.node 4219 .leaf .leaf) (.node 4251 .leaf .leaf))) (.node 4331 (.node 4299 (.node 4283 .leaf .leaf) (.node 4315 .leaf .leaf)) (.node 4363 (.node 4347 .leaf .leaf) (.node 4379 .leaf .leaf)))) (.node 4523 (.node 4459 (.node 4427 (.node 4411 .leaf .leaf) (.node 4443 .leaf .leaf)) (.node 4491 (.node 4475 .leaf .leaf) (.node 4507 .leaf .leaf))) (.node 4587 (.node 4555 (.node 4539 .leaf .leaf) (.node 4571 .leaf .leaf)) (.node 4619 (.node 4603 .leaf .leaf) (.node 4635 .leaf .leaf))))) (.node 4907 (.node 4779 (.node 4715 (.node 4683 (.node 4667 .leaf .leaf) (.node 4699 .leaf .leaf)) (.node 4747 (.node 4731 .leaf .leaf) (.node 4763 .leaf .leaf))) (.node 4843 (.node 4811 (.node 4795 .leaf .leaf) (.node 4827 .leaf .leaf)) (.node 4875 (.node 4859 .leaf .leaf) (.node 4891 .leaf .leaf)))) (.node 5035 (.node 4971 (.node 4939 (.node 4923 .leaf .leaf) (.node 4955 .leaf .leaf)) (.node 5003 (.node 4987 .leaf .leaf) (.node 5019 .leaf .leaf))) (.node 5099 (.node 5067 (.node 5051 .leaf .leaf) (.node 5083 .leaf .leaf)) (.node 5131 (.node 5115 .leaf .leaf) (.node 5147 .leaf .leaf)))))) (.node 5675 (.node 5419 (.node 5291 (.node 5227 (.node 5195 (.node 5179 .leaf .leaf) (.node 5211 .leaf .leaf)) (.node 5259 (.node 5243 .leaf .leaf) (.node 5275 .leaf .leaf))) (.node 5355 (.node 5323 (.node 5307 .leaf .leaf) (.node 5339 .leaf .leaf)) (.node 5387 (.node 5371 .leaf .leaf) (.node 5403 .leaf .leaf)))) (.node 5547 (.node 5483 (.node 5451 (.node 5435 .leaf .leaf) (.node 5467 .leaf .leaf)) (.node 5515 (.node 5499 .leaf .leaf) (.node 5531 .leaf .leaf))) (.node 5611 (.node 5579 (.node 5563 .leaf .leaf) (.node 5595 .leaf .leaf)) (.node 5643 (.node 5627 .leaf .leaf) (.node 5659 .leaf .leaf))))) (.node 5931 (.node 5803 (.node 5739 (.node 5707 (.node 5691 .leaf .leaf) (.node 5723 .leaf .leaf)) (.node 5771 (.node 5755 .leaf .leaf) (.node 5787 .leaf .leaf))) (.node 5867 (.node 5835 (.node 5819 .leaf .leaf) (.node 5851 .leaf .leaf)) (.node 5899 (.node 5883 .leaf .leaf) (.node 5915 .leaf .leaf)))) (.node 6059 (.node 5995 (.node 5963 (.node 5947 .leaf .leaf) (.node 5979 .leaf .leaf)) (.node 6027 (.node 6011 .leaf .leaf) (.node 6043 .leaf .leaf))) (.node 6123 (.node 6091 (.node 6075 .leaf .leaf) (.node 6107 .leaf .leaf)) (.node 6155 (.node 6139 .leaf .leaf) (.node 6171 .leaf .leaf))))))) (.node 7899 (.node 6715 (.node 6459 (.node 6331 (.node 6267 (.node 6235 (.node 6219 (.node 6203 .leaf .leaf) .leaf) (.node 6251 .leaf .leaf)) (.node 6299 (.node 6283 .leaf .leaf) (.node 6315 .leaf .leaf))) (.node 6395 (.node 6363 (.node 6347 .leaf .leaf) (.node 6379 .leaf .leaf)) (.node 6427 (.node 6411 .leaf .leaf) (.node 6443 .leaf .leaf)))) (.node 6587 (.node 6523 (.node 6491 (.node 6475 .leaf .leaf) (.node 6507 .leaf .leaf)) (.node 6555 (.node 6539 .leaf .leaf) (.node 6571 .leaf .leaf))) (.node 6651 (.node 6619 (.node 6603 .leaf .leaf) (.node 6635 .leaf .leaf)) (.node 6683 (.node 6667 .leaf .leaf) (.node 6699 .leaf .leaf))))) (.node 7131 (.node 6843 (.node 6779 (.node 6747 (.node 6731 .leaf .leaf) (.node 6763 .leaf .leaf)) (.node 6811 (.node 6795 .leaf .leaf) (.node 6827 .leaf .leaf))) (.node 6939 (.node 6875 (.node 6859 .leaf .leaf) (.node 6891 .leaf .leaf)) (.node 7035 (.node 6987 .leaf .leaf) (.node 7083 .leaf .leaf)))) (.node 7515 (.node 7323 (.node 7227 (.node 7179 .leaf .leaf) (.node 7275 .leaf .leaf)) (.node 7419 (.node 7371 .leaf .leaf) (.node 7467 .leaf .leaf))) (.node 7707 (.node 7611 (.node 7563 .leaf .leaf) (.node 7659 .leaf .leaf)) (.node 7803 (.node 7755 .leaf .leaf) (.node 7851 .leaf .leaf)))))) (.node 9435 (.node 8667 (.node 8283 (.node 8091 (.node 7995 (.node 7947 .leaf .leaf) (.node 8043 .leaf .leaf)) (.node 8187 (.node 8139 .leaf .leaf) (.node 8235 .leaf .leaf))) (.node 8475 (.node 8379 (.node 8331 .leaf .leaf) (.node 8427 .leaf .leaf)) (.node 8571 (.node 8523 .leaf .leaf) (.node 8619 .leaf .leaf)))) (.node 9051 (.node 8859 (.node 8763 (.node 8715 .leaf .leaf) (.node 8811 .leaf .leaf)) (.node 8955 (.node 8907 .leaf .leaf) (.node 9003 .leaf .leaf))) (.node 9243 (.node 9147 (.node 9099 .leaf .leaf) (.node 9195 .leaf .leaf)) (.node 9339 (.node 9291 .leaf .leaf) (.node 9387 .leaf .leaf))))) (.node 10203 (.node 9819 (.node 9627 (.node 9531 (.node 9483 .leaf .leaf) (.node 9579 .leaf .leaf)) (.node 9723 (.node 9675 .leaf .leaf) (.node 9771 .leaf .leaf))) (.node 10011 (.node 9915 (.node 9867 .leaf .leaf) (.node 9963 .leaf .leaf)) (.node 10107 (.node 10059 .leaf .leaf) (.node 10155 .leaf .leaf)))) (.node 10587 (.node 10395 (.node 10299 (.node 10251 .leaf .leaf) (.node 10347 .leaf .leaf)) (.node 10491 (.node 10443 .leaf .leaf) (.node 10539 .leaf .leaf))) (.node 10779 (.node 10683 (.node 10635 .leaf .leaf) (.node 10731 .leaf .leaf)) (.node 10875 (.node 10827 .leaf .leaf) (.node 46875 .leaf .leaf))))))))) (.node 38475 (.node 891 (.node 539 (.node 267 (.node 187 (.node 139 (.node 123 (.node 107 .leaf .leaf) .leaf) (.node 171 (.node 155 .leaf .leaf) .leaf)) (.node 235 (.node 219 (.node 203 .leaf .leaf) .leaf) (.node 251 .leaf .leaf))) (.node 363 (.node 315 (.node 299 (.node 283 .leaf .leaf) .leaf) (.node 347 (.node 331 .leaf .leaf) .leaf)) (.node 507 (.node 491 (.node 475 .leaf .leaf) .leaf) (.node 523 .leaf .leaf)))) (.node 715 (.node 635 (.node 587 (.node 571 (.node 555 .leaf .leaf) .leaf) (.node 619 (.node 603 .leaf .leaf) .leaf)) (.node 683 (.node 667 (.node 651 .leaf .leaf) .leaf) (.node 699 .leaf .leaf))) (.node 811 (.node 763 (.node 747 (.node 731 .leaf .leaf) .leaf) (.node 795 (.node 779 .leaf .leaf) .leaf)) (.node 859 (.node 843 (.node 827 .leaf .leaf) .leaf) (.node 875 .leaf .leaf))))) (.node 2603 (.node 1851 (.node 1771 (.node 1387 (.node 1275 (.node 1083 .leaf .leaf) .leaf) (.node 1755 (.node 1691 .leaf .leaf) .leaf)) (.node 1819 (.node 1803 (.node 1787 .leaf .leaf) .leaf) (.node 1835 .leaf .leaf))) (.node 1947 (.node 1899 (.node 1883 (.node 1867 .leaf .leaf) .leaf) (.node 1931 (.node 1915 .leaf .leaf) .leaf)) (.node 2299 (.node 2075 (.node 1995 .leaf .leaf) .leaf) (.node 2475 .leaf .leaf)))) (.node 4427 (.node 4283 (.node 3515 (.node 3211 (.node 2907 .leaf .leaf) .leaf) (.node 4123 (.node 3819 .leaf .leaf) .leaf)) (.node 4331 (.node 4315 (.node 4299 .leaf .leaf) .leaf) (.node 4347 .leaf .leaf))) (.node 5643 (.node 4875 (.node 4731 (.node 4475 .leaf .leaf) .leaf) (.node 5339 (.node 5035 .leaf .leaf) .leaf)) (.node 15675 (.node 8075 (.node 6075 .leaf .leaf) .leaf) (.node 38475 .leaf .leaf)))))) .leaf .leaf) .leaf))))

def vTable : VTree := (.node 1083 (.node 171 (.node 123 .leaf .leaf) (.node 1083 .leaf .leaf)) (.node 325 (.node 325 .leaf .leaf) (.node 133 (.node 133 .leaf .leaf) (.node 57 (.node 57 (.node 9 .leaf .leaf) .leaf) vtLLLL vtLLLR) (.node 225 (.node 225 (.node 33 .leaf .leaf) .leaf) vtLLRL vtLLRR)) (.node 637 (.node 637 .leaf .leaf) (.node 485 (.node 485 .leaf .leaf) vtLRLL vtLRLR) (.node 837 (.node 341 (.node 117 (.node 101 .leaf .leaf) .leaf) (.node 837 .leaf .leaf)) vtLRRL vtLRRR))) (.node 3125 (.node 373 (.node 181 (.node 85 (.node 37 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 69 (.node 53 .leaf .leaf) .leaf)) (.node 133 (.node 117 (.node 101 .leaf .leaf) .leaf) (.node 165 (.node 149 .leaf .leaf) .leaf))) (.node 277 (.node 229 (.node 213 (.node 197 .leaf .leaf) .leaf) (.node 261 (.node 245 .leaf .leaf) .leaf)) (.node 325 (.node 309 (.node 293 .leaf .leaf) .leaf) (.node 357 (.node 341 .leaf .leaf) .leaf)))) (.node 565 (.node 469 (.node 421 (.node 405 (.node 389 .leaf .leaf) .leaf) (.node 453 (.node 437 .leaf .leaf) .leaf)) (.node 517 (.node 501 (.node 485 .leaf .leaf) .leaf) (.node 549 (.node 533 .leaf .leaf) .leaf))) (.node 661 (.node 613 (.node 597 (.node 581 .leaf .leaf) .leaf) (.node 645 (.node 629 .leaf .leaf) .leaf)) (.node 709 (.node 693 (.node 677 .leaf .leaf) .leaf) (.node 3125 (.node 725 .leaf .leaf) .leaf))))) (.node 1809 (.node 737 (.node 225 (.node 209 .leaf .leaf) .leaf) (.node 1809 .leaf .leaf)) (.node 1407 (.node 335 (.node 175 (.node 159 .leaf .leaf) .leaf) (.node 1407 .leaf .leaf)) vtRLLL vtRLLR) (.node 2375 (.node 551 (.node 247 .leaf .leaf) (.node 2375 .leaf .leaf)) vtRLRL vtRLRR)) (.node 6669 (.node 221 (.node 109 (.node 61 (.node 45 (.node 29 .leaf .leaf) .leaf) (.node 93 (.node 77 .leaf .leaf) .leaf)) (.node 157 (.node 141 (.node 125 .leaf .leaf) .leaf) (.node 189 (.node 173 .leaf .leaf) .leaf))) (.node 845 (.node 589 (.node 429 (.node 285 .leaf .leaf) .leaf) (.node 765 (.node 749 .leaf .leaf) .leaf)) (.node 1197 (.node 1053 (.node 893 .leaf .leaf) .leaf) (.node 6669 (.node 2717 .leaf .leaf) .leaf)))) (.node 4329 (.node 489 (.node 105 (.node 73 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 777 (.node 585 .leaf .leaf) (.node 4329 .leaf .leaf))) vtRRLL vtRRLR) (.node 10647 (.node 455 (.node 279 (.node 167 (.node 87 .leaf .leaf) (.node 231 .leaf .leaf)) (.node 343 (.node 295 .leaf .leaf) .leaf)) (.node 1911 (.node 1239 (.node 1191 .leaf .leaf) (.node 1287 .leaf .leaf)) (.node 10647 (.node 2535 .leaf .leaf) .leaf))) vtRRRL vtRRRR))))

theorem check_vtLLLL : vtLLLL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLLLR : vtLLLR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLLRL : vtLLRL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLLRR : vtLLRR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLRLL : vtLRLL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLRLR : vtLRLR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLRRL : vtLRRL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtLRRR : vtLRRR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRLLL : vtRLLL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRLLR : vtRLLR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRLRL : vtRLRL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRLRR : vtRLRR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRRLL : vtRRLL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRRLR : vtRRLR.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRRRL : vtRRRL.all (checkVEntry vTable) = true := by decide +kernel
theorem check_vtRRRR : vtRRRR.all (checkVEntry vTable) = true := by decide +kernel

theorem vTable_all_ok : vTable.all (checkVEntry vTable) = true := by
  conv_lhs => arg 2; rw [vTable]
  simp only [VTree.all, check_vtLLLL, check_vtLLLR, check_vtLLRL, check_vtLLRR, check_vtLRLL, check_vtLRLR, check_vtLRRL, check_vtLRRR, check_vtRLLL, check_vtRLLR, check_vtRLRL, check_vtRLRR, check_vtRRLL, check_vtRRLR, check_vtRRRL, check_vtRRRR]
  decide +kernel

theorem vTable_sound (M : SieveModel) :
    ∀ t s, vTable.lookup t = some s → ∀ k, M.Valid t k → s.mem k = true := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hlu k hvk
    have hchk := VTree.lookup_all vTable_all_ok hlu
    exact checkVEntry_sound M vTable ih hchk hvk

/-! ## Section 7: The Finite Sieve (`sieve_262144`) -/

def checkSylowSingleForK (vt : VTree) (h x k : Nat) : Bool :=
  listAny (fun d =>
    let hd := Nat.div h d
    let step := Nat.div (Nat.sub x 1) d
    if Nat.ble (Nat.add (Nat.add h (Nat.mul step hd)) 1) k then false
    else
      match vt.lookup hd with
      | none => true
      | some sc =>
        sc.any fun c =>
          let prod := Nat.mul step c
          if Nat.ble k prod then false
          else
            let w := Nat.sub k prod
            if Nat.ble (Nat.add h 1) w then false
            else inLiftBool vt 10 h d c w) (divisorsOdd (Nat.gcd h (Nat.sub x 1)))

def checkSylowDoubleForK (vt : VTree) (h p k : Nat) : Bool :=
  let ds := divisorsOdd (Nat.gcd h (Nat.sub p 1))
  listAny (fun d =>
    listAny (fun e =>
      if Nat.ble (Nat.add e 1) d then false
      else
        listAny (fun z =>
          if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e) 0) then false
          else
            let s1 := Nat.div (Nat.sub p 1) d
            let s2 := Nat.div (Nat.sub p 1) e
            let s3 := Nat.div (Nat.mul (Nat.sub p 1) (Nat.sub p 1)) z
            let hz := Nat.div h z
            let hd := Nat.div h d
            let he := Nat.div h e
            let maxB := Nat.add h (Nat.mul s2 he)
            let maxAB := Nat.add maxB (Nat.mul s1 hd)
            let maxAll := Nat.add maxAB (Nat.mul s3 hz)
            if Nat.ble (Nat.add maxAll 1) k then false
            else
              let zd := Nat.div z d
              let ze := Nat.div z e
              match vt.lookup hz, vt.lookup hd, vt.lookup he with
              | some sc, some sa, some sb =>
                let checkAB (a b rem2 : Nat) : Bool :=
                  let t2 := Nat.mul s2 b
                  if Nat.ble rem2 t2 then false
                  else
                    let w := Nat.sub rem2 t2
                    if Nat.ble (Nat.add h 1) w then false
                    else if inLiftBool vt 10 h d a w then inLiftBool vt 10 h e b w else false
                let checkA (c a rem1 : Nat) : Bool :=
                  let t1 := Nat.mul s1 a
                  if Nat.ble rem1 t1 then false
                  else
                    let rem2 := Nat.sub rem1 t1
                    if Nat.ble (Nat.add maxB 1) rem2 then false
                    else if Nat.beq ze 1 then checkAB a c rem2
                    else sb.any fun b =>
                      if checkAB a b rem2 then inLiftBool vt 10 he ze c b else false
                sc.any fun c =>
                  let t3 := Nat.mul s3 c
                  if Nat.ble k t3 then false
                  else
                    let rem1 := Nat.sub k t3
                    if Nat.ble (Nat.add maxAB 1) rem1 then false
                    else if Nat.beq zd 1 then checkA c c rem1
                    else sa.any fun a =>
                      if inLiftBool vt 10 hd zd c a then checkA c a rem1 else false
              | _, _, _ => true) (divisorsOdd (Nat.gcd h (Nat.mul d e)))) ds) ds

def checkSylowForK (vt : VTree) (n k p e : Nat) : Bool :=
  let x := Nat.pow p e
  let h := Nat.div n x
  if checkSylowSingleForK vt h x k then true
  else if Nat.beq e 2 then checkSylowDoubleForK vt h p k else false

def isExpectedSurvivor (n : Nat) : Bool :=
  Nat.beq n 263169 || Nat.beq n 263655 || Nat.beq n 264627 || Nat.beq n 266625 ||
  Nat.beq n 268119 || Nat.beq n 269325 || Nat.beq n 273375 || Nat.beq n 299475

def checkOrderWithFs (vt : VTree) (n : Nat) (fs : List (Nat × Nat)) : Bool :=
  let k := Nat.sub n 262144
  let isolatedFails := listAny (fun (p, e) =>
    if hasOutArrow fs n k p then false
    else if hasInArrow fs n k p e then false
    else if Nat.ble e 2 then true
    else Nat.ble (Nat.add (nbBound n p) 1) k) fs
  if isolatedFails then true
  else
    listAny (fun (p, e) =>
      if Nat.ble e 2 then
        if hasOutArrow fs n k p then false
        else !(checkSylowForK vt n k p e)
      else false) fs.reverse

def checkOrder (vt : VTree) (n : Nat) : Bool :=
  if isExpectedSurvivor n then true
  else checkOrderWithFs vt n (factorOdd n)

def checkChunk (vt : VTree) (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | c + 1 => match checkOrder vt (Nat.add start (Nat.mul 6 c)) with | true => checkChunk vt start c | false => false

theorem checkSylowSingleForK_sound (M : SieveModel) {h x k d w c : ℕ}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hd_gcd : d ∣ Nat.gcd h (x - 1))
    (hvc : M.Valid (h / d) c) (hlift : M.ValidLift h d c w)
    (hk_eq : k = w + (x - 1) / d * c) :
    checkSylowSingleForK vTable h x k = true := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
  have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hw_pos_le := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d c w hh_odd hlift)
  have hc_pos_le := M.valid_pos_le (h / d) c (odd_div_of_dvd hd_h hh_odd) hvc
  unfold checkSylowSingleForK
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  rw [listAny_iff]
  refine ⟨d, mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd, ?_⟩
  have hmax : k ≤ h + (x - 1) / d * (h / d) := by
    rw [hk_eq]
    exact Nat.add_le_add hw_pos_le.2.1 (Nat.mul_le_mul_left _ hc_pos_le.2.1)
  have hmax_f : Nat.ble (h + (x - 1) / d * (h / d) + 1) k = false := by
    cases hb : Nat.ble (h + (x - 1) / d * (h / d) + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hmax_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hlu : vTable.lookup (h / d) with
  | none => rfl
  | some sc =>
    have hcm : sc.mem c = true := vTable_sound M (h / d) sc hlu c hvc
    by_contra hfalse
    have hfalse' := Bool.eq_false_iff.mpr hfalse
    have hc_step := NSet.any_false_of_mem hfalse' hcm
    have hble_p : Nat.ble k ((x - 1) / d * c) = false := by
      cases hb : Nat.ble k ((x - 1) / d * c)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pos_le.1; omega
    have hw_sub : k - (x - 1) / d * c = w := by omega
    have hble_w : Nat.ble (h + 1) w = false := by
      cases hb : Nat.ble (h + 1) w
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pos_le.2.1; omega
    rw [hble_p] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    rw [hw_sub, hble_w] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    have hinl : inLiftBool vTable 10 h d c w = true :=
      inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hlift
    rw [hinl] at hc_step; contradiction

theorem checkSylowDoubleForK_sound (M : SieveModel) {h p k d e z w a b c : ℕ}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hde : d ≤ e) (hd_gcd : d ∣ Nat.gcd h (p - 1)) (he_gcd : e ∣ Nat.gcd h (p - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz_gcd : z ∣ Nat.gcd h (d * e))
    (hvc : M.Valid (h / z) c)
    (ha : M.ValidLift (h / d) (z / d) c a) (hb : M.ValidLift (h / e) (z / e) c b)
    (hwa : M.ValidLift h d a w) (hwb : M.ValidLift h e b w)
    (hk_eq : k = w + (p - 1) / d * a + (p - 1) / e * b + (p - 1) * (p - 1) / z * c) :
    checkSylowDoubleForK vTable h p k = true := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have he_h : e ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
  have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hg1_odd : Odd (Nat.gcd h (p - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hg1_pos : 1 ≤ Nat.gcd h (p - 1) := pos_of_odd hg1_odd
  have hg1_le : Nat.gcd h (p - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hgz_odd : Odd (Nat.gcd h (d * e)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgz_pos : 1 ≤ Nat.gcd h (d * e) := pos_of_odd hgz_odd
  have hgz_le : Nat.gcd h (d * e) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
  have hhe_odd : Odd (h / e) := odd_div_of_dvd he_h hh_odd
  have hhz_odd : Odd (h / z) := odd_div_of_dvd hz_h hh_odd
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d a w hh_odd hwa)
  have ha_pl := M.valid_pos_le (h / d) a hhd_odd (M.valid_lift_valid _ _ _ _ hhd_odd ha)
  have hb_pl := M.valid_pos_le (h / e) b hhe_odd (M.valid_lift_valid _ _ _ _ hhe_odd hb)
  have hc_pl := M.valid_pos_le (h / z) c hhz_odd hvc
  unfold checkSylowDoubleForK
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  rw [listAny_iff]
  refine ⟨d, mem_divisorsOdd hg1_odd hg1_pos hg1_le hd_gcd, ?_⟩
  rw [listAny_iff]
  refine ⟨e, mem_divisorsOdd hg1_odd hg1_pos hg1_le he_gcd, ?_⟩
  have hde_f : Nat.ble (e + 1) d = false := by
    cases h : Nat.ble (e + 1) d
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hde_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [listAny_iff]
  refine ⟨z, mem_divisorsOdd hgz_odd hgz_pos hgz_le hz_gcd, ?_⟩
  have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
  have hze0 : Nat.beq (z % e) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
  rw [hzd0, hze0]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  set s1 := (p - 1) / d
  set s2 := (p - 1) / e
  set s3 := (p - 1) * (p - 1) / z
  set maxB := h + s2 * (h / e)
  set maxAB := maxB + s1 * (h / d)
  set maxAll := maxAB + s3 * (h / z)
  have hle_B : w + s2 * b ≤ maxB := Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hb_pl.2.1)
  have hle_AB : w + s1 * a + s2 * b ≤ maxAB := by
    have := Nat.mul_le_mul_left s1 ha_pl.2.1; omega
  have hle_All : k ≤ maxAll := by
    have := Nat.mul_le_mul_left s3 hc_pl.2.1; omega
  have hmaxAll_f : Nat.ble (maxAll + 1) k = false := by
    cases h : Nat.ble (maxAll + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hmaxAll_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hlu_z : vTable.lookup (h / z) with
  | none => rfl
  | some sc =>
    cases hlu_d : vTable.lookup (h / d) with
    | none => rfl
    | some sa =>
      cases hlu_e : vTable.lookup (h / e) with
      | none => rfl
      | some sb =>
        have hcm : sc.mem c = true := vTable_sound M (h / z) sc hlu_z c hvc
        have ham : sa.mem a = true := vTable_sound M (h / d) sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha)
        have hbm : sb.mem b = true := vTable_sound M (h / e) sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb)
        have hin_a : inLiftBool vTable 10 (h / d) (z / d) c a = true :=
          inLiftBool_sound M vTable 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
            (Nat.div_dvd_div hdz hz_h) (fun t' _ => vTable_sound M t') ha
        have hin_b : inLiftBool vTable 10 (h / e) (z / e) c b = true :=
          inLiftBool_sound M vTable 10 hhe_odd (le_trans (Nat.div_le_self h e) hh_le)
            (Nat.div_dvd_div hez hz_h) (fun t' _ => vTable_sound M t') hb
        have hin_wa : inLiftBool vTable 10 h d a w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hwa
        have hin_wb : inLiftBool vTable 10 h e b w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le he_h (fun t' _ => vTable_sound M t') hwb
        have hrem1 : k - s3 * c = w + s1 * a + s2 * b := by omega
        have hcheckAB : (if Nat.ble (w + s2 * b) (s2 * b) then false
            else
              let w' := (w + s2 * b) - s2 * b
              if Nat.ble (h + 1) w' then false
              else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e b w' else false) = true := by
          have h1 : Nat.ble (w + s2 * b) (s2 * b) = false := by
            cases hb' : Nat.ble (w + s2 * b) (s2 * b)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
          have h2 : w + s2 * b - s2 * b = w := by omega
          have h3 : Nat.ble (h + 1) w = false := by
            cases hb' : Nat.ble (h + 1) w
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.2.1; omega
          simp [h1, h2, h3, hin_wa, hin_wb]
        have hcheckA : (if Nat.ble (w + s1 * a + s2 * b) (s1 * a) then false
            else
              let rem2 := (w + s1 * a + s2 * b) - s1 * a
              if Nat.ble (maxB + 1) rem2 then false
              else if Nat.beq (z / e) 1 then
                (if Nat.ble rem2 (s2 * c) then false
                else
                  let w' := rem2 - s2 * c
                  if Nat.ble (h + 1) w' then false
                  else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e c w' else false)
              else sb.any fun b' =>
                if (if Nat.ble rem2 (s2 * b') then false
                    else
                      let w' := rem2 - s2 * b'
                      if Nat.ble (h + 1) w' then false
                      else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e b' w' else false)
                then inLiftBool vTable 10 (h / e) (z / e) c b' else false) = true := by
          have h1 : Nat.ble (w + s1 * a + s2 * b) (s1 * a) = false := by
            cases hb' : Nat.ble (w + s1 * a + s2 * b) (s1 * a)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
          have h2 : w + s1 * a + s2 * b - s1 * a = w + s2 * b := by omega
          have h3 : Nat.ble (maxB + 1) (w + s2 * b) = false := by
            cases hb' : Nat.ble (maxB + 1) (w + s2 * b)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; omega
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          by_cases hze1 : z / e = 1
          · have hze1b : Nat.beq (z / e) 1 = true := by rw [Nat.beq_eq]; exact hze1
            rw [hze1b]; simp only [↓reduceIte]
            rw [hze1] at hb
            have hbc : b = c := M.valid_lift_one (h / e) c b hb
            subst hbc; exact hcheckAB
          · have hze1f : Nat.beq (z / e) 1 = false := by
              cases hb' : Nat.beq (z / e) 1
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb') hze1
            rw [hze1f]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_contra hfalse
            have hfalse' := Bool.eq_false_iff.mpr hfalse
            have hb_step := NSet.any_false_of_mem hfalse' hbm
            rw [hcheckAB, hin_b] at hb_step; simp at hb_step
        by_contra hfalse
        have hfalse' := Bool.eq_false_iff.mpr hfalse
        have hc_step := NSet.any_false_of_mem hfalse' hcm
        have h1 : Nat.ble k (s3 * c) = false := by
          cases hb' : Nat.ble k (s3 * c)
          · rfl
          · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
        have h3 : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b) = false := by
          cases hb' : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true hb'; omega
        rw [h1] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
        rw [hrem1, h3] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
        by_cases hzd1 : z / d = 1
        · have hzd1b : Nat.beq (z / d) 1 = true := by rw [Nat.beq_eq]; exact hzd1
          rw [hzd1b] at hc_step; simp only [↓reduceIte] at hc_step
          rw [hzd1] at ha
          have hac : a = c := M.valid_lift_one (h / d) c a ha
          subst hac
          rw [hcheckA] at hc_step; contradiction
        · have hzd1f : Nat.beq (z / d) 1 = false := by
            cases hb' : Nat.beq (z / d) 1
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb') hzd1
          rw [hzd1f] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
          have ha_step := NSet.any_false_of_mem hc_step ham
          rw [hin_a] at ha_step; simp only [↓reduceIte] at ha_step
          rw [hcheckA] at ha_step; contradiction

theorem checkOrderWithFs_sound (M : SieveModel) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hodd : Odd n) (hn1 : 262144 < n) (hn2 : n ≤ 361224)
    (hcop : Nat.Coprime n (n - 262144)) (hfs : IsFactorization n fs)
    (hv : M.Valid n (n - 262144))
    (hchk : checkOrderWithFs vTable n fs = true) : False := by
  set k := n - 262144
  have hn0 : n ≠ 0 := by omega
  unfold checkOrderWithFs at hchk
  dsimp only at hchk
  have hsubk : Nat.sub n 262144 = k := rfl
  rw [hsubk] at hchk
  cases hiso : listAny (fun (p, e) =>
      if hasOutArrow fs n k p then false
      else if hasInArrow fs n k p e then false
      else if Nat.ble e 2 then true
      else Nat.ble (Nat.add (nbBound n p) 1) k) fs
  · rw [hiso] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨⟨p, e⟩, hmem_rev, hstep⟩ := listAny_iff.mp hchk
    have hmem : (p, e) ∈ fs := List.mem_reverse.mp hmem_rev
    obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
    dsimp only at he1 hfac
    have hpt : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    dsimp only at hstep
    have he2_b : Nat.ble e 2 = true := by
      cases hb : Nat.ble e 2
      · rw [hb] at hstep; simp at hstep
      · rfl
    have he2 : e ≤ 2 := Nat.le_of_ble_eq_true he2_b
    rw [he2_b] at hstep; simp only [↓reduceIte] at hstep
    have hout_f : hasOutArrow fs n k p = false := by
      cases hb : hasOutArrow fs n k p
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hout_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hcs_f : checkSylowForK vTable n k p e = false := by
      cases hb : checkSylowForK vTable n k p e
      · rfl
      · rw [hb] at hstep; simp at hstep
    have hno := hasOutArrow_false_spec hn0 hfs hout_f
    have hsylow := M.valid_sylow n k p hodd hv hp hpt (by omega) hno
    rw [hfac] at hsylow
    have hp3 : 3 ≤ p := by
      have hpo : Odd p := odd_of_dvd hpt hodd
      have := hp.two_le; rw [Nat.odd_iff] at hpo; omega
    have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have hh_dvd : p ^ e ∣ n := by rw [← hfac]; exact Nat.ordProj_dvd n p
    have hh_odd : Odd (n / p ^ e) := odd_div_of_dvd hh_dvd hodd
    have hh_le : n / p ^ e ≤ 120408 := by
      have hdiv3 : n / p ^ e ≤ n / 3 := Nat.div_le_div_left hpe3 (by omega)
      omega
    change (if checkSylowSingleForK vTable (n / p ^ e) (p ^ e) k then true
      else if Nat.beq e 2 then checkSylowDoubleForK vTable (n / p ^ e) p k else false) = false at hcs_f
    rcases hsylow with ⟨d, w, c, hd_gcd, hvc, hlift, hk_eq⟩ | ⟨he2_eq, d, e', z, w, a, b, c, hde, hd_gcd, he_gcd, hdz, hez, hz_gcd, hvc, ha, hb, hwa, hwb, hk_eq⟩
    · have ht := checkSylowSingleForK_sound M hh_odd hh_le hd_gcd hvc hlift hk_eq
      rw [ht] at hcs_f; simp at hcs_f
    · have ht := checkSylowDoubleForK_sound M hh_odd hh_le hde hd_gcd he_gcd hdz hez hz_gcd hvc ha hb hwa hwb hk_eq
      have he2b : Nat.beq e 2 = true := by rw [Nat.beq_eq]; exact he2_eq
      rw [he2b, ht] at hcs_f; simp at hcs_f
  · obtain ⟨⟨p, e⟩, hmem, hstep⟩ := listAny_iff.mp hiso
    obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
    dsimp only at he1 hfac
    have hpt : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    dsimp only at hstep
    have hout_f : hasOutArrow fs n k p = false := by
      cases hb : hasOutArrow fs n k p
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hout_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hin_f : hasInArrow fs n k p e = false := by
      cases hb : hasInArrow fs n k p e
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hin_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hiso_res := M.valid_isolated n k p hodd hv hcop hp hpt
      (hasOutArrow_false_spec hn0 hfs hout_f)
      (hasInArrow_false_spec hn0 hfs hmem hin_f)
    rw [hfac] at hiso_res
    by_cases he2 : Nat.ble e 2 = true
    · have := Nat.le_of_ble_eq_true he2; omega
    · have he2f : Nat.ble e 2 = false := by
        cases h : Nat.ble e 2
        · rfl
        · exact absurd h he2
      rw [he2f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hgt : nbBound n p + 1 ≤ k := Nat.le_of_ble_eq_true hstep
      rw [nbBound_eq] at hgt
      omega

theorem checkChunk_sound (vt : VTree) (start : ℕ) :
    ∀ count, checkChunk vt start count = true →
    ∀ c < count, checkOrder vt (start + 6 * c) = true
  | 0, _, _, hc => by omega
  | count + 1, h, c, hc => by
    simp only [checkChunk, nat_add_eq, nat_mul_eq] at h
    cases ho : checkOrder vt (start + 6 * count)
    · simp only [ho] at h; contradiction
    · simp only [ho] at h
      by_cases hcc : c = count
      · subst hcc; exact ho
      · exact checkChunk_sound vt start count h c (by omega)

/-! ### Part 7A: Orders `262144 < n < 300000` (16 Parallel Kernel-Checked Chunks) -/

theorem sieveChunk_0 : checkChunk vTable 262149 400 = true := by decide +kernel
theorem sieveChunk_1 : checkChunk vTable 264549 400 = true := by decide +kernel
theorem sieveChunk_2 : checkChunk vTable 266949 400 = true := by decide +kernel
theorem sieveChunk_3 : checkChunk vTable 269349 400 = true := by decide +kernel
theorem sieveChunk_4 : checkChunk vTable 271749 400 = true := by decide +kernel
theorem sieveChunk_5 : checkChunk vTable 274149 400 = true := by decide +kernel
theorem sieveChunk_6 : checkChunk vTable 276549 400 = true := by decide +kernel
theorem sieveChunk_7 : checkChunk vTable 278949 400 = true := by decide +kernel
theorem sieveChunk_8 : checkChunk vTable 281349 400 = true := by decide +kernel
theorem sieveChunk_9 : checkChunk vTable 283749 400 = true := by decide +kernel
theorem sieveChunk_10 : checkChunk vTable 286149 400 = true := by decide +kernel
theorem sieveChunk_11 : checkChunk vTable 288549 400 = true := by decide +kernel
theorem sieveChunk_12 : checkChunk vTable 290949 400 = true := by decide +kernel
theorem sieveChunk_13 : checkChunk vTable 293349 400 = true := by decide +kernel
theorem sieveChunk_14 : checkChunk vTable 295749 400 = true := by decide +kernel
theorem sieveChunk_15 : checkChunk vTable 298149 309 = true := by decide +kernel

theorem excluded_below_300000 (M : SieveModel) {n : ℕ}
    (hn1 : 262144 < n) (hn2 : n < 300000) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    n ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  have hc_def : ∃ c < 6309, n = 262149 + 6 * c := ⟨(n - 262149) / 6, by omega, by omega⟩
  rcases hc_def with ⟨c, hc, hn_eq⟩
  have hchk : checkOrder vTable n = true :=
    if h0 : c < 400 then by
      have hok := checkChunk_sound vTable 262149 400 sieveChunk_0 (c - 0) (by omega)
      have heq : 262149 + 6 * (c - 0) = n := by omega
      rwa [heq] at hok
    else     if h1 : c < 800 then by
      have hok := checkChunk_sound vTable 264549 400 sieveChunk_1 (c - 400) (by omega)
      have heq : 264549 + 6 * (c - 400) = n := by omega
      rwa [heq] at hok
    else     if h2 : c < 1200 then by
      have hok := checkChunk_sound vTable 266949 400 sieveChunk_2 (c - 800) (by omega)
      have heq : 266949 + 6 * (c - 800) = n := by omega
      rwa [heq] at hok
    else     if h3 : c < 1600 then by
      have hok := checkChunk_sound vTable 269349 400 sieveChunk_3 (c - 1200) (by omega)
      have heq : 269349 + 6 * (c - 1200) = n := by omega
      rwa [heq] at hok
    else     if h4 : c < 2000 then by
      have hok := checkChunk_sound vTable 271749 400 sieveChunk_4 (c - 1600) (by omega)
      have heq : 271749 + 6 * (c - 1600) = n := by omega
      rwa [heq] at hok
    else     if h5 : c < 2400 then by
      have hok := checkChunk_sound vTable 274149 400 sieveChunk_5 (c - 2000) (by omega)
      have heq : 274149 + 6 * (c - 2000) = n := by omega
      rwa [heq] at hok
    else     if h6 : c < 2800 then by
      have hok := checkChunk_sound vTable 276549 400 sieveChunk_6 (c - 2400) (by omega)
      have heq : 276549 + 6 * (c - 2400) = n := by omega
      rwa [heq] at hok
    else     if h7 : c < 3200 then by
      have hok := checkChunk_sound vTable 278949 400 sieveChunk_7 (c - 2800) (by omega)
      have heq : 278949 + 6 * (c - 2800) = n := by omega
      rwa [heq] at hok
    else     if h8 : c < 3600 then by
      have hok := checkChunk_sound vTable 281349 400 sieveChunk_8 (c - 3200) (by omega)
      have heq : 281349 + 6 * (c - 3200) = n := by omega
      rwa [heq] at hok
    else     if h9 : c < 4000 then by
      have hok := checkChunk_sound vTable 283749 400 sieveChunk_9 (c - 3600) (by omega)
      have heq : 283749 + 6 * (c - 3600) = n := by omega
      rwa [heq] at hok
    else     if h10 : c < 4400 then by
      have hok := checkChunk_sound vTable 286149 400 sieveChunk_10 (c - 4000) (by omega)
      have heq : 286149 + 6 * (c - 4000) = n := by omega
      rwa [heq] at hok
    else     if h11 : c < 4800 then by
      have hok := checkChunk_sound vTable 288549 400 sieveChunk_11 (c - 4400) (by omega)
      have heq : 288549 + 6 * (c - 4400) = n := by omega
      rwa [heq] at hok
    else     if h12 : c < 5200 then by
      have hok := checkChunk_sound vTable 290949 400 sieveChunk_12 (c - 4800) (by omega)
      have heq : 290949 + 6 * (c - 4800) = n := by omega
      rwa [heq] at hok
    else     if h13 : c < 5600 then by
      have hok := checkChunk_sound vTable 293349 400 sieveChunk_13 (c - 5200) (by omega)
      have heq : 293349 + 6 * (c - 5200) = n := by omega
      rwa [heq] at hok
    else     if h14 : c < 6000 then by
      have hok := checkChunk_sound vTable 295749 400 sieveChunk_14 (c - 5600) (by omega)
      have heq : 295749 + 6 * (c - 5600) = n := by omega
      rwa [heq] at hok
    else     if h15 : c < 6309 then by
      have hok := checkChunk_sound vTable 298149 309 sieveChunk_15 (c - 6000) (by omega)
      have heq : 298149 + 6 * (c - 6000) = n := by omega
      rwa [heq] at hok
    else by omega
  simp only [checkOrder] at hchk
  cases hsurv : isExpectedSurvivor n
  · rw [hsurv] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd : Odd n := by rw [Nat.odd_iff]; omega
    have h3 : 3 ∣ n := by omega
    have hfs := factorOdd_spec hodd (by omega) (Or.inr ⟨h3, by omega⟩)
    exact False.elim (checkOrderWithFs_sound M hodd hn1 (by omega) hcop hfs hv hchk)
  · simp only [isExpectedSurvivor, Bool.or_eq_true, Nat.beq_eq] at hsurv
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-! ### Part 7B: Orders `344064 < n ≤ 442368` (Pure Arithmetic Exclusion) -/

theorem excluded_above_344064 (M : SieveModel) {n : ℕ}
    (hn1 : 344064 < n) (hn2 : n ≤ 442368) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) : False := by
  set k := n - 262144
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  have h21 : 5 * n < 21 * k := by omega
  have hnoarr : ∀ p q, ¬ HasArrowArith n k p q := by
    intro p q ⟨hp, hq, hpn, hqn, hne, i, hi, hqi, hdvd, hineq⟩
    have hp_odd : Odd p := odd_of_dvd hpn hodd
    have hq_odd : Odd q := odd_of_dvd hqn hodd
    have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at hp_odd; omega
    have hqi_odd : Odd (q ^ i) := hq_odd.pow
    have hqi3 : 3 ≤ q ^ i := le_trans (by have := hq.two_le; rw [Nat.odd_iff] at hq_odd; omega)
      (Nat.le_self_pow (by omega) q)
    have hqi_ge : 2 * p + 1 ≤ q ^ i := by
      rcases hdvd with ⟨m, hm⟩
      have hm_ne0 : m ≠ 0 := by intro h; subst h; omega
      have hm_even : 2 ∣ m := by
        rw [Nat.odd_iff] at hp_odd hqi_odd
        have hpm : (p * m) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · exact Nat.dvd_of_mod_eq_zero hm0
        · have : (p * m) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hm1]
          omega
      have hm2 : 2 ≤ m := by rcases hm_even with ⟨u, rfl⟩; omega
      have hm' : q ^ i = p * m + 1 := by omega
      have hmul2 : 2 * p ≤ p * m := by rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p hm2
      omega
    have h5 : 5 * p ^ 2 * q ^ i < 21 * (q ^ i + p ^ 2 - 1) := by
      have hmul : 5 * n * (p ^ 2 * q ^ i) < 21 * n * (q ^ i + p ^ 2 - 1) := by
        calc 5 * n * (p ^ 2 * q ^ i) < 21 * k * (p ^ 2 * q ^ i) :=
              Nat.mul_lt_mul_of_pos_right h21 (Nat.mul_pos (Nat.pow_pos hp.pos) (by omega))
          _ = 21 * (k * p ^ 2 * q ^ i) := by ring
          _ ≤ 21 * (n * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left 21 hineq
          _ = 21 * n * (q ^ i + p ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    by_cases hp_eq3 : p = 3
    · subst hp_eq3; omega
    · have hp5 : 5 ≤ p := by rw [Nat.odd_iff] at hp_odd; omega
      have h5' : 5 * p ^ 2 * q ^ i < 21 * (q ^ i + p ^ 2) := by omega
      have hp2 : 25 ≤ p ^ 2 := by nlinarith only [hp5]
      have hqi11 : 11 ≤ q ^ i := by omega
      nlinarith only [h5', hp2, hqi11]
  set m := n / 3 ^ (n.factorization 3)
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hn_pow : n = 3 ^ (n.factorization 3) := by
      have hmul : 3 ^ (n.factorization 3) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
      rw [hm1, mul_one] at hmul; exact hmul.symm
    set a := n.factorization 3
    by_cases ha : a ≤ 11
    · have : 3 ^ a ≤ 3 ^ 11 := Nat.pow_le_pow_right (by omega) ha
      omega
    · have : 3 ^ 12 ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hr_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have hr_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hr_dvd_n : m.minFac ∣ n := dvd_trans hr_dvd_m (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 3))
  have hr_ne3 : m.minFac ≠ 3 := by
    intro h3
    have hcop3 : Nat.Coprime 3 m := Nat.coprime_ordCompl (by decide) (by omega)
    have h3m : 3 ∣ m := h3 ▸ hr_dvd_m
    have : 3 ∣ Nat.gcd 3 m := Nat.dvd_gcd (dvd_refl 3) h3m
    rw [hcop3.gcd_eq_one] at this; omega
  have hr_odd : Odd m.minFac := odd_of_dvd hr_dvd_n hodd
  have hr5 : 5 ≤ m.minFac := by
    have := hr_prime.two_le; rw [Nat.odd_iff] at hr_odd; omega
  have hiso := (M.valid_isolated n k m.minFac hodd hv hcop hr_prime hr_dvd_n
    (hnoarr m.minFac) (fun q => hnoarr q m.minFac)).2
  unfold nonabelianBoundArith at hiso
  have hr3_pos : 0 < m.minFac ^ 3 := Nat.pow_pos hr_prime.pos
  have hmul_le : k * m.minFac ^ 3 ≤ n * (m.minFac * m.minFac + m.minFac - 1) := by
    have := Nat.mul_le_mul_right (m.minFac ^ 3) hiso
    exact le_trans this (Nat.div_mul_le_self _ _)
  have h5r : 5 * m.minFac ^ 3 < 21 * (m.minFac * m.minFac + m.minFac - 1) := by
    have hmul : 5 * n * m.minFac ^ 3 < 21 * n * (m.minFac * m.minFac + m.minFac - 1) := by
      calc 5 * n * m.minFac ^ 3 < 21 * k * m.minFac ^ 3 := Nat.mul_lt_mul_of_pos_right h21 hr3_pos
        _ = 21 * (k * m.minFac ^ 3) := by ring
        _ ≤ 21 * (n * (m.minFac * m.minFac + m.minFac - 1)) := Nat.mul_le_mul_left 21 hmul_le
        _ = 21 * n * (m.minFac * m.minFac + m.minFac - 1) := by ring
    nlinarith only [hmul, hn1]
  have hr3_eq : m.minFac ^ 3 = m.minFac * m.minFac * m.minFac := by ring
  rw [hr3_eq] at h5r
  have hsub : m.minFac * m.minFac + m.minFac - 1 + 1 = m.minFac * m.minFac + m.minFac := by omega
  nlinarith only [h5r, hr5, hsub]

/-! ### Part 7C: Orders `300000 ≤ n ≤ 344064` (Smoothness + 71 Smooth Orders) -/

theorem prime_mod3_1_le_58 :
    ∀ r ≤ 58, r.Prime → 17 ≤ r → (r - 1) % 3 = 0 →
      r = 19 ∨ r = 31 ∨ r = 37 ∨ r = 43 := by
  have h : ∀ r : Fin 59, isPrimeSmall r.val = true → 17 ≤ r.val → (r.val - 1) % 3 = 0 →
      r.val = 19 ∨ r.val = 31 ∨ r.val = 37 ∨ r.val = 43 := by decide +kernel
  intro r hr hpr
  exact h ⟨r, by omega⟩ ((isPrimeSmall_iff (by omega)).mpr hpr)

theorem prime_odd_ge17_of_not_mem {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (hnot : r ∉ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ)) : 17 ≤ r := by
  have hle16 : ∀ x : Fin 17, isPrimeSmall x.val = true → x.val % 2 = 1 →
      x.val ∈ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ) := by decide +kernel
  by_contra hlt
  rw [Nat.odd_iff] at hodd
  exact hnot (hle16 ⟨r, by omega⟩ ((isPrimeSmall_iff (by omega)).mpr hr) hodd)

theorem smooth_above_300000 (M : SieveModel) {n : ℕ}
    (hn1 : 300000 ≤ n) (hn2 : n ≤ 344064) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    ∀ r, r.Prime → r ∣ n → r ∈ ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ) := by
  set k := n - 262144
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  have hrat : 1183 * n ≤ 9375 * k := by omega
  intro r hr hrn
  by_contra hnot
  have hnot' : r ∉ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ) := by
    intro hmem
    apply hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hr_odd : Odd r := odd_of_dvd hrn hodd
  have hr17 : 17 ≤ r := prime_odd_ge17_of_not_mem hr hr_odd hnot'
  have hno_out : ∀ q, ¬ HasArrowArith n k r q := by
    intro q ⟨_, hq, _, hqn, _, i, hi, _, hdvd, hineq⟩
    have hq_odd : Odd q := odd_of_dvd hqn hodd
    have hqi_odd : Odd (q ^ i) := hq_odd.pow
    have hqi3 : 3 ≤ q ^ i := le_trans (by have := hq.two_le; rw [Nat.odd_iff] at hq_odd; omega)
      (Nat.le_self_pow (by omega) q)
    have hqi_ge : 2 * r + 1 ≤ q ^ i := by
      rcases hdvd with ⟨m, hm⟩
      have hm_ne0 : m ≠ 0 := by intro h; subst h; omega
      have hm_even : 2 ∣ m := by
        rw [Nat.odd_iff] at hr_odd hqi_odd
        have hrm : (r * m) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · exact Nat.dvd_of_mod_eq_zero hm0
        · have : (r * m) % 2 = 1 := by rw [Nat.mul_mod, hr_odd, hm1]
          omega
      have hm2 : 2 ≤ m := by rcases hm_even with ⟨u, rfl⟩; omega
      have hm' : q ^ i = r * m + 1 := by omega
      have hmul2 : 2 * r ≤ r * m := by rw [Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r hm2
      omega
    have h1183 : 1183 * r ^ 2 * q ^ i ≤ 9375 * (q ^ i + r ^ 2 - 1) := by
      have hmul : 1183 * n * (r ^ 2 * q ^ i) ≤ 9375 * n * (q ^ i + r ^ 2 - 1) := by
        calc 1183 * n * (r ^ 2 * q ^ i) ≤ 9375 * k * (r ^ 2 * q ^ i) :=
              Nat.mul_le_mul_right _ hrat
          _ = 9375 * (k * r ^ 2 * q ^ i) := by ring
          _ ≤ 9375 * (n * (q ^ i + r ^ 2 - 1)) := Nat.mul_le_mul_left 9375 hineq
          _ = 9375 * n * (q ^ i + r ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    have h1183' : 1183 * r ^ 2 * q ^ i ≤ 9375 * (q ^ i + r ^ 2) := by omega
    have hr2 : 289 ≤ r ^ 2 := by nlinarith only [hr17]
    have hqi35 : 35 ≤ q ^ i := by omega
    nlinarith only [h1183', hr2, hqi35]
  have hno_in : ∀ p, ¬ HasArrowArith n k p r := by
    intro p ⟨hp, _, hpn, _, _, i, hi, _, hdvd, hineq⟩
    have hp_odd : Odd p := odd_of_dvd hpn hodd
    have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at hp_odd; omega
    have hri_ge : r ≤ r ^ i := Nat.le_self_pow (by omega) r
    have h1183 : 1183 * p ^ 2 * r ^ i ≤ 9375 * (r ^ i + p ^ 2 - 1) := by
      have hmul : 1183 * n * (p ^ 2 * r ^ i) ≤ 9375 * n * (r ^ i + p ^ 2 - 1) := by
        calc 1183 * n * (p ^ 2 * r ^ i) ≤ 9375 * k * (p ^ 2 * r ^ i) :=
              Nat.mul_le_mul_right _ hrat
          _ = 9375 * (k * p ^ 2 * r ^ i) := by ring
          _ ≤ 9375 * (n * (r ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left 9375 hineq
          _ = 9375 * n * (r ^ i + p ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    by_cases hp3_eq : p = 3
    · subst hp3_eq
      have hri_le58 : r ^ i ≤ 58 := by omega
      have hi1 : i = 1 := by
        by_contra hne1
        have hr2_le : r ^ 2 ≤ r ^ i := Nat.pow_le_pow_right hr.pos (by omega)
        nlinarith only [hr2_le, hr17, hri_le58]
      subst hi1; simp only [pow_one] at hdvd hri_le58
      have hmod : (r - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcases := prime_mod3_1_le_58 r hri_le58 hr hr17 hmod
      apply hnot'
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    · by_cases hp5_eq : p = 5
      · subst hp5_eq; omega
      · have hp7 : 7 ≤ p := by rw [Nat.odd_iff] at hp_odd; omega
        have h1183' : 1183 * p ^ 2 * r ^ i ≤ 9375 * (r ^ i + p ^ 2) := by omega
        have hp2 : 49 ≤ p ^ 2 := by nlinarith only [hp7]
        have hri17 : 17 ≤ r ^ i := by omega
        nlinarith only [h1183', hp2, hri17]
  have hiso := (M.valid_isolated n k r hodd hv hcop hr hrn hno_out hno_in).2
  unfold nonabelianBoundArith at hiso
  have hmul_le : k * r ^ 3 ≤ n * (r * r + r - 1) := by
    have := Nat.mul_le_mul_right (r ^ 3) hiso
    exact le_trans this (Nat.div_mul_le_self _ _)
  have h1183r : 1183 * r ^ 3 ≤ 9375 * (r * r + r - 1) := by
    have hmul : 1183 * n * r ^ 3 ≤ 9375 * n * (r * r + r - 1) := by
      calc 1183 * n * r ^ 3 ≤ 9375 * k * r ^ 3 := Nat.mul_le_mul_right _ hrat
        _ = 9375 * (k * r ^ 3) := by ring
        _ ≤ 9375 * (n * (r * r + r - 1)) := Nat.mul_le_mul_left 9375 hmul_le
        _ = 9375 * n * (r * r + r - 1) := by ring
    nlinarith only [hmul, hn1]
  have hr3_eq : r ^ 3 = r * r * r := by ring
  rw [hr3_eq] at h1183r
  have h1183r' : 1183 * (r * r * r) ≤ 9375 * (r * r + r) := by omega
  nlinarith only [h1183r', hr17]

def checkSmoothPow (vt : VTree) (goRest : Nat → List (Nat × Nat) → Bool) (p : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _ => false
  | fuel + 1, v, e, fs =>
    if Nat.ble 344065 v then true
    else
      let fs' := if Nat.beq e 0 then fs else (p, e) :: fs
      if goRest v fs' then checkSmoothPow vt goRest p fuel (Nat.mul v p) (Nat.add e 1) fs else false

def checkAllSmooth (vt : VTree) : List Nat → Nat → List (Nat × Nat) → Bool
  | [], cur, fs =>
    if Nat.ble 300000 cur && Nat.beq (Nat.mod cur 6) 3 then
      checkOrderWithFs vt cur fs
    else true
  | p :: ps, cur, fs =>
    checkSmoothPow vt (checkAllSmooth vt ps) p 14 cur 0 fs

theorem checkSmoothPow_sound (vt : VTree) (goRest : Nat → List (Nat × Nat) → Bool) (p : Nat)
    (hp : 1 ≤ p) :
    ∀ fuel v e fs j,
      checkSmoothPow vt goRest p fuel v e fs = true →
      j < fuel →
      v * p ^ j ≤ 344064 →
      goRest (v * p ^ j) (if e + j = 0 then fs else (p, e + j) :: fs) = true
  | 0, _, _, _, _, _, hj, _ => by omega
  | fuel + 1, v, e, fs, j, hchk, hj, hle => by
    simp only [checkSmoothPow] at hchk
    have hv_le : v ≤ 344064 := le_trans (Nat.le_mul_of_pos_right v (Nat.pow_pos (by omega))) hle
    have hble_f : Nat.ble 344065 v = false := by
      cases hb : Nat.ble 344065 v
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    rw [hble_f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hgo : goRest v (if Nat.beq e 0 then fs else (p, e) :: fs) = true := by
      cases hg : goRest v (if Nat.beq e 0 then fs else (p, e) :: fs)
      · rw [hg] at hchk; simp at hchk
      · rfl
    rw [hgo] at hchk; simp only [↓reduceIte] at hchk
    cases j with
    | zero =>
      simpa [Nat.beq_eq] using hgo
    | succ j' =>
      have hmul : v * p ^ (j' + 1) = (v * p) * p ^ j' := by rw [Nat.pow_succ']; ring
      have ih := checkSmoothPow_sound vt goRest p hp fuel (v * p) (e + 1) fs j' hchk (by omega)
        (by rw [← hmul]; exact hle)
      rw [hmul]
      have hadd : e + (j' + 1) = e + 1 + j' := by omega
      rw [hadd]
      exact ih

theorem checkAllSmooth_sound (vt : VTree) :
    ∀ (ps : List ℕ) (cur : ℕ) (fs : List (ℕ × ℕ)) (m : ℕ),
      checkAllSmooth vt ps cur fs = true →
      ps.Pairwise (· > ·) →
      (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) →
      (∀ pe ∈ fs, ∀ p ∈ ps, p < pe.1) →
      IsFactorization cur fs →
      1 ≤ cur →
      1 ≤ m →
      cur * m ≤ 344064 →
      300000 ≤ cur * m →
      (cur * m) % 6 = 3 →
      (∀ r, r.Prime → r ∣ m → r ∈ ps) →
      ∃ fs', IsFactorization (cur * m) fs' ∧ checkOrderWithFs vt (cur * m) fs' = true
  | [], cur, fs, m, hchk, _, _, _, hfs, _, hm1, _, hge, h6, hsmooth => by
    have hm_eq : m = 1 := by
      by_contra hne1
      have hmp : m.minFac.Prime := Nat.minFac_prime hne1
      have := hsmooth m.minFac hmp (Nat.minFac_dvd m)
      simp at this
    subst hm_eq
    rw [mul_one] at hge h6 ⊢
    simp only [checkAllSmooth, nat_mod_eq] at hchk
    have h1 : Nat.ble 300000 cur = true := Nat.ble_eq.mpr hge
    have h2 : Nat.beq (cur % 6) 3 = true := by rw [Nat.beq_eq]; exact h6
    simp only [h1, h2, Bool.and_self, ↓reduceIte] at hchk
    exact ⟨fs, hfs, hchk⟩
  | p :: ps, cur, fs, m, hchk, hpairs, hpr, hlt_fs, hfs, hcur1, hm1, hle, hge, h6, hsmooth => by
    simp only [checkAllSmooth] at hchk
    have ⟨hp, hp3⟩ := hpr p (by simp)
    set j := m.factorization p
    set m' := m / p ^ j
    have hm_eq : m = p ^ j * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm0 : m' = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [hm0, mul_zero] at hm_eq; omega
    have hle_pj : cur * p ^ j ≤ 344064 := by
      have : cur * p ^ j ≤ cur * m := by
        rw [hm_eq, ← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ hm'_pos
      omega
    have hj_lt : j < 14 := by
      by_contra hjge
      have : 3 ^ 14 ≤ p ^ j := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hp3 j)
      have : 3 ^ 14 ≤ cur * p ^ j := le_trans this (Nat.le_mul_of_pos_left _ hcur1)
      omega
    have hgo := checkSmoothPow_sound vt (checkAllSmooth vt ps) p (by omega) 14 cur 0 fs j hchk hj_lt hle_pj
    simp only [Nat.zero_add] at hgo
    have hfs_next : IsFactorization (cur * p ^ j) (if j = 0 then fs else (p, j) :: fs) := by
      by_cases hj0 : j = 0
      · rw [hj0]; simpa using hfs
      · simp only [hj0, ↓reduceIte]
        have hfac_mul : (cur * p ^ j).factorization = cur.factorization + (p ^ j).factorization :=
          Nat.factorization_mul (by omega) (Nat.ne_of_gt (Nat.pow_pos hp.pos))
        have hpc_ndvd : ¬ p ∣ cur := fun hpc => by
          have := hlt_fs (p, cur.factorization p) (hfs.2.1 p hp hpc) p (by simp); omega
        have hfac_p : (cur * p ^ j).factorization p = j := by
          rw [hfac_mul, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpc_ndvd,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, zero_add]
        have hfac_other : ∀ q, q ≠ p → (cur * p ^ j).factorization q = cur.factorization q := by
          intro q hqp
          rw [hfac_mul, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
            Finsupp.single_eq_of_ne hqp, add_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro pe hpe
          simp only [List.mem_cons] at hpe
          rcases hpe with rfl | hpe
          · exact ⟨hp, by omega, hfac_p⟩
          · obtain ⟨hq, hqe, hqf⟩ := hfs.1 pe hpe
            have hlt := hlt_fs pe hpe p (by simp)
            exact ⟨hq, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
        · intro q hq hqmul
          by_cases hqp : q = p
          · subst hqp; simp [hfac_p]
          · have hqcur : q ∣ cur := (Nat.Coprime.dvd_of_dvd_mul_right
              ((hq.coprime_iff_not_dvd.mpr fun h => hqp ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqmul)
            rw [hfac_other q hqp]
            exact List.mem_cons_of_mem _ (hfs.2.1 q hq hqcur)
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hfs.2.2.1⟩
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨pe, hpe, rfl⟩
          exact hlt_fs pe hpe p (by simp)
        · simp only [List.map_cons, List.prod_cons]
          rw [hfs.2.2.2, Nat.mul_comm]
    have hlt_next : ∀ pe ∈ (if j = 0 then fs else (p, j) :: fs), ∀ q ∈ ps, q < pe.1 := by
      intro pe hpe q hq
      have hqp : q < p := (List.pairwise_cons.mp hpairs).1 q hq
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at hpe
        exact lt_trans hqp (hlt_fs pe hpe p (by simp))
      · simp only [hj0, ↓reduceIte, List.mem_cons] at hpe
        rcases hpe with rfl | hpe
        · exact hqp
        · exact lt_trans hqp (hlt_fs pe hpe p (by simp))
    have hsmooth' : ∀ r, r.Prime → r ∣ m' → r ∈ ps := by
      intro r hr hrm'
      have hrm : r ∣ m := dvd_trans hrm' (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
      have hmem := hsmooth r hr hrm
      simp only [List.mem_cons] at hmem
      rcases hmem with hrp | hmem
      · have hpm' : p ∣ m' := hrp ▸ hrm'
        have hcop_pm : Nat.Coprime p m' := Nat.coprime_ordCompl hp (by omega)
        have : p ∣ Nat.gcd p m' := Nat.dvd_gcd (dvd_refl p) hpm'
        rw [hcop_pm.gcd_eq_one] at this; exact absurd (Nat.dvd_one.mp this) hp.ne_one
      · exact hmem
    have hprod_eq : cur * p ^ j * m' = cur * m := by rw [hm_eq, Nat.mul_assoc]
    have ih := checkAllSmooth_sound vt ps (cur * p ^ j) (if j = 0 then fs else (p, j) :: fs) m'
      hgo (List.pairwise_cons.mp hpairs).2 (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
      hlt_next hfs_next (Nat.mul_pos hcur1 (Nat.pow_pos hp.pos)) hm'_pos
      (by rw [hprod_eq]; exact hle) (by rw [hprod_eq]; exact hge) (by rw [hprod_eq]; exact h6) hsmooth'
    rw [hprod_eq] at ih
    exact ih

theorem smooth_300k_ok : checkAllSmooth vTable [43, 37, 31, 19, 13, 11, 7, 5, 3] 1 [] = true := by
  decide +kernel

theorem excluded_300000_to_344064 (M : SieveModel) {n : ℕ}
    (hn1 : 300000 ≤ n) (hn2 : n ≤ 344064) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) : False := by
  have hsmooth := smooth_above_300000 M hn1 hn2 hn6 hcop hv
  have hfs1 : IsFactorization 1 [] := ⟨by simp, fun p hp h => absurd (Nat.dvd_one.mp h) hp.ne_one, by simp, by simp⟩
  have hps_pw : ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ).Pairwise (· > ·) := by decide +kernel
  have hps_pr : ∀ p ∈ ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ), p.Prime ∧ 3 ≤ p := by decide +kernel
  obtain ⟨fs', hfs', hchk⟩ := checkAllSmooth_sound vTable [43, 37, 31, 19, 13, 11, 7, 5, 3] 1 [] n
    smooth_300k_ok hps_pw hps_pr (by simp) hfs1 (le_refl 1) (by omega)
    (by omega) (by omega) (by simpa using hn6) hsmooth
  rw [one_mul] at hfs' hchk
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  exact checkOrderWithFs_sound M hodd (by omega) (by omega) hcop hfs' hv hchk

/-- **Main Section 4 Finite Sieve Theorem.**
Among all odd integers `262144 < n ≤ 442368` with `n ≡ 3 (mod 6)` and `gcd(n, n - 262144) = 1`,
any `n` admitting a `SieveModel` witness at `k = n - 262144` must be one of the 8 residual orders. -/
theorem sieve_262144 (M : SieveModel) (n : ℕ)
    (hn1 : 262144 < n) (hn2 : n ≤ 442368) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    n ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  by_cases h1 : n < 300000
  · exact excluded_below_300000 M hn1 h1 hn6 hcop hv
  · by_cases h2 : n ≤ 344064
    · exact False.elim (excluded_300000_to_344064 M (by omega) h2 hn6 hcop hv)
    · exact False.elim (excluded_above_344064 M (by omega) hn2 hn6 hcop hv)

/-! ## Section 8: Candidate-Row Enumerations (Sections 5.1, 5.2, 5.3) -/

def checkSingleRows (vt : VTree) (h x k : Nat) (allowed : List (Nat × Nat × Nat)) : Bool :=
  listAll (fun d =>
    let hd := Nat.div h d
    let step := Nat.div (Nat.sub x 1) d
    if Nat.ble (Nat.add (Nat.add h (Nat.mul step hd)) 1) k then true
    else
      match vt.lookup hd with
      | none => false
      | some sc =>
        sc.all fun c =>
          let prod := Nat.mul step c
          if Nat.ble k prod then true
          else
            let w := Nat.sub k prod
            if Nat.ble (Nat.add h 1) w then true
            else if !(inLiftBool vt 10 h d c w) then true
            else listAny (fun t => Nat.beq t.1 d && Nat.beq t.2.1 w && Nat.beq t.2.2 c) allowed)
    (divisorsOdd (Nat.gcd h (Nat.sub x 1)))

theorem checkSingleRows_sound (M : SieveModel) {h x k d w c : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hd_gcd : d ∣ Nat.gcd h (x - 1))
    (hvc : M.Valid (h / d) c) (hlift : M.ValidLift h d c w)
    (hk_eq : k = w + (x - 1) / d * c)
    (hchk : checkSingleRows vTable h x k allowed = true) :
    (d, w, c) ∈ allowed := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
  have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d c w hh_odd hlift)
  have hc_pl := M.valid_pos_le (h / d) c (odd_div_of_dvd hd_h hh_odd) hvc
  simp only [checkSingleRows, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
  have hd_step := listAll_iff.mp hchk d (mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd)
  have hmax : k ≤ h + (x - 1) / d * (h / d) := by
    rw [hk_eq]; exact Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hc_pl.2.1)
  have hmax_f : Nat.ble (h + (x - 1) / d * (h / d) + 1) k = false := by
    cases hb : Nat.ble (h + (x - 1) / d * (h / d) + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hmax_f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
  cases hlu : vTable.lookup (h / d) with
  | none => rw [hlu] at hd_step; contradiction
  | some sc =>
    rw [hlu] at hd_step
    have hc_step := NSet.all_true_of_mem hd_step (vTable_sound M (h / d) sc hlu c hvc)
    have hble_p : Nat.ble k ((x - 1) / d * c) = false := by
      cases hb : Nat.ble k ((x - 1) / d * c)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pl.1; omega
    have hw_sub : k - (x - 1) / d * c = w := by omega
    have hble_w : Nat.ble (h + 1) w = false := by
      cases hb : Nat.ble (h + 1) w
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pl.2.1; omega
    have hinl : inLiftBool vTable 10 h d c w = true :=
      inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hlift
    rw [hble_p] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    rw [hw_sub, hble_w, hinl] at hc_step
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hc_step
    obtain ⟨t, ht_mem, ht_eq⟩ := listAny_iff.mp hc_step
    rcases t with ⟨d', w', c'⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht_eq
    rcases ht_eq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ht_mem

def checkDoubleRows (vt : VTree) (h x y k : Nat) (symm : Bool)
    (allowed : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let ds := divisorsOdd (Nat.gcd h (Nat.sub x 1))
  let es := divisorsOdd (Nat.gcd h (Nat.sub y 1))
  listAll (fun d =>
    listAll (fun e =>
      if symm && Nat.ble (Nat.add e 1) d then true
      else
        listAll (fun z =>
          if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e) 0) then true
          else
            let s1 := Nat.div (Nat.sub x 1) d
            let s2 := Nat.div (Nat.sub y 1) e
            let s3 := Nat.div (Nat.mul (Nat.sub x 1) (Nat.sub y 1)) z
            let hz := Nat.div h z
            let hd := Nat.div h d
            let he := Nat.div h e
            let maxB := Nat.add h (Nat.mul s2 he)
            let maxAB := Nat.add maxB (Nat.mul s1 hd)
            let maxAll := Nat.add maxAB (Nat.mul s3 hz)
            if Nat.ble (Nat.add maxAll 1) k then true
            else
              match vt.lookup hz, vt.lookup hd, vt.lookup he with
              | some sc, some sa, some sb =>
                sc.all fun c =>
                  let t3 := Nat.mul s3 c
                  if Nat.ble k t3 then true
                  else
                    let rem1 := Nat.sub k t3
                    if Nat.ble (Nat.add maxAB 1) rem1 then true
                    else sa.all fun a =>
                      let t1 := Nat.mul s1 a
                      if Nat.ble rem1 t1 then true
                      else
                        let rem2 := Nat.sub rem1 t1
                        if Nat.ble (Nat.add maxB 1) rem2 then true
                        else if !(inLiftBool vt 10 hd (Nat.div z d) c a) then true
                        else sb.all fun b =>
                          let t2 := Nat.mul s2 b
                          if Nat.ble rem2 t2 then true
                          else
                            let w := Nat.sub rem2 t2
                            if Nat.ble (Nat.add h 1) w then true
                            else if !(inLiftBool vt 10 he (Nat.div z e) c b) then true
                            else if !(inLiftBool vt 10 h d a w) then true
                            else if !(inLiftBool vt 10 h e b w) then true
                            else listAny (fun r =>
                              Nat.beq r.1 d && Nat.beq r.2.1 e && Nat.beq r.2.2.1 z &&
                              Nat.beq r.2.2.2.1 w && Nat.beq r.2.2.2.2.1 a &&
                              Nat.beq r.2.2.2.2.2.1 b && Nat.beq r.2.2.2.2.2.2 c) allowed
              | _, _, _ => false) (divisorsOdd (Nat.gcd h (Nat.mul d e)))) es) ds

theorem checkDoubleRows_sound (M : SieveModel) {h x y k d e z w a b c : ℕ}
    {symm : Bool} {allowed : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hsymm : symm = true → d ≤ e)
    (hd_gcd : d ∣ Nat.gcd h (x - 1)) (he_gcd : e ∣ Nat.gcd h (y - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz_gcd : z ∣ Nat.gcd h (d * e))
    (hvc : M.Valid (h / z) c)
    (ha : M.ValidLift (h / d) (z / d) c a) (hb : M.ValidLift (h / e) (z / e) c b)
    (hwa : M.ValidLift h d a w) (hwb : M.ValidLift h e b w)
    (hk_eq : k = w + (x - 1) / d * a + (y - 1) / e * b + (x - 1) * (y - 1) / z * c)
    (hchk : checkDoubleRows vTable h x y k symm allowed = true) :
    (d, e, z, w, a, b, c) ∈ allowed := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have he_h : e ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
  have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgx_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgy_odd : Odd (Nat.gcd h (y - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgz_odd : Odd (Nat.gcd h (d * e)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
  have hhe_odd : Odd (h / e) := odd_div_of_dvd he_h hh_odd
  have hhz_odd : Odd (h / z) := odd_div_of_dvd hz_h hh_odd
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d a w hh_odd hwa)
  have ha_pl := M.valid_pos_le (h / d) a hhd_odd (M.valid_lift_valid _ _ _ _ hhd_odd ha)
  have hb_pl := M.valid_pos_le (h / e) b hhe_odd (M.valid_lift_valid _ _ _ _ hhe_odd hb)
  have hc_pl := M.valid_pos_le (h / z) c hhz_odd hvc
  have hd_mem := mem_divisorsOdd hgx_odd (pos_of_odd hgx_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) hd_gcd
  have he_mem := mem_divisorsOdd hgy_odd (pos_of_odd hgy_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) he_gcd
  have hz_mem := mem_divisorsOdd hgz_odd (pos_of_odd hgz_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) hz_gcd
  have hstep1 := listAll_iff.mp (listAll_iff.mp hchk d hd_mem) e he_mem
  have hsymm_f : (symm && Nat.ble (e + 1) d) = false := by
    cases symm
    · rfl
    · simp only [Bool.true_and]
      have hde := hsymm rfl
      cases h : Nat.ble (e + 1) d
      · rfl
      · have := Nat.le_of_ble_eq_true h; omega
  rw [hsymm_f] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
  have hstep2 := listAll_iff.mp hstep1 z hz_mem
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at hstep2
  have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
  have hze0 : Nat.beq (z % e) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
  rw [hzd0, hze0] at hstep2; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
  set s1 := (x - 1) / d
  set s2 := (y - 1) / e
  set s3 := (x - 1) * (y - 1) / z
  set maxB := h + s2 * (h / e)
  set maxAB := maxB + s1 * (h / d)
  set maxAll := maxAB + s3 * (h / z)
  have hle_B : w + s2 * b ≤ maxB := Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hb_pl.2.1)
  have hle_AB : w + s1 * a + s2 * b ≤ maxAB := by
    have := Nat.mul_le_mul_left s1 ha_pl.2.1; omega
  have hle_All : k ≤ maxAll := by
    have := Nat.mul_le_mul_left s3 hc_pl.2.1; omega
  have hmaxAll_f : Nat.ble (maxAll + 1) k = false := by
    cases h : Nat.ble (maxAll + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hmaxAll_f] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
  cases hlu_z : vTable.lookup (h / z) with
  | none => rw [hlu_z] at hstep2; contradiction
  | some sc =>
    cases hlu_d : vTable.lookup (h / d) with
    | none => rw [hlu_z, hlu_d] at hstep2; contradiction
    | some sa =>
      cases hlu_e : vTable.lookup (h / e) with
      | none => rw [hlu_z, hlu_d, hlu_e] at hstep2; contradiction
      | some sb =>
        rw [hlu_z, hlu_d, hlu_e] at hstep2
        have hstep_c := NSet.all_true_of_mem hstep2 (vTable_sound M (h / z) sc hlu_z c hvc)
        have hrem1 : k - s3 * c = w + s1 * a + s2 * b := by omega
        have hrem2 : w + s1 * a + s2 * b - s1 * a = w + s2 * b := by omega
        have hremw : w + s2 * b - s2 * b = w := by omega
        have h1 : Nat.ble k (s3 * c) = false := by
          cases h' : Nat.ble k (s3 * c)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h2 : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b) = false := by
          cases h' : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; omega
        rw [h1] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
        rw [hrem1, h2] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
        have hstep_a := NSet.all_true_of_mem hstep_c
          (vTable_sound M (h / d) sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha))
        have h3 : Nat.ble (w + s1 * a + s2 * b) (s1 * a) = false := by
          cases h' : Nat.ble (w + s1 * a + s2 * b) (s1 * a)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h4 : Nat.ble (maxB + 1) (w + s2 * b) = false := by
          cases h' : Nat.ble (maxB + 1) (w + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; omega
        have hin_a : inLiftBool vTable 10 (h / d) (z / d) c a = true :=
          inLiftBool_sound M vTable 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
            (Nat.div_dvd_div hdz hz_h) (fun t' _ => vTable_sound M t') ha
        rw [h3] at hstep_a; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_a
        rw [hrem2, h4, hin_a] at hstep_a
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hstep_a
        have hstep_b := NSet.all_true_of_mem hstep_a
          (vTable_sound M (h / e) sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb))
        have h5 : Nat.ble (w + s2 * b) (s2 * b) = false := by
          cases h' : Nat.ble (w + s2 * b) (s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h6 : Nat.ble (h + 1) w = false := by
          cases h' : Nat.ble (h + 1) w
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.2.1; omega
        have hin_b : inLiftBool vTable 10 (h / e) (z / e) c b = true :=
          inLiftBool_sound M vTable 10 hhe_odd (le_trans (Nat.div_le_self h e) hh_le)
            (Nat.div_dvd_div hez hz_h) (fun t' _ => vTable_sound M t') hb
        have hin_wa : inLiftBool vTable 10 h d a w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hwa
        have hin_wb : inLiftBool vTable 10 h e b w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le he_h (fun t' _ => vTable_sound M t') hwb
        rw [h5] at hstep_b; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_b
        rw [hremw, h6, hin_b, hin_wa, hin_wb] at hstep_b
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hstep_b
        obtain ⟨r, hr_mem, hr_eq⟩ := listAny_iff.mp hstep_b
        rcases r with ⟨d', e', z', w', a', b', c'⟩
        simp only [Bool.and_eq_true, Nat.beq_eq] at hr_eq
        rcases hr_eq with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact hr_mem

/-- Section 5.1 (order 263169): Single-summand Eq. (7) for `x = 19^2 = 361, h = 729` has no row. -/
theorem single_263169_false (M : SieveModel) (d w c : ℕ)
    (hd : d ∣ Nat.gcd 729 (361 - 1)) (hc : M.Valid (729 / d) c)
    (hw : M.ValidLift 729 d c w) (hk : 1025 = w + (361 - 1) / d * c) : False := by
  have hchk : checkSingleRows vTable 729 361 1025 [] = true := by decide +kernel
  have hmem := checkSingleRows_sound M (by decide) (by omega) hd hc hw hk hchk
  simp at hmem

/-- Section 5.1 (order 263169): Double-summand Eq. (8) for `x = y = 19, h = 729` forces one of
the 7 candidate rows `(d, e, z, w, a, b, c)` from `PROOF.md` §5.1. -/
theorem rows_263169 (M : SieveModel) (d e z w a b c : ℕ)
    (hde : d ≤ e) (hd : d ∣ Nat.gcd 729 (19 - 1)) (he : e ∣ Nat.gcd 729 (19 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 729 (d * e))
    (hc : M.Valid (729 / z) c)
    (ha : M.ValidLift (729 / d) (z / d) c a) (hb : M.ValidLift (729 / e) (z / e) c b)
    (hwa : M.ValidLift 729 d a w) (hwb : M.ValidLift 729 e b w)
    (hk : 1025 = w + (19 - 1) / d * a + (19 - 1) / e * b + (19 - 1) * (19 - 1) / z * c) :
    (d, e, z, w, a, b, c) ∈
      ([(3, 9, 9, 73, 51, 17, 17),
        (3, 9, 27, 73, 99, 17, 27),
        (3, 9, 27, 233, 99, 33, 11),
        (3, 9, 27, 41, 83, 81, 27),
        (3, 9, 27, 41, 99, 33, 27),
        (3, 9, 27, 137, 67, 81, 27),
        (3, 9, 27, 137, 83, 33, 27)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  have hchk : checkDoubleRows vTable 729 19 19 1025 true
      [(3, 9, 9, 73, 51, 17, 17),
       (3, 9, 27, 73, 99, 17, 27),
       (3, 9, 27, 233, 99, 33, 11),
       (3, 9, 27, 41, 83, 81, 27),
       (3, 9, 27, 41, 99, 33, 27),
       (3, 9, 27, 137, 67, 81, 27),
       (3, 9, 27, 137, 83, 33, 27)] = true := by decide +kernel
  exact checkDoubleRows_sound M (by decide) (by omega) (fun _ => hde)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk

/-- Section 5.2 (order 263655): Joint Eq. (8) for `x = 7, y = 31, h = 1215` forces the unique
row `(d, e, z, w, a, b, c) = (3, 3, 9, 31, 85, 21, 55)`. -/
theorem rows_263655 (M : SieveModel) (d e z w a b c : ℕ)
    (hd : d ∣ Nat.gcd 1215 (7 - 1)) (he : e ∣ Nat.gcd 1215 (31 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 1215 (d * e))
    (hc : M.Valid (1215 / z) c)
    (ha : M.ValidLift (1215 / d) (z / d) c a) (hb : M.ValidLift (1215 / e) (z / e) c b)
    (hwa : M.ValidLift 1215 d a w) (hwb : M.ValidLift 1215 e b w)
    (hk : 1511 = w + (7 - 1) / d * a + (31 - 1) / e * b + (7 - 1) * (31 - 1) / z * c) :
    (d, e, z, w, a, b, c) = (3, 3, 9, 31, 85, 21, 55) := by
  have hchk : checkDoubleRows vTable 1215 7 31 1511 false
      [(3, 3, 9, 31, 85, 21, 55)] = true := by decide +kernel
  have hmem := checkDoubleRows_sound M (by decide) (by omega) (fun h => Bool.noConfusion h)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk
  simpa using hmem

/-- Section 5.2 (order 269325): Joint Eq. (8) for `x = 7, y = 19, h = 2025` forces the unique
row `(d, e, z, w, a, b, c) = (3, 3, 9, 233, 99, 675, 225)`. -/
theorem rows_269325 (M : SieveModel) (d e z w a b c : ℕ)
    (hd : d ∣ Nat.gcd 2025 (7 - 1)) (he : e ∣ Nat.gcd 2025 (19 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 2025 (d * e))
    (hc : M.Valid (2025 / z) c)
    (ha : M.ValidLift (2025 / d) (z / d) c a) (hb : M.ValidLift (2025 / e) (z / e) c b)
    (hwa : M.ValidLift 2025 d a w) (hwb : M.ValidLift 2025 e b w)
    (hk : 7181 = w + (7 - 1) / d * a + (19 - 1) / e * b + (7 - 1) * (19 - 1) / z * c) :
    (d, e, z, w, a, b, c) = (3, 3, 9, 233, 99, 675, 225) := by
  have hchk : checkDoubleRows vTable 2025 7 19 7181 false
      [(3, 3, 9, 233, 99, 675, 225)] = true := by decide +kernel
  have hmem := checkDoubleRows_sound M (by decide) (by omega) (fun h => Bool.noConfusion h)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk
  simpa using hmem

/-- Section 5.3 (order 266625): Single-summand Eq. (7) for `x = 79, h = 3375` forces the unique
row `(d, w, c) = (3, 191, 165)`. -/
theorem rows_266625 (M : SieveModel) (d w c : ℕ)
    (hd : d ∣ Nat.gcd 3375 (79 - 1)) (hc : M.Valid (3375 / d) c)
    (hw : M.ValidLift 3375 d c w) (hk : 4481 = w + (79 - 1) / d * c) :
    (d, w, c) = (3, 191, 165) := by
  have hchk : checkSingleRows vTable 3375 79 4481 [(3, 191, 165)] = true := by decide +kernel
  have hmem := checkSingleRows_sound M (by decide) (by omega) hd hc hw hk hchk
  simpa using hmem

end Kourovka2052

end
