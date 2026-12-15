import Checker

namespace Homogeneous

def Row.neighbours (r : Row) : List Nat := [r.x, r.y, r.z]

def Adj (rows : List Row) (x y : Nat) : Prop :=
  ∃ r ∈ rows, r.center = x ∧ y ∈ r.neighbours

instance (rows : List Row) (x y : Nat) : Decidable (Adj rows x y) := by
  unfold Adj
  infer_instance

/-- One complete row per vertex, with three distinct, in-range,
loop-free neighbours and a reverse incidence for every edge. -/
def SimpleCubic (rows : List Row) (n : Nat) : Prop :=
  0 < n ∧ rows.map Row.center = List.range n ∧
  ∀ r ∈ rows, r.neighbours.Nodup ∧
    ∀ x ∈ r.neighbours, x < n ∧ x ≠ r.center ∧ Adj rows x r.center

instance (rows : List Row) (n : Nat) : Decidable (SimpleCubic rows n) := by
  unfold SimpleCubic
  infer_instance

abbrev Link := Nat × Nat

def Survives (removed edge : Link) : Prop :=
  edge ≠ removed ∧ (edge.2, edge.1) ≠ removed

instance (removed edge : Link) : Decidable (Survives removed edge) := by
  unfold Survives
  infer_instance

/-- Reachability from vertex zero without using either orientation of removed. -/
inductive Reached (rows : List Row) (removed : Link) : Nat → Prop where
  | start : Reached rows removed 0
  | step {x y : Nat} : Reached rows removed x → Adj rows x y →
      Survives removed (x, y) → Reached rows removed y

def Spans (rows : List Row) (removed : Link) : Prop :=
  ∀ r ∈ rows, Reached rows removed r.center

def Robust (rows : List Row) : Prop :=
  Spans rows (0, 0) ∧ ∀ r ∈ rows, ∀ w ∈ r.neighbours, Spans rows (r.center, w)

def grows (rows : List Row) (seen : List Nat) : List Link → Bool
  | [] => rows.all (fun r => seen.contains r.center)
  | (x,y) :: more =>
    seen.contains x && decide (Adj rows x y) && grows rows (y :: seen) more

theorem reached_all (rows : List Row) (removed : Link) (seen : List Nat) (links : List Link)
    (start : ∀ x ∈ seen, Reached rows removed x)
    (ok : grows rows seen links = true)
    (avoid : ∀ e ∈ links, Survives removed e) : Spans rows removed := by
  induction links generalizing seen with
  | nil =>
    simp [grows] at ok
    exact fun r hr => start _ (ok r hr)
  | cons p tail ih =>
    obtain ⟨x, y⟩ := p
    simp [grows] at ok
    have reach : Reached rows removed y :=
      .step (start x ok.1.1) ok.1.2 (avoid _ (by simp))
    apply ih (y :: seen) _ ok.2
    · exact fun e he => avoid e (List.mem_cons_of_mem _ he)
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact h.symm ▸ reach
      · exact start _ h

def Handles (trees : List (List Link)) (removed : Link) : Prop :=
  ∃ t ∈ trees, ∀ e ∈ t, Survives removed e

instance (trees : List (List Link)) (removed : Link) : Decidable (Handles trees removed) := by
  unfold Handles
  infer_instance

def Certified (rows : List Row) (trees : List (List Link)) : Prop :=
  (∀ t ∈ trees, grows rows [0] t = true) ∧
  Handles trees (0,0) ∧ ∀ r ∈ rows, ∀ w ∈ r.neighbours, Handles trees (r.center, w)

instance (rows : List Row) (trees : List (List Link)) :
    Decidable (Certified rows trees) := by
  unfold Certified
  infer_instance

theorem certified_robust (rows : List Row) (trees : List (List Link))
    (ok : Certified rows trees) : Robust rows := by
  have reach (e : Link) (h : Handles trees e) : Spans rows e := by
    obtain ⟨t, ht, witness⟩ := h
    apply reached_all rows e [0] t _ (ok.1 t ht) witness
    intro x hx
    simp at hx
    exact hx.symm ▸ Reached.start
  exact ⟨reach _ ok.2.1, fun r hr w hw => reach _ (ok.2.2 r hr w hw)⟩

#print axioms certified_robust

end Homogeneous
