/-
A small certificate checker for two colours on every open neighbourhood.
The labels have arbitrary type. No computable equality on them is needed.
-/
namespace Homogeneous

universe u

structure Row where
  center : Nat
  x : Nat
  y : Nat
  z : Nat

def Two {α : Type u} (x y z : α) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ t, (t = x ∨ t = y ∨ t = z) ↔ (t = a ∨ t = b)

def Star {α : Type u} (c : Nat → α) (r : Row) : Prop :=
  c r.center ≠ c r.x ∧ c r.center ≠ c r.y ∧ c r.center ≠ c r.z ∧
  Two (c r.x) (c r.y) (c r.z)

def Solves {α : Type u} (c : Nat → α) (rows : List Row) : Prop :=
  ∀ r ∈ rows, Star c r

theorem Two.pair {α : Type u} {x y z : α} (e : Two x y z) :
    x = y ∨ x = z ∨ y = z := by
  obtain ⟨a, b, _, h⟩ := e
  have hx := (h x).mp (.inl rfl)
  have hy := (h y).mp (.inr (.inl rfl))
  have hz := (h z).mp (.inr (.inr rfl))
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases hz with hz | hz <;> simp [hx, hy, hz]

theorem Two.different {α : Type u} {x y z : α} (e : Two x y z) :
    ¬ (x = y ∧ y = z) := by
  obtain ⟨a, b, ab, h⟩ := e
  rintro ⟨xy, yz⟩
  have ha := (h a).mpr (.inl rfl)
  have hb := (h b).mpr (.inr rfl)
  simp [xy, yz] at ha hb
  exact ab (ha.trans hb.symm)

/-- The equal pair plus the requirement that the third neighbour differ
is equivalent to using exactly two colours. -/
theorem two_iff {α : Type u} {x y z : α} :
    Two x y z ↔ (x = y ∨ x = z ∨ y = z) ∧ ¬ (x = y ∧ y = z) := by
  constructor
  · intro h
    exact ⟨h.pair, h.different⟩
  · rintro ⟨h, p⟩
    rcases h with q | q | q
    · subst y
      exact ⟨x, z, fun e => p ⟨rfl, e⟩, fun t => by simp⟩
    · subst z
      refine ⟨x, y, fun e => p ⟨e, e.symm⟩, ?_⟩
      intro t
      constructor
      · rintro (a | b | a)
        · exact .inl a
        · exact .inr b
        · exact .inl a
      · rintro (a | b)
        · exact .inl a
        · exact .inr (.inl b)
    · subst z
      exact ⟨x, y, fun e => p ⟨e, rfl⟩, fun t => by simp⟩

#print axioms two_iff

def substitute (a b t : Nat) : Nat := if t = b then a else t

def merge (a b : Nat) (r : Row) : Row :=
  ⟨substitute a b r.center, substitute a b r.x,
   substitute a b r.y, substitute a b r.z⟩

theorem Solves.merge_eq {α : Type u} {c : Nat → α} {rows : List Row}
    {a b : Nat} (h : Solves c rows) (e : c a = c b) :
    Solves c (rows.map (merge a b)) := by
  have same (t : Nat) : c (substitute a b t) = c t := by
    unfold substitute
    split
    · next ht => rw [ht, e]
    · rfl
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  simpa only [Star, merge, same] using h s hs

inductive Tree where
  | dead (index : Nat)
  | fork (index : Nat) (xy xz yz : Tree)

def violation (r : Row) : Bool :=
  (r.center == r.x) || (r.center == r.y) || (r.center == r.z) ||
    ((r.x == r.y) && (r.y == r.z))

def checks : Tree → List Row → Bool
  | .dead i, rows =>
    match rows[i]? with
    | none => false
    | some r => violation r
  | .fork i a b d, rows =>
    match rows[i]? with
    | none => false
    | some r =>
      checks a (rows.map (merge r.x r.y)) &&
      checks b (rows.map (merge r.x r.z)) &&
      checks d (rows.map (merge r.y r.z))

theorem sound {α : Type u} (t : Tree) (rows : List Row)
    (ok : checks t rows = true) (c : Nat → α) : ¬ Solves c rows := by
  intro h
  induction t generalizing rows with
  | dead i =>
    cases get : rows[i]? with
    | none => simp [checks, get] at ok
    | some r =>
      obtain ⟨hx, hy, hz, two⟩ := h r (List.mem_of_getElem? get)
      simp [checks, get, violation] at ok
      rcases ok with ((ex | ey) | ez) | ⟨p, q⟩
      · exact hx (congrArg c ex)
      · exact hy (congrArg c ey)
      · exact hz (congrArg c ez)
      · exact two.different ⟨congrArg c p, congrArg c q⟩
  | fork i a b d ha hb hd =>
    cases get : rows[i]? with
    | none => simp [checks, get] at ok
    | some r =>
      obtain ⟨_, _, _, two⟩ := h r (List.mem_of_getElem? get)
      simp [checks, get] at ok
      rcases two.pair with xy | xz | yz
      · exact ha _ ok.1.1 (h.merge_eq xy)
      · exact hb _ ok.1.2 (h.merge_eq xz)
      · exact hd _ ok.2 (h.merge_eq yz)

#print axioms sound

end Homogeneous
