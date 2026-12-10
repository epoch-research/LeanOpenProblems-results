import Submission.ExtremalFramework

/-!
# Subdivision with designated apex neighbours

The vertex model is shared with the rooted construction.  An edge is oriented
from the `false` class to the `true` class.  Its `k - 1` internal vertices are
indexed in that order.  The two apices are retained even when unused.
- We use *length* `k`, not `k` new vertices per edge.
- `S` selects old vertices adjacent to their colour's apex.
- `UniversalApexSubdivision` takes `S = Set.univ`.
- No choice of an ordering on the old vertex type is involved.
-/

namespace Turan

/-- A specified proper two-colouring. -/
def ProperBoolColor {V : Type*} (B : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, B.Adj x y → c x ≠ c y

/-- Each edge is recorded just once, from false to true. -/
def OrientedEdge {V : Type*} (B : SimpleGraph V) (c : V → Bool) :=
  {e : V × V // B.Adj e.1 e.2 ∧ c e.1 = false ∧ c e.2 = true}

instance {V : Type*} [Finite V] (B : SimpleGraph V) (c : V → Bool) :
    Finite (OrientedEdge B c) := inferInstanceAs (Finite {e : V × V // _})

noncomputable instance {V : Type*} [Finite V] (B : SimpleGraph V) (c : V → Bool) :
    Fintype (OrientedEdge B c) := Fintype.ofFinite _

/-- Two apices, old vertices, and the separately labelled edge interiors. -/
abbrev ApexVertex {V : Type*} (B : SimpleGraph V) (c : V → Bool) (k : ℕ) :=
  Bool ⊕ (V ⊕ (OrientedEdge B c × Fin (k - 1)))

namespace ApexVertex

variable {V : Type*} {B : SimpleGraph V} {c : V → Bool} {k : ℕ}

abbrev apex (b : Bool) : ApexVertex B c k := Sum.inl b
abbrev old (v : V) : ApexVertex B c k := Sum.inr (Sum.inl v)
abbrev internal (e : OrientedEdge B c) (i : Fin (k - 1)) : ApexVertex B c k :=
  Sum.inr (Sum.inr (e, i))

end ApexVertex

/-- The adjacency relation, with the two symmetric mixed cases written explicitly. -/
def ApexAdj {V : Type*} (B : SimpleGraph V) (c : V → Bool) (k : ℕ) (S : Set V) :
    ApexVertex B c k → ApexVertex B c k → Prop
  | .inl a, .inr (.inl v) => v ∈ S ∧ c v = a
  | .inr (.inl v), .inl a => v ∈ S ∧ c v = a
  | .inr (.inl u), .inr (.inl v) => k = 1 ∧ B.Adj u v
  | .inr (.inl v), .inr (.inr (e, i)) =>
      (v = e.val.1 ∧ i.val = 0) ∨ (v = e.val.2 ∧ i.val + 1 = k - 1)
  | .inr (.inr (e, i)), .inr (.inl v) =>
      (v = e.val.1 ∧ i.val = 0) ∨ (v = e.val.2 ∧ i.val + 1 = k - 1)
  | .inr (.inr (e, i)), .inr (.inr (f, j)) =>
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | _, _ => False

/-- Replace each edge by a path of length `k` and attach each designated old
vertex to the apex indexed by its colour.  The useful range is `1 ≤ k`. -/
def ApexSubdivision {V : Type*} (B : SimpleGraph V) (c : V → Bool) (k : ℕ)
    (S : Set V) : SimpleGraph (ApexVertex B c k) where
  Adj := ApexAdj B c k S
  symm := ⟨by
    intro x y
    rcases x with a | (v | ⟨e, i⟩) <;>
      rcases y with b | (w | ⟨f, j⟩) <;> simp only [ApexAdj]
    · exact id
    · exact id
    · exact id
    · exact id
    · exact fun h => ⟨h.1, h.2.symm⟩
    · exact id
    · exact id
    · exact id
    · exact fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x
    rcases x with a | (v | ⟨e, i⟩) <;> simp [ApexAdj]⟩

/-- All original vertices, including old roots, are joined to their apex. -/
abbrev UniversalApexSubdivision {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (k : ℕ) : SimpleGraph (ApexVertex B c k) := ApexSubdivision B c k Set.univ

@[simp] theorem apexSubdivision_apex_old {V : Type*} (B : SimpleGraph V)
    (c : V → Bool) (k : ℕ) (S : Set V) (a : Bool) (v : V) :
    (ApexSubdivision B c k S).Adj (ApexVertex.apex a) (ApexVertex.old v) ↔
      v ∈ S ∧ c v = a := Iff.rfl

@[simp] theorem apexSubdivision_old_old {V : Type*} (B : SimpleGraph V)
    (c : V → Bool) (k : ℕ) (S : Set V) (u v : V) :
    (ApexSubdivision B c k S).Adj (ApexVertex.old u) (ApexVertex.old v) ↔
      k = 1 ∧ B.Adj u v := Iff.rfl

/-- Enlarging the designated set only adds edges; the vertex type is unchanged. -/
theorem apexSubdivision_mono {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (k : ℕ) {S T : Set V} (h : S ⊆ T) :
    ApexSubdivision B c k S ≤ ApexSubdivision B c k T := by
  intro x y hxy
  rcases x with a | (v | ⟨e, i⟩) <;>
    rcases y with b | (w | ⟨f, j⟩) <;> simp only [ApexSubdivision, ApexAdj] at *
  all_goals first | exact hxy | exact ⟨h hxy.1, hxy.2⟩

/-- The rooted version is a (not necessarily induced) subgraph of the universal version. -/
theorem apexSubdivision_le_universal {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (k : ℕ) (S : Set V) :
    ApexSubdivision B c k S ≤ UniversalApexSubdivision B c k :=
  apexSubdivision_mono B c k (Set.subset_univ _)

/-- Exact vertex budget, including the two possibly unused apices. -/
@[simp] theorem card_apexVertex {V : Type*} [Fintype V] (B : SimpleGraph V)
    (c : V → Bool) (k : ℕ) :
    Fintype.card (ApexVertex B c k) =
      Fintype.card V + (k - 1) * Fintype.card (OrientedEdge B c) + 2 := by
  simp only [ApexVertex, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
  ring

/-- A boolean proper colour is a Mathlib bipartite colouring. -/
theorem ProperBoolColor.isBipartite {V : Type*} {B : SimpleGraph V} {c : V → Bool}
    (hc : ProperBoolColor B c) : B.IsBipartite := by
  let C : B.Coloring Bool := { toFun := c, map_rel' := fun h => hc h }
  simpa using C.colorable

/-- The parity of a distance from the false endpoint of an edge. -/
def subdivisionParity (n : ℕ) : Bool := if n % 2 = 0 then false else true

@[simp] theorem subdivisionParity_zero : subdivisionParity 0 = false := rfl
@[simp] theorem subdivisionParity_one : subdivisionParity 1 = true := rfl

theorem subdivisionParity_succ (n : ℕ) : subdivisionParity (n + 1) = !(subdivisionParity n) := by
  by_cases hn : n % 2 = 0
  · have hn' : (n + 1) % 2 ≠ 0 := by omega
    simp [subdivisionParity, hn, hn']
  · have hn' : (n + 1) % 2 = 0 := by omega
    simp [subdivisionParity, hn, hn']

theorem subdivisionParity_ne_succ (n : ℕ) : subdivisionParity n ≠ subdivisionParity (n + 1) := by
  rw [subdivisionParity_succ]
  cases subdivisionParity n <;> decide

/-- A proper colouring of the full construction, valid for odd and even `k`.
When `k` is even all original vertices have the same host colour. -/
def apexSubdivisionColor {V : Type*} (B : SimpleGraph V) (c : V → Bool) (k : ℕ) :
    ApexVertex B c k → Bool
  | .inl b => !(subdivisionParity k && b)
  | .inr (.inl v) => subdivisionParity k && c v
  | .inr (.inr (_, i)) => subdivisionParity (i.val + 1)

theorem apexSubdivisionColor_old_internal {V : Type*} (B : SimpleGraph V)
    (c : V → Bool) (k : ℕ) (v : V) (e : OrientedEdge B c) (i : Fin (k - 1))
    (h : (v = e.val.1 ∧ i.val = 0) ∨ (v = e.val.2 ∧ i.val + 1 = k - 1)) :
    (subdivisionParity k && c v) ≠ subdivisionParity (i.val + 1) := by
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · simp [e.property.2.1, hi]
  · simp only [e.property.2.2, Bool.and_true, hi]
    have hk : k - 1 + 1 = k := by omega
    exact (hk ▸ subdivisionParity_ne_succ (k - 1)).symm

/-- The designated-neighbour constructor is bipartite for every length, not
just odd subdivision lengths. -/
theorem apexSubdivisionColor_proper {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (hc : ProperBoolColor B c) (k : ℕ) (S : Set V) :
    ProperBoolColor (ApexSubdivision B c k S) (apexSubdivisionColor B c k) := by
  intro x y hxy
  rcases x with b | (v | ⟨e, i⟩) <;> rcases y with b' | (v' | ⟨e', i'⟩) <;>
    simp only [ApexSubdivision, ApexAdj] at hxy <;> simp only [apexSubdivisionColor]
  · rw [hxy.2]
    cases subdivisionParity k && b <;> decide
  · rw [hxy.2]
    cases subdivisionParity k && b' <;> decide
  · rcases hxy with ⟨rfl, hadj⟩
    simpa using hc hadj
  · exact apexSubdivisionColor_old_internal B c k v e' i' hxy
  · exact (apexSubdivisionColor_old_internal B c k v' e i hxy).symm
  · rcases hxy with ⟨_, hij | hji⟩
    · rw [← hij]
      exact subdivisionParity_ne_succ _
    · rw [← hji]
      exact (subdivisionParity_ne_succ _).symm

theorem apexSubdivision_isBipartite {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (hc : ProperBoolColor B c) (k : ℕ) (S : Set V) :
    (ApexSubdivision B c k S).IsBipartite :=
  (apexSubdivisionColor_proper B c hc k S).isBipartite

end Turan
