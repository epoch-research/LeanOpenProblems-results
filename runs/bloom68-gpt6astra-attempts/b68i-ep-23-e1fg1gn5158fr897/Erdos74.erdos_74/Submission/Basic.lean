import FormalConjecturesUtil

/-! Elementary interfaces for finite edge bipartization and bounded neighborhoods. -/
namespace Erdos74Proof

universe u
variable {V : Type u}

/-- The induced graph, with vertices outside the indicated set left isolated. -/
def restrict (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.irrefl h.1

@[simp] theorem restrict_adj (G : SimpleGraph V) (A : Set V) (x y : V) :
    (restrict G A).Adj x y ↔ G.Adj x y ∧ x ∈ A ∧ y ∈ A := Iff.rfl

theorem restrict_le (G : SimpleGraph V) (A : Set V) : restrict G A ≤ G :=
  fun _ _ h => h.1

theorem restrict_mono {G H : SimpleGraph V} {A B : Set V}
    (hGH : G ≤ H) (hAB : A ⊆ B) : restrict G A ≤ restrict H B :=
  fun _ _ h => ⟨hGH h.1, hAB h.2.1, hAB h.2.2⟩

/-- A closed neighborhood. Extended distance correctly excludes disconnected vertices. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) : Prop :=
  ∃ s ∈ S, G.edist s x ≤ (r : ℕ∞)

/-- A set meeting all monochromatic edges of a binary assignment. -/
def DefectCover (G : SimpleGraph V) (h : V → Bool) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → h x = h y → x ∈ S ∨ y ∈ S

/-- At most `k` edge deletions suffice for a binary coloring. -/
def EdgeBudget (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    (G.deleteEdges (D : Set (Sym2 V))).Colorable 2

/-- A proper coloring, without requiring a particular color type. -/
def Proper {C : Type*} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → c x ≠ c y

end Erdos74Proof
