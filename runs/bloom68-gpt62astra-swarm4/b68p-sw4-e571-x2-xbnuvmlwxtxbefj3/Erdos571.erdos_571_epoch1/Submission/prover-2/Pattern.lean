import Mathlib

namespace Erdos571

/-- Image of a template vertex in wing `i` of a rooted power. -/
def wing {R U I : Type} (i : I) : R ⊕ U → R ⊕ I × U :=
  Sum.map id (fun u => (i, u))

@[simp] theorem wing_inl {R U I : Type} (i : I) (r : R) : wing (U := U) i (.inl r) = .inl r := rfl
@[simp] theorem wing_inr {R U I : Type} (i : I) (u : U) : wing (R := R) i (.inr u) = .inr (i, u) := rfl

/-- Color every pair of vectors by a vector of field coordinates. In each color, no rooted
pattern of the prescribed size has arbitrarily many pairwise disjoint wings. Here the
orientations of the pattern edges can be arbitrary but agree between the wings. -/
def BoundedWings (r a b : ℕ) (ha : 0 < a) (K : Type) (B : ℕ)
    (col : (Fin b → K) → (Fin b → K) → Fin a → K) : Prop :=
  ∀ (I : Type) [Fintype I] (l h : Fin b → Fin r ⊕ Fin a)
    (z : Fin r ⊕ I × Fin a → Fin b → K) (c : Fin a → K),
    Function.Injective (fun p : I × Fin b =>
        (z (wing p.1 (l p.2)), z (wing p.1 (h p.2)))) →
    Function.Injective (fun i : I => z (.inr (i, ⟨0, ha⟩))) →
    (∀ i e, col (z (wing i (l e))) (z (wing i (h e))) = c) →
    Fintype.card I ≤ B

/-- A uniform fixed-pattern coloring bound over all sufficiently large extensions. -/
def HasWingColorings (r a b : ℕ) (ha : 0 < a) : Prop :=
  ∃ B M : ℕ, ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K],
    M < Fintype.card K → ∃ col, BoundedWings r a b ha K B col

/-- The graph formed from labelled edges in all wings of a rooted power. -/
def powerGraph {r a b : ℕ} (l h : Fin b → Fin r ⊕ Fin a) (t : ℕ) :
    SimpleGraph (Fin r ⊕ Fin t × Fin a) :=
  SimpleGraph.fromRel (fun x y => ∃ (i : Fin t) (e : Fin b), x = wing i (l e) ∧ y = wing i (h e))

end Erdos571
