import Submission.PowerCertificates

namespace Erdos571.Power

abbrev Pos (a d : ℕ) := Fin a ⊕ Fin d
abbrev Vec (a d : ℕ) (L : Type) := Pos a d → L
abbrev Tail (d : ℕ) (L : Type) := Fin d → L
abbrev Head (a : ℕ) (L : Type) := Fin a → L
abbrev Rule (a d : ℕ) (L : Type) := Vec a d L → Tail d L → Head a L
abbrev Vert (r a t : ℕ) := Fin r ⊕ (Fin t × Fin a)
abbrev EIdx (a d t : ℕ) := Fin t × Fin (a+d)

def strand {r a t : ℕ} (s : Fin t) : Fin r ⊕ Fin a → Vert r a t :=
  Sum.map id (fun u => (s,u))

/-- The power of a labelled template. Corresponding roots (the first summand)
are identified; each of the `t` copies has its own `a` other vertices. -/
def corePower {r a d : ℕ} (l h : Fin (a+d) → Fin r ⊕ Fin a) (t : ℕ) :
    SimpleGraph (Vert r a t) := SimpleGraph.fromEdgeSet (Set.range
      (fun e : EIdx a d t => s(strand e.1 (l e.2), strand e.1 (h e.2))))

/-- Polynomial-chart exclusion criterion. A large field-coordinate set contains
an injective `k`-tuple that no diagram with the specified vertex and edge
budgets can display. Edges are given by their left and right vertex labels. -/
def NoGrid {a d : ℕ} {L : Type} (r k D : ℕ) (f : Rule a d L) : Prop :=
  ∀ S : Finset L, D < S.card → ∃ z : Fin k → L,
    (∀ i, z i ∈ S) ∧ Function.Injective z ∧
    ∀ (A : Vert r a k → Vec a d L) (l h : EIdx a d k → Vert r a k)
      (obs : Fin k → Vert r a k) (j : Pos a d),
      Function.Injective (fun e => (A (l e), fun i => A (h e) (.inr i))) →
      (∀ e i, A (h e) (.inl i) = f (A (l e)) (fun w => A (h e) (.inr w)) i) →
      ¬ ∀ i, A (obs i) j = z i

end Erdos571.Power
