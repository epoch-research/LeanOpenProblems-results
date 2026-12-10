import Mathlib

/-! # Rectangular bookkeeping for four-star wires

An arm is encoded by the pair `((u,v),(x,y))`, with endpoints `u∈P`,`v∈Q`
and three successive flags `u--y--x--v`. The shores are ultimately disjoint.
`loArms` caps the two ranks of the same-shore two-step pairs in the *rectangle*,
not in the original graph.
-/

namespace Erdos713.WireRect

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

abbrev nb (W : Finset V) (v : V) := W.filter (G.Adj v)
abbrev rank (W : Finset V) (x y : V) := ((nb G W x) ∩ (nb G W y)).card
abbrev e (P Q : Finset V) := G.interedges P Q

def arms (P Q : Finset V) : Finset ((V × V) × (V × V)) :=
  ((P ×ˢ Q) ×ˢ (e G P Q)).filter
    fun a ↦ a.1.1 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧ G.Adj a.1.1 a.2.2 ∧ G.Adj a.2.1 a.1.2

noncomputable def loArms (P Q : Finset V) (capP capQ : ℝ) := (arms G P Q).filter
  fun a ↦ (rank G Q a.1.1 a.2.1 : ℝ) ≤ capP ∧ (rank G P a.1.2 a.2.2 : ℝ) ≤ capQ

/-- The `R` rectangle inequality, in squared form for polynomial bookkeeping. -/
def IsCapped (C : ℝ) (P Q : Finset V) : Prop :=
  ∀ A ⊆ P, ∀ B ⊆ Q, ((e G A B).card : ℝ)^2 ≤
    C^2 * (max (A.card:ℝ) (B.card:ℝ))^2 * min (A.card:ℝ) (B.card:ℝ)

omit [DecidableEq V] in
lemma IsCapped.mono {C : ℝ} {P Q P' Q' : Finset V} (h : IsCapped G C P Q)
    (hp : P' ⊆ P) (hq : Q' ⊆ Q) : IsCapped G C P' Q' :=
  fun A hA B hB ↦ h A (hA.trans hp) B (hB.trans hq)

lemma mem_arms {P Q : Finset V} {u v x y : V} : ((u,v),(x,y)) ∈ arms G P Q ↔
    u∈P ∧ v∈Q ∧ x∈P ∧ y∈Q ∧ G.Adj x y ∧ u≠x ∧ v≠y ∧ G.Adj u y ∧ G.Adj x v := by
  simp [arms, Rel.mem_interedges_iff, SimpleGraph.interedges, and_assoc]

end Erdos713.WireRect
