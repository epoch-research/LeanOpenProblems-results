import Submission.DensificationLower

/-!
# Fin-labelled exact witnesses

Relabel the explicit rooted-power graph by `Fin` without changing its
extremal number.  The resulting corollary retains the isomorphism to the
constructed graph and all of the structural hypotheses of the conditional
rooted-power transfer.
-/

open SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A finite bipartite graph with a given extremal exponent has an
isomorphic representative on `Fin` with the very same exponent. -/
theorem relabel_fin_theta (H : SimpleGraph W) (β : ℝ)
    (hbip : H.IsBipartite)
    (hTheta : Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ)^β)) :
    ∃ m : ℕ, ∃ H' : SimpleGraph (Fin m), Nonempty (H ≃g H') ∧ H'.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H' : ℝ))
        (fun n : ℕ => (n : ℝ)^β) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' := H.map e.toEmbedding
  have hiso : H ≃g H' := SimpleGraph.Iso.map e H
  have heq : (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) =
      (fun n : ℕ => (SimpleGraph.extremalNumber n H' : ℝ)) := by
    funext n
    rw [SimpleGraph.extremalNumber_congr_right hiso]
  refine ⟨Fintype.card W, H', ⟨hiso⟩, hbip.map e.toEmbedding, ?_⟩
  rw [← heq]
  exact hTheta

/-- The conditional balance-and-power transfer provides actual `Fin`-labelled
single forbidden graphs, isomorphic to the displayed reduced powers. -/
theorem balanced_rootedPower_transfer_fin
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t a b : ℕ)
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hcover : RootCover F U) (hbalanced : E571Greedy.BalancedDensity F U)
    (hUcard : U.card = a) (hFcard : F.edgeFinset.card = b)
    (ha : 0 < a) (hab : a ≤ b) (hroot : ∃ w, w ∉ U)
    (hno : ∀ w, ∃ w', F.Adj w w')
    (hsides : ∀ z : Bool, ∃ w ∈ U, c w ≠ z)
    (hupper : ∃ P : ℕ, ∀ p ≥ P,
      (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph F U p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P, ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      Nonempty ((E571RootedPower.graph (reduced F c U t) (oldSet U t) p) ≃g H) ∧
      H.IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) := by
  obtain ⟨P, hP, h⟩ := balanced_rootedPower_transfer F c U t a b hconn hc hcover
    hbalanced hUcard hFcard ha hab hroot hno hsides hupper
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hTheta⟩ := h p hp
  exact relabel_fin_theta _ _ hbip hTheta

end E571Densification
