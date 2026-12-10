import Submission.Grid29.SquareRefuter
import Submission.Geo29.Shell22Join

/-! # No dense open family of five disjoint unit-independent hues in the plane -/
namespace GridContradiction10
open Set Function

/-- The shell join controls the true edge-component graph; the grid forces a cycle in it.
Both graphs use the limiting exact dyads, not all pairs of intersecting hue supports. -/
theorem no_dense_open (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hdis : Pairwise (Disjoint on O)) (hind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) : False := by
  let C : Shell20.Cover (Fin 5) := ⟨O, ho, hind, Topo5.covers_of_dense hd⟩
  have h4 := Shell22Join.noSquare4 C
  apply Piece17.no_open_of_grid Topo16.squareRefuter C.O C.opn C.cov C.ind C.Γ (Topo5.edge_closed C.O)
    (fun p => ((Shell22Join.pure C hdis).active_connected p).preconnected)
    (fun _ hQ => Shell22Join.finite_cyclic C hdis h4 hQ)
  intro p
  have e : Piece17.armGraph univ C.Γ p = Shell22Join.arms C p := by
    ext a b
    change (∃ q ∈ connectedComponentIn (univ ∩ {x | (C.Γ x).Adj a b}) p, q ≠ p) ↔
      ∃ q ∈ connectedComponentIn {x | (C.Γ x).Adj a b} p, q ≠ p
    rw [univ_inter]
  rw [e]
  exact Shell22Join.arm_forest C hdis h4 p

end GridContradiction10
