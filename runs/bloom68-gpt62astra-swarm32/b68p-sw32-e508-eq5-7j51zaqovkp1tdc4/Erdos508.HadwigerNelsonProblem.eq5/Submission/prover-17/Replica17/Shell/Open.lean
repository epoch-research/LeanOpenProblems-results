import Submission.Replica17.Shell.Shell22Join
import Submission.Piece17.Open

/-! # The issued five-hue shell in the Piece17 interface

The graph throughout is `C.Γ`, the limiting-exact-dyad graph on the original hue
names. The arm graph tests the full edge domain, before any window restriction.
-/

namespace Replica17Shell
open Set Function

/-- The untruncated component in the two interfaces is the same component. -/
theorem armGraph_univ_eq (C : Shell20.Cover (Fin 5)) (p : ℂ) :
    Piece17.armGraph univ C.Γ p = Shell22Join.arms C p := by
  ext a b
  change (∃ q ∈ connectedComponentIn (univ ∩ Shell22Join.domain C a b) p, q ≠ p) ↔
    ∃ q ∈ connectedComponentIn (Shell22Join.domain C a b) p, q ≠ p
  rw [univ_inter]

/-- The four inputs for `no_open_of_grid`, on the actual hue graph rather than a
chosen spanning forest. No rank-four, separation or arm hypothesis is assumed. -/
theorem hue_graph_data (C : Shell20.Cover (Fin 5)) (hdis : Pairwise (Disjoint on C.O)) :
    (∀ i j, IsClosed {p | (C.Γ p).Adj i j}) ∧
    (∀ p, ((C.Γ p).induce {i | p ∈ closure (C.O i)}).Preconnected) ∧
    (∀ Q : Set ℂ, IsCompact Q → (Q ∩ {p | ¬(C.Γ p).IsAcyclic}).Finite) ∧
    ∀ p, (Piece17.armGraph univ C.Γ p).IsAcyclic := by
  have h4 := Shell22Join.noSquare4 C
  refine ⟨Topo5.edge_closed C.O, fun p ↦ ((Shell22Join.pure C hdis).active_connected p).preconnected,
    fun _ hQ ↦ Shell22Join.finite_cyclic C hdis h4 hQ, ?_⟩
  intro p
  rw [armGraph_univ_eq]
  exact Shell22Join.arm_forest C hdis h4 p

/-- A square refuter consumes the graph of any disjoint, unit-independent open
five-hue family with dense union. The square refuter is the only grid input. -/
theorem open_refuter_assuming_grid (grid : Piece17.SquareRefuter) (O : Fin 5 → Set ℂ)
    (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i)) (hdis : Pairwise (Disjoint on O))
    (hind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) : False := by
  let C : Shell20.Cover (Fin 5) := ⟨O, ho, hind, Topo5.covers_of_dense hd⟩
  obtain ⟨he, hconn, hcyc, harm⟩ := hue_graph_data C hdis
  exact Piece17.no_open_of_grid grid C.O C.opn C.cov C.ind C.Γ he hconn hcyc harm

end Replica17Shell

