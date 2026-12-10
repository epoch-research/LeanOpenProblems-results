import Submission.RouteInit
import Submission.RouteOrbits
import Submission.TrailBound

/-! # A linear cycle-and-edge decomposition for bipartite graphs -/

namespace EGBip
open SimpleGraph EGCyclePacking

open Classical in
/-- Even-degree bipartite graphs split into at most `n` cycles. -/
theorem bounded_even_bip {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : ∀ x, Even (G.degree x)) (χ : V → Bool)
    (hχ : ∀ x y, G.Adj x y → χ x ≠ χ y) : Bounded G (Fintype.card V) := by
  classical
  letI : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨R, hb⟩ := exists_route G heven
  exact (route_bound_of_trail G R fun p hp ↦ trail_bound_of_bip χ hχ p hp).mono hb

open Classical in
/-- Bipartite graphs split into at most `2 n` cycles and edges, using a parity forest. -/
theorem bounded_bip {V : Type*} [Fintype V] (G : SimpleGraph V) (χ : V → Bool)
    (hχ : ∀ x y, G.Adj x y → χ x ≠ χ y) : Bounded G (2 * Fintype.card V) := by
  classical
  obtain ⟨H, hle, he, hR⟩ := exists_even_part G
  have h := (bounded_even_bip H he χ (fun x y hxy ↦ hχ x y (hle hxy))).sup
    (H := G \ H) disjoint_sdiff_self_right ((show Bounded (G \ H) _ from exists_edge_decomp _).mono hR)
  rwa [sup_sdiff_self, sup_of_le_right hle, ← two_mul] at h

end EGBip
