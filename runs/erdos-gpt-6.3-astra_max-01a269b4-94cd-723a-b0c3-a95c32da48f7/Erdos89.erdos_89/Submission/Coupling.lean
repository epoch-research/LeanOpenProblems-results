import Submission.Weights

/-!
# Convex combination of incidence vectors

Taking `x` and `y` to be the coordinate vectors for points and for lengths gives a
single convex combination with uniform length and symmetrized point marginals.
-/

open Finset EuclideanGeometry
namespace Erdos89

theorem Critical.coupling {P : Finset ℝ²} (h : Critical P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ² → E) (y : ℝ → E) :
    (2 / (#P : ℝ)) • (∑ p ∈ P, x p) +
      (1 / (distinctDistances P : ℝ)) • (∑ d ∈ distanceSet P, y d) ∈
    convexHull ℝ ((fun e : ℝ² × ℝ² => x e.1 + x e.2 + y (dist e.1 e.2)) ''
      (P.offDiag : Set (ℝ² × ℝ²))) := by
  classical
  have hp := h.size
  have hn : 0 < (#P : ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have hd : 0 < (distinctDistances P : ℝ) := by
    exact_mod_cast distance_count_pos (show 2 ≤ #P by omega)
  let F := fun e : ℝ² × ℝ² => x e.1 + x e.2 + y (dist e.1 e.2)
  have hc := (P.offDiag.finite_toSet.image F).isCompact_convexHull ℝ
  by_contra hbad
  obtain ⟨L,t,ht,hL⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hc.isClosed hbad
  have he : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → L (x p) + L (x q) ≤ t - L (y (dist p q)) := by
    intro p hpp q hq hpq
    have hv := ht (F (p,q)) (subset_convexHull ℝ _ ⟨(p,q),
      mem_offDiag.mpr ⟨hpp,hq,hpq⟩,rfl⟩)
    apply le_sub_iff_add_le.mpr
    simpa [F] using hv.le
  have hu := h.sum_edge_bound (fun p => L (x p)) (fun d => t - L (y d)) he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← distinctDistances] at hu
  simp only [map_add, map_smul, map_sum, smul_eq_mul] at hL
  field_simp at hL
  linarith

end Erdos89
