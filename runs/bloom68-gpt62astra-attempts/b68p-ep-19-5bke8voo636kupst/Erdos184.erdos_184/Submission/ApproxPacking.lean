import Submission.VertexStatement
import Submission.PathsCover
import Submission.ClusterAux
import Submission.ApproxPackingPaths
import Submission.ApproxPackingCounts

/-! # A linear-cost partial packing from vertex reserves

Use a stable partition at the parent scale `a = n^(-0.06)`. In a large part
close the path partition off the reserve; in a small part pack nothing.
In either case the part contributes at most `|A| * n^0.94` residual edges.
The crossing edges cost another `n^1.94` in the remainder.
-/

namespace EG
open Finset Filter ApproxPacking

/-- Vertex routing reserves imply a partial packing of cost at most `n`,
with at most `n^1.95` remaining edges for all sufficiently large `n`. -/
theorem approx_of_vertex_reserve (hReserve : VertexReserveClaim) : ApproxClaim := by
  classical
  refine ⟨1, ?_⟩
  have large : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop 2
  filter_upwards [hReserve, large.natCast_atTop, eventually_ge_atTop (1 : ℕ)] with n reserve slack hn
  intro S E hS hOn
  let a := (n : ℝ) ^ (-0.06 : ℝ)
  let b := (n : ℝ) ^ (0.94 : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have scale : (n : ℝ) * a = b := by
    dsimp only [a, b]
    rw [show (0.94 : ℝ) = 1 + (-0.06) by norm_num, Real.rpow_add hn0, Real.rpow_one]
  obtain ⟨P, dense, merge⟩ := ClusterAux.exists_stable E S a
  have partPack (A : Vert) (hA : A ∈ P.parts) :
      ∃ Z ⊆ inside E A, cost Z ≤ A.card ∧ ((inside E A \ Z).card : ℝ) ≤ A.card * b := by
    by_cases big : b ≤ (A.card : ℝ)
    · have hAn := (card_le_card (P.subset hA)).trans_eq hS
      obtain ⟨U, _, hU, route⟩ := reserve A E hAn big (dense A hA)
      obtain ⟨Z, hZ, covered, hc⟩ := pack_with_reserve (hOn.inside (A \ U)) route
      have sizeU : (U.card : ℝ) ≤ b := hU.trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAn) ha).trans_eq scale)
      refine ⟨Z, hZ, hc, ?_⟩
      calc
        _ ≤ (U.card : ℝ) * A.card := by exact_mod_cast card_residue_le covered
        _ ≤ b * A.card := mul_le_mul_of_nonneg_right sizeU (Nat.cast_nonneg _)
        _ = _ := mul_comm ..
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [sdiff_empty]
      exact (by exact_mod_cast card_inside_le E A : ((inside E A).card : ℝ) ≤ A.card * (A.card : ℝ)).trans
        (mul_le_mul_of_nonneg_left (not_le.mp big).le (Nat.cast_nonneg _))
  choose! Z sub costZ remZ using partPack
  obtain ⟨F, hFE, remF, costF⟩ := join_parts P Z sub costZ remZ
  refine ⟨F, hFE, ?_, ?_⟩
  · have cross := card_crossing_le P hOn ha merge
    rw [hS] at cross remF
    have hc : a * n * n = (n : ℝ) * b := by rw [← scale]; ring
    have volume : (n : ℝ) * b = (n : ℝ) ^ (1.94 : ℝ) := by
      dsimp only [b]
      rw [show (1.94 : ℝ) = 1 + 0.94 by norm_num, Real.rpow_add hn0, Real.rpow_one]
    calc
      _ ≤ (n : ℝ) * b + n * b := remF.trans (add_le_add (cross.trans_eq hc) le_rfl)
      _ = 2 * (n : ℝ) ^ (1.94 : ℝ) := by rw [volume, two_mul]
      _ ≤ (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (1.94 : ℝ) :=
        mul_le_mul_of_nonneg_right slack (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  · simpa [hS] using (Nat.cast_le.mpr costF : (cost (E \ F) : ℝ) ≤ S.card)

end EG
