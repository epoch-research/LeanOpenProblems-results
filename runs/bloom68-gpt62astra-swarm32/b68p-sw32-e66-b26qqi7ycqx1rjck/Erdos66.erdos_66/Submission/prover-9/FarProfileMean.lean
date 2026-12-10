import Submission.FarProfile

/-! # Weighted mean on a far slab -/

open Finset Real

namespace Erdos66.Roll.FarProfile
open FarBounds FarSlices

/-- The two endpoint weights on a piece incur only the common stage-pair cost. -/
lemma mean {c : Chart} {k n : ℕ} {K X : ℝ} (H : Profile c k n K X)
    (S : Finset ℕ) (hs : Domain c k n S) (i : ℕ) (hi : i ∈ range (k-1))
    (h : ℕ) (hh : h ∈ admissible c n i) (j : ℕ) (hj : j ∈ recent k) :
    ∑ a ∈ piece c S n i h j, w c a * w c (n-a) ≤
      (16 * Real.log n * X) * √((max (start c i h) (c.place (c.hi j)) : ℕ) / (n : ℝ)) := by
  let T := piece c S n i h j
  let M := start c i h
  let R := √((max M (c.place (c.hi j)) : ℕ) / (n : ℝ))
  have hik := prev_le hi
  have hcost := H.cost i hik j (recent_le hj)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 2).trans H.cap
  have hX : 0 ≤ X := (pow_nonneg hK _).trans hcost
  have hL := FarProfile.log_nonneg H
  have hR : 0 ≤ R := sqrt_nonneg _
  -- Apply the normalized count to this same finite piece, at t = 2^h.
  have hcount := FarCounts.mean c i j n (2^h) K H.cap
    (fun l hl => H.localCap l (hl.trans hik)) (by positivity) (pow_le_rad hh)
    ((by decide : 0 < 3).trans_le H.nge) T (fun _ ha => hbound hs ha)
    (fun _ ha => (loc H hs (mem_piece c ha).1).1)
    (fun _ ha => valid₁ hs (mem_piece c ha).1 (mem_piece c ha).2.1)
    (fun _ ha => valid₂ hs (mem_piece c ha).1 (mem_piece c ha).2.2.2)
  have hM : (M : ℝ) = (c.place i : ℝ) * ((2^h : ℕ) : ℝ) := by
    rw [show M = 2^h * c.place i from rfl, Nat.cast_mul, mul_comm]
  have hc : FarCounts.sat c i * FarCounts.sat c j * (T.card : ℝ) / (√(M : ℝ) * √(n : ℝ)) ≤
      X * R := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_right hcost hR)
    simpa only [R, Nat.cast_max, hM] using hcount
  calc
    ∑ a ∈ T, w c a * w c (n-a) ≤ T.card •
        ((2 * √(Real.log n / (M : ℝ)) * FarCounts.sat c i) *
         (4 * √(Real.log n / (n : ℝ)) * FarCounts.sat c j)) := by
      apply sum_le_card_nsmul
      intro a ha
      obtain ⟨haS, _, _, hstage⟩ := mem_piece c ha
      have hsmall := small_w H hs ha
      exact mul_le_mul hsmall (large_w H hs haS hstage) (FarActivity.model_pointWeight_nonneg ..)
        ((FarActivity.model_pointWeight_nonneg ..).trans hsmall)
    _ = 8 * Real.log n * (FarCounts.sat c i * FarCounts.sat c j * (T.card : ℝ) /
          (√(M : ℝ) * √(n : ℝ))) := by
      simp only [nsmul_eq_mul, Real.sqrt_div hL]
      simp only [div_eq_mul_inv, mul_inv_rev]
      conv_rhs => rw [← Real.mul_self_sqrt hL]
      ring
    _ ≤ 8 * Real.log n * (X * R) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (8 * Real.log n * X) * R := (mul_assoc ..).symm
    _ ≤ (16 * Real.log n * X) * R := by gcongr; norm_num

end Erdos66.Roll.FarProfile
