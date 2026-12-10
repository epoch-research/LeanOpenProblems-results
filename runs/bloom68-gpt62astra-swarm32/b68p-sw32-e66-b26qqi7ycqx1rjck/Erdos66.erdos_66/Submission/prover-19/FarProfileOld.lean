import Submission.FarProfile

/-! # Weighted far-segment bound with a fixed left key -/

open Finset Real

namespace Erdos66.Roll.FarProfile
open FarBounds FarSlices

/-- On a fixed-left-key segment, the square-root place factor in the count is
canceled by the large endpoint's weight at the target scale. -/
lemma oldRow {c : Chart} {k n : ℕ} {K X : ℝ} (H : Profile c k n K X)
    (S : Finset ℕ) (hs : Domain c k n S) (u : Key) (hu : ∀ a ∈ S, c.inFiber u a)
    (i : ℕ) (hi : i ∈ range (k-1)) (j : ℕ) (hj : j ∈ recent k) :
    ∑ a ∈ FarSlices.segment c S n i j, w c (n-a) ≤ 4 * √(log n) * X := by
  let T := FarSlices.segment c S n i j
  change ∑ a ∈ T, w c (n-a) ≤ 4 * √(log n) * X
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 2).trans H.cap
  have hX : 0 ≤ X := (pow_nonneg hK _).trans (H.cost 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  rcases T.eq_empty_or_nonempty with hT | ⟨a, ha⟩
  · rw [hT, sum_empty]
    positivity
  · obtain ⟨haS, hai, _⟩ := mem_segment ha
    have hui : u.i = i := (c.stage_of_mem_fiber (hu a haS)).symm.trans hai
    have huk : u.i ≤ k := hui.le.trans (prev_le hi)
    have hjk := recent_le hj
    have hcount := FarCounts.oldStar c j n u K H.cap (fun l hl => H.localCap l (hl.trans huk)) T
      (fun _ hb => (loc H hs (mem_segment hb).1).1) (fun b hb => hu b (mem_segment hb).1)
      (fun _ hb => valid₂ hs (mem_segment hb).1 (mem_segment hb).2.2)
    have hroot : √(c.place (max (c.hi u.i) (c.hi j)) : ℝ) ≤ √(n : ℝ) :=
      sqrt_le_sqrt (Nat.cast_le.mpr (maxPlace_le H huk hjk))
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le H.nge)
    have hc : FarCounts.sat c j * (T.card : ℝ) / √(n : ℝ) ≤ X :=
      (div_le_iff₀ (sqrt_pos.2 hn)).mpr (hcount.trans
        (mul_le_mul (H.cost u.i huk j hjk) hroot (sqrt_nonneg _) hX))
    calc
      ∑ b ∈ T, w c (n-b) ≤ T.card • (4 * √(log n / (n : ℝ)) * FarCounts.sat c j) :=
        sum_le_card_nsmul _ _ _ fun _ hb => large_w H hs (mem_segment hb).1 (mem_segment hb).2.2
      _ = (4 * √(log n)) * (FarCounts.sat c j * (T.card : ℝ) / √(n : ℝ)) := by
        rw [nsmul_eq_mul, sqrt_div (FarProfile.log_nonneg H)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end Erdos66.Roll.FarProfile
