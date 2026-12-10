import Submission.FarProfile

/-! # Weighted far-slab bound with a fixed right key -/

open Finset Real

namespace Erdos66.Roll.FarProfile
open FarBounds FarSlices

/-- The weight on a fixed-right-key piece is controlled by its two slab endpoint errors. -/
lemma newRow {c : Chart} {k n : ℕ} {K X : ℝ} (H : Profile c k n K X)
    (S : Finset ℕ) (hs : Domain c k n S) (v : Key) (hv : ∀ a ∈ S, c.inFiber v (n-a))
    (i : ℕ) (hi : i ∈ range (k-1)) (h : ℕ) (hh : h ∈ admissible c n i)
    (j : ℕ) (hj : j ∈ recent k) :
    ∑ a ∈ piece c S n i h j, w c a ≤
      (4 * √(log n) * X) * Slab7.bracket (c.place i) (c.place (i+1)) h := by
  let T := piece c S n i h j
  let B := Slab7.bracket (c.place i) (c.place (i+1)) h
  change ∑ a ∈ T, w c a ≤ (4 * √(log n) * X) * B
  have hB : 0 ≤ B := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 2).trans H.cap
  have hX : 0 ≤ X := (pow_nonneg hK _).trans (H.cost 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  rcases T.eq_empty_or_nonempty with hT | ⟨a, ha⟩
  · rw [hT, sum_empty]
    positivity
  · obtain ⟨haS, _, _, haj⟩ := mem_piece c ha
    have hvj : v.i = j := (c.stage_of_mem_fiber (hv a haS)).symm.trans haj
    have hik := prev_le hi
    have hcost : FarCounts.cost c K i v.i ≤ X := by
      rw [hvj]
      exact H.cost i hik j (recent_le hj)
    have hcount := FarCounts.newStar c i n (2^h) v K H.cap
      (fun l hl => H.localCap l (hl.trans hik)) (by positivity) (pow_le_rad hh) T
      (fun _ hb => hbound hs hb) (fun _ hb => (loc H hs (mem_piece c hb).1).1)
      (fun _ hb => valid₁ hs (mem_piece c hb).1 (mem_piece c hb).2.1)
      (fun b hb => hv b (mem_piece c hb).1)
    have hc : FarCounts.sat c i * (T.card : ℝ) / √(start c i h : ℝ) ≤ X * B := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost hB)
      simpa only [B, Slab7.bracket, start, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_comm (c.place i : ℝ) ((2 : ℝ)^h)] using hcount
    calc
      ∑ b ∈ T, w c b ≤ T.card • (2 * √(log n / (start c i h : ℝ)) * FarCounts.sat c i) :=
        sum_le_card_nsmul _ _ _ fun _ hb => small_w H hs hb
      _ = (2 * √(log n)) * (FarCounts.sat c i * (T.card : ℝ) / √(start c i h : ℝ)) := by
        rw [nsmul_eq_mul, sqrt_div (FarProfile.log_nonneg H)]
        ring
      _ ≤ (2 * √(log n)) * (X * B) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2 * √(log n) * X) * B := (mul_assoc ..).symm
      _ ≤ (4 * √(log n) * X) * B := by gcongr; norm_num

end Erdos66.Roll.FarProfile
