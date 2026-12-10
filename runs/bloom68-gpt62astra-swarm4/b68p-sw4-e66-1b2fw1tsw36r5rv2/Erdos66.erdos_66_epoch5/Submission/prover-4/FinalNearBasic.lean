import Submission.FinalRepresentatives
import Submission.DesignLoopCost

/-! # Uniform good degrees and negligible equal-key loops

At a target `n` there are at most six ordered stage pairs in the cover of the
half-target block. The highest endpoint can be one stage ahead of that block;
its window length can have grown by at most one. -/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

lemma blockIndex_le_L (j : ℕ) : (j : ℝ) ≤ W.S.L j := by
  apply le_trans _ (W.S.large j)
  exact_mod_cast (Nat.le_add_right j W.S.A).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)

open Classical in
/-- Both orientations are counted, including in a same-stage pair. -/
theorem good_pool_degree (n : ℕ) (v : Geom.Layout.Key) :
    ((Pools.good W.lay n).filter fun z => v ∈ Seam.support W.lay.key z).card ≤ 12 :=
  (Pools.good_degree (W.halfBlock_covers n) (fun _ _ => W.representative_near_of_adj) v).trans
    (Nat.mul_le_mul_right 2 (card_halfBlockPairs _))

open Classical in
/-- A bound for all actual loops, not just equal-integer diagonals. -/
theorem loops_card_halfBlock (n : ℕ) : (Seam.loops W.lay.live W.lay.key n).card ≤
    96 * 8 ^ W.S.W.m (W.halfBlock n) := by
  let j := W.halfBlock n
  have h := Pools.loops_card_le (L := 2 * 8 ^ W.S.W.m (j+1)) (W.halfBlock_covers n) (by
    intro q hq _
    obtain ⟨ha, _, hmax⟩ := mem_halfBlockPairs.mp hq
    exact W.near_pair_loops_le ((le_max_left ..).trans hmax) (W.representative_near_of_adj ha))
  calc _ ≤ (halfBlockPairs j).card * (2 * 8 ^ W.S.W.m (j+1)) := h
       _ ≤ 6 * (2 * 8 ^ (W.S.W.m j + 1)) := Nat.mul_le_mul (card_halfBlockPairs j)
             (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (W.S.W.length_step j)))
       _ = 96 * 8 ^ W.S.W.m j := by rw [pow_succ]; ring

variable (hLoop : ∀ t K h R m : ℕ, (8 : ℝ)^m ≤ charge t K h R m)

include hLoop in
open Classical in
/-- The literal global loop field of `Seam.Criterion`, on the actual target log scale. -/
theorem loops_small : Tendsto (fun n : ℕ => ((Seam.loops W.lay.live W.lay.key n).card : ℝ) /
    Real.log n) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)) _
    ((W.tendsto_loop_envelope hLoop 96).comp W.tendsto_halfBlock)
  filter_upwards [W.eventually_L_halfBlock_le_log] with n hn
  calc _ ≤ (96 * (8 : ℝ)^W.S.W.m (W.halfBlock n)) / Real.log n :=
            div_le_div_of_nonneg_right (by exact_mod_cast W.loops_card_halfBlock n) (Real.log_natCast_nonneg n)
       _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (W.S.L_pos _) hn

end Erdos66.Assembly.Design
