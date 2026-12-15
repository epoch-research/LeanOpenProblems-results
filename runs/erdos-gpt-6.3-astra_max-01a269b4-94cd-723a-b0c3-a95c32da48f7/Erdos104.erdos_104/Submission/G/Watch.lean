import Submission.G.Base

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {C : Pay} {s : Stream} {f g : Pay}

lemma tiny_null {s : Stream} {f : Pay} (h : Tiny s C f) (hb : Budget s C) : Null s f := by
  obtain ⟨B,hB,hb⟩ := hb
  have hB' : 0 < B := zero_lt_one.trans_le hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 2 / B := by positivity
  filter_upwards [h _ hd, hb] with i hi hbi
  rw [Real.dist_eq, sub_zero, Clock.avg, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le)]
  calc
    _ ≤ ε / 2 / B * (s i).avg (C i) := by
      rw [Clock.avg, ← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hi) (s i).pos.le
    _ ≤ ε / 2 / B * B := mul_le_mul_of_nonneg_left hbi.1 hd.le
    _ < ε := by rw [div_mul_cancel₀ _ hB'.ne']; exact half_lt_self hε

lemma Watch.null_of (h : See s C f) (hb : Budget s C) : Watch s f :=
  ⟨h.bound, tiny_null h.calm hb⟩

private lemma slow_mix {k : Pay} (hf : Slow s f) (hg : Slow s g) (A B : ℝ)
    (h : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |k i ((s i).step p) - k i p| ≤
      A * |f i ((s i).step p) - f i p| + B * |g i ((s i).step p) - g i p|) : Slow s k := by
  unfold Slow at hf hg
  have ht := (hf.const_mul A).add (hg.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (s i).pos.le) ?_
  filter_upwards [h] with i hi
  simp only [Clock.avg, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hi) (s i).pos.le

lemma Watch.add (hf : Watch s f) (hg : Watch s g) : Watch s (f+g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨⟨A+B, add_pos hA hB, ?_⟩, slow_mix hf.slow hg.slow 1 1 ?_⟩
  · filter_upwards [ha,hb] with i hi hj p hp
    exact (abs_add_le _ _).trans (add_le_add (hi p hp) (hj p hp))
  · refine Eventually.of_forall fun i p _ => ?_
    simp only [Pi.add_apply, one_mul]
    rw [add_sub_add_comm]
    exact abs_add_le _ _

lemma Watch.mul (hf : Watch s f) (hg : Watch s g) : Watch s (f*g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨⟨A*B, mul_pos hA hB, ?_⟩, slow_mix hf.slow hg.slow B A ?_⟩
  · filter_upwards [ha,hb] with i hi hj p hp
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hi p hp) (hj p hp) (abs_nonneg _) hA.le
  · filter_upwards [ha,hb] with i hi hj p hp
    simp only [Pi.mul_apply]
    rw [← sub_add_sub_cancel _ (f i p * g i ((s i).step p)) _, ← sub_mul, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hj _ ((s i).bij.1 hp)) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hi p hp) (abs_nonneg _)

lemma Watch.const (s : Stream) (c : ℝ) : Watch s (fun _ _ => c) := by
  refine ⟨⟨|c|+1, by positivity, Eventually.of_forall fun _ _ _ => le_add_of_nonneg_right zero_le_one⟩, ?_⟩
  simp [Slow, Clock.avg]

lemma Watch.le {B : ℝ} (hB : 0 ≤ B) (hf : Watch s f) (hg : Bounded s g)
    (h : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |g i ((s i).step p) - g i p| ≤ B * |f i ((s i).step p) - f i p|) :
    Watch s g := by
  refine ⟨hg, slow_mix hf.slow hf.slow B B ?_⟩
  filter_upwards [h] with i hi p hp
  exact (hi p hp).trans (le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _)))

lemma Watch.abs (hf : Watch s f) : Watch s (fun i p => |f i p|) := by
  refine Watch.le zero_le_one hf ?_ ?_
  · simpa only [Bounded, abs_abs] using hf.bound
  · refine Eventually.of_forall fun i p _ => ?_
    rw [one_mul]
    exact abs_abs_sub_abs_le_abs_sub _ _

end Erdos104.G
