import Submission.Plane

/-! Rectangular strip bounds for sums with a variable upper endpoint. -/

namespace E821.Frame
open Finset

/-- Bound a variable endpoint sum by cutting its endpoints into strips of width `D`. -/
theorem slant {ι : Type} (I : Finset ι) (z t : ℕ) (p : ι → ℕ) (F : ι → ℕ → ℝ)
    (e : ℝ) (he : 0 ≤ e) (hp : ∀ i ∈ I, p i ∈ Icc z t) (hs : Strips I z t p F e)
    (W : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ W i)
    (ha : ∀ A B x y : ℕ, z ≤ x → x ≤ y → y ≤ t →
      (∑ i ∈ I with p i ∈ Ico A B, ∑ u ∈ Ico x y, |F i u|) ≤
        e + ((y-x : ℕ) : ℝ) * ∑ i ∈ I with p i ∈ Ico A B, W i)
    (D L : ℕ) (hd : 0 < D) (hl : t < D*L) :
    |∑ i ∈ I, ∑ u ∈ Ico z (p i), F i u| ≤ L*(2*e) + D * ∑ i ∈ I, W i := by
  let g (i : ι) := p i / D
  have hm : ∀ i ∈ I, g i ∈ range L := by
    intro i hi
    simp only [mem_range, g, Nat.div_lt_iff_lt_mul hd, mul_comm L]
    exact lt_of_le_of_lt (mem_Icc.mp (hp i hi)).2 hl
  have hc : (L : ℝ) * (2*e) = ∑ _ ∈ range L, 2*e := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm W, hc, mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  let a := j*D
  let J := I.filter fun i => p i ∈ Ico a (a+D)
  have hf : (I.filter fun i => g i = j) = J := by
    ext i
    simp only [J, mem_filter, g, Nat.div_eq_iff hd, mem_Ico, a,
      Nat.le_sub_one_iff_lt (show 0 < j*D + D by positivity)]
  rw [hf]
  obtain hJ | ⟨i₀, hi₀⟩ := J.eq_empty_or_nonempty
  · rw [hJ, sum_empty, abs_zero, sum_empty, mul_zero, add_zero]
    positivity
  let x := max z a
  let y := min t (a+D)
  have hb : ∀ i ∈ J, x ≤ p i ∧ p i ≤ y := by
    intro i hi
    obtain ⟨hi, hpi⟩ := mem_filter.mp hi
    obtain ⟨hz, ht⟩ := mem_Icc.mp (hp i hi)
    obtain ⟨hlow, hhigh⟩ := mem_Ico.mp hpi
    exact ⟨max_le hz hlow, le_min ht hhigh.le⟩
  have hzx : z ≤ x := le_max_left _ _
  have hyt : y ≤ t := min_le_left _ _
  have hxy : x ≤ y := (hb i₀ hi₀).1.trans (hb i₀ hi₀).2
  have hlen : ((y-x : ℕ) : ℝ) ≤ D := by
    exact_mod_cast (show y - x ≤ D by unfold y x; omega)
  have hW : 0 ≤ ∑ i ∈ J, W i := sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  -- The common prefix uses cancellation; only the short remainder needs absolute values.
  have split : (∑ i ∈ J, ∑ u ∈ Ico z (p i), F i u) =
      (∑ i ∈ J, ∑ u ∈ Ico z x, F i u) + ∑ i ∈ J, ∑ u ∈ Ico x (p i), F i u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (sum_Ico_consecutive (F i) hzx (hb i hi).1).symm
  rw [split, two_mul, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add (hs a (a+D) z x le_rfl hzx (hxy.trans hyt)) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((ha a (a+D) x y hzx hxy hyt).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen hW))))
  refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (hb i hi).2)
    fun _ _ _ => abs_nonneg _

end E821.Frame
