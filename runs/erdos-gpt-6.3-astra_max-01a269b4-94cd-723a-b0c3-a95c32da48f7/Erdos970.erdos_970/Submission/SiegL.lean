import Submission.Base

/-!
# Bounds for a nonprincipal Dirichlet L-function

Continue the partial-summation integral to `Re s > 0` by the Mellin transform theorem.
Only the most elementary bound `min(x,q)` on the character sum is used. We record
both a bound on a disk about 1, and the subpower bound at 1 itself.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Siegel
open Finset Filter Topology Asymptotics MeasureTheory Complex DirichletCharacter
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

private lemma sum_period (hχ : χ ≠ 1) :
    ∑ k ∈ range q, χ (↑k + 1) = 0 := by
  calc
    _ = ∑ j : ZMod q, χ (j + 1) := by
      apply sum_bij' (fun (i : ℕ) _ ↦ (i : ZMod q)) (fun j _ ↦ j.val)
      · intros; exact mem_univ _
      · exact fun j _ ↦ mem_range.mpr j.val_lt
      · exact fun i hi ↦ ZMod.val_natCast_of_lt (mem_range.mp hi)
      · exact fun j _ ↦ j.natCast_zmod_val
      · intros; rfl
    _ = ∑ j : ZMod q, χ j := Equiv.sum_comp (Equiv.addRight (1:ZMod q)) χ
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

private lemma norm_sum_shift (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (↑k + 1)‖ ≤ (q:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n q with hn|hn
    · refine le_trans (norm_sum_le_of_le _ fun k _ ↦ norm_le_one χ _) ?_
      simpa using (Nat.cast_le (α := ℝ)).mpr hn.le
    · have hq : 0 < q := NeZero.pos q
      have ht := ih (n-q) (by omega)
      nth_rw 1 [← Nat.add_sub_of_le hn]
      rw [sum_range_add, sum_period χ hχ, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ht

lemma norm_char_sum (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ min (n:ℝ) (q:ℝ) := by
  refine le_min ?_ ?_
  · refine le_trans (norm_sum_le_of_le _ fun k _ ↦ norm_le_one χ _) ?_
    simp [Nat.card_Icc]
  · have he : ∑ k ∈ range n, χ (↑k + 1) = ∑ k ∈ Icc 1 n, χ k := by
      apply sum_bij' (fun i _ ↦ i+1) (fun j _ ↦ j-1)
      all_goals intro a ha; simp [mem_range, mem_Icc] at * <;> omega
    rw [← he]; exact norm_sum_shift χ hχ n

private def charSum (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, χ k

omit [NeZero q] in
private lemma charSum_zero {x : ℝ} (hx : x < 1) : charSum χ x = 0 := by
  have h : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [charSum, h]

omit [NeZero q] in
private lemma mellin_charSum (s : ℂ) :
    mellin (charSum χ) (-s) = ∫ t in Set.Ioi (1 : ℝ), charSum χ t * (t:ℂ) ^ (-(s+1)) := by
  simp only [mellin, smul_eq_mul, neg_sub_left, add_comm (1:ℂ) s, mul_comm _ (charSum χ _)]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  all_goals intro x hx; simp [charSum_zero χ (show x < 1 by simp at hx; linarith)]

private lemma mellin_diff (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (charSum χ)) (-s) := by
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1) ?_ ?_
    (by simp [hs]) ?_ (by linarith)
  · have h := locallyIntegrableOn_mul_sum_Icc (fun k : ℕ ↦ χ k) (m := 1) (g := fun _ ↦ (1:ℂ))
      (le_refl (0:ℝ)) (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    simpa only [one_mul, charSum] using! h.mono_set Set.Ioi_subset_Ici_self
  · apply IsBigO.of_bound (q:ℝ)
    exact Eventually.of_forall fun t ↦ by simpa [charSum] using (norm_char_sum χ hχ ⌊t⌋₊).trans (min_le_right _ _)
  · apply IsBigO.of_bound'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht
    simp [charSum_zero χ ht]

/-- Summation by parts in the whole right half-plane. -/
theorem LFunction_integral (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t:ℂ) ^ (-(s+1)) := by
  let F := fun z : ℂ ↦ z * mellin (charSum χ) (-z)
  have hd : DifferentiableOn ℂ F {z | 0 < z.re} := by
    intro z hz
    exact (differentiableAt_id.mul ((mellin_diff χ hχ z hz).comp z
      (differentiableAt_id.neg))).differentiableWithinAt
  have he : Set.EqOn χ.LFunction F {z | 0 < z.re} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq _ (hd.analyticOnNhd (isOpen_re_gt _))
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (2:ℂ)) (by simp)
    · filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num :
        (1:ℝ) < (2:ℂ).re))] with z hz
      change 1 < z.re at hz
      unfold F
      rw [LFunction_eq_LSeries χ hz, mellin_charSum,
        LSeries_eq_mul_integral _ (le_refl 0) (zero_lt_one.trans hz)
          (ZMod.LSeriesSummable_of_one_lt_re _ hz)]
      · rfl
      apply IsBigO.of_bound (q:ℝ)
      exact Eventually.of_forall fun n ↦ by simpa using (norm_char_sum χ hχ n).trans (min_le_right _ _)
    · exact fun z _ ↦ (show Differentiable ℂ χ.LFunction from
        fun z ↦ χ.differentiableAt_LFunction z (.inr hχ)).analyticAt z
  rw [he hs]; unfold F; rw [mellin_charSum]; rfl

private lemma norm_charSum_le (hχ : χ ≠ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {t : ℝ} (ht : 0 < t) : ‖charSum χ t‖ ≤ (q:ℝ)^a * t^(1-a) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine (norm_char_sum χ hχ _).trans ?_
  rcases le_total t (q:ℝ) with h|h
  · refine ((min_le_left ..).trans (Nat.floor_le ht.le)).trans ?_
    have he : t^a * t^(1-a) = t := by rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
    exact he.ge.trans (by gcongr)
  · refine (min_le_right ..).trans ?_
    have he : (q:ℝ)^a * (q:ℝ)^(1-a) = q := by rw [← Real.rpow_add hq, add_sub_cancel, Real.rpow_one]
    exact he.ge.trans (by gcongr)

/-- Interpolate the trivial bound on character sums with the bound by the period. -/
theorem norm_LFunction_le (hχ : χ ≠ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {s : ℂ} (hs : 1 - a < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * ((q:ℝ)^a / (s.re + a - 1)) := by
  have hs' : 0 < s.re := by linarith
  have h : -s.re - a < -1 := by linarith
  rw [LFunction_integral χ hχ _ hs', norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi := Integrable.const_mul (integrableOn_Ioi_rpow_of_lt h zero_lt_one) ((q:ℝ)^a)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
    refine (mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ ha ha' ht') (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add ht', show 1-a + -(s.re + 1) = -s.re - a by ring]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow,
      show -s.re - a + 1 = -(s.re + a - 1) by ring, neg_div_neg_eq, mul_one_div]

/-- A convenient coarse uniform bound in the disk of radius 1/2 about 1. -/
lemma L_disk (hχ : χ ≠ 1) {s : ℂ} (hs : ‖s - 1‖ ≤ 1/2) : ‖χ.LFunction s‖ ≤ 4*q := by
  have h : 1/2 ≤ s.re := by
    have := (abs_le.mp ((abs_re_le_norm _).trans hs)).1
    rw [sub_re, one_re] at this
    linarith
  have h' : ‖s‖ ≤ 2 := by
    have := norm_le_norm_sub_add s 1; rw [norm_one] at this; linarith
  refine (norm_LFunction_le χ hχ (a := 1) zero_le_one le_rfl (by linarith : 1-1 < s.re)).trans ?_
  rw [Real.rpow_one, add_sub_cancel_right]
  calc
    _ ≤ 2 * ((q:ℝ) / (1/2)) := by gcongr
    _ = _ := by ring

/-- Subpower upper bound at 1 for nonprincipal characters. -/
lemma L_one_upper (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ‖χ.LFunction 1‖ ≤ (q:ℝ)^a / a := by
  simpa using norm_LFunction_le χ hχ ha.le ha' (s := 1) (by simp; linarith)

end E970.Siegel
