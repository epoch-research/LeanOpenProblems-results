import Submission.PNDef

/-!
# A pole-subtracted L-function in the open right half-plane

We use summation by parts as in `SiegL`, but with the main term `pole χ * x`
removed from the character sum. This works uniformly, even for the principal
character, and gives a polynomial bound away from the imaginary axis.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN.Reg
open Finset Filter Topology Asymptotics MeasureTheory Complex DirichletCharacter

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma norm_pole : ‖pole χ‖ ≤ 1 := by
  unfold pole
  split
  · rw [norm_div, norm_natCast, norm_natCast, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Nat.cast_le.mpr (Nat.totient_le q)
  · simp

/-- Subtracting the residue centers each full period, including for `q = 1`. -/
private lemma centered_period :
    ∑ j ∈ range q, (χ (↑j + 1) - pole χ) = 0 := by
  have hp : ∑ j ∈ range q, χ (↑j + 1) = ∑ a : ZMod q, χ a := by
    calc
      _ = ∑ a : ZMod q, χ (a + 1) := by
        apply sum_bij' (fun (i : ℕ) _ ↦ (i : ZMod q)) (fun a _ ↦ a.val)
        · intros; exact mem_univ _
        · exact fun a _ ↦ mem_range.mpr a.val_lt
        · exact fun i hi ↦ ZMod.val_natCast_of_lt (mem_range.mp hi)
        · exact fun a _ ↦ a.natCast_zmod_val
        · intros; rfl
      _ = _ := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) χ
  rw [sum_sub_distrib, hp, sum_const, card_range, nsmul_eq_mul, sub_eq_zero]
  by_cases h : χ = 1
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, pole, if_pos rfl,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  · rw [MulChar.sum_eq_zero_of_ne_one h, pole, if_neg h, mul_zero]

private lemma centered_sum (n : ℕ) :
    ‖∑ j ∈ range n, (χ (↑j + 1) - pole χ)‖ ≤ (q : ℝ) * 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n q with hn|hn
    · refine le_trans (norm_sum_le_of_le _ (n := fun _ ↦ 2) fun j _ ↦ ?_) ?_
      · exact (norm_sub_le _ _).trans (by linarith [norm_le_one χ (↑j + 1), norm_pole χ])
      · rw [sum_const, card_range, nsmul_eq_mul]; gcongr
    · have hq : 0 < q := NeZero.pos q
      have ht := ih (n-q) (by omega)
      nth_rw 1 [← Nat.add_sub_of_le hn]
      rw [sum_range_add, centered_period χ, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ht

/-- The discrepancy is set to zero below 1 for the Mellin transform. -/
private def disc (x : ℝ) : ℂ :=
  (∑ j ∈ Icc 1 ⌊x⌋₊, χ j) - (Set.Ici 1).indicator (fun t : ℝ ↦ pole χ * t) x

private lemma disc_zero {x : ℝ} (hx : x < 1) : disc χ x = 0 := by
  simp [disc, Nat.floor_eq_zero.mpr hx, Set.indicator_of_notMem, not_le.mpr hx]

private lemma disc_eq {x : ℝ} (hx : 1 ≤ x) :
    disc χ x = (∑ j ∈ Icc 1 ⌊x⌋₊, χ j) - pole χ * x := by
  rw [disc, Set.indicator_of_mem (Set.mem_Ici.mpr hx)]

private lemma norm_disc (x : ℝ) : ‖disc χ x‖ ≤ 3 * q := by
  rcases lt_or_ge x 1 with hx|hx
  · rw [disc_zero χ hx, norm_zero]; positivity
  have he : ∑ j ∈ range ⌊x⌋₊, χ (↑j + 1) = ∑ j ∈ Icc 1 ⌊x⌋₊, χ j := by
    apply sum_bij' (fun i _ ↦ i+1) (fun j _ ↦ j-1)
    all_goals intro a ha; simp [mem_range, mem_Icc] at * <;> omega
  have hf : ‖(x : ℂ) - (⌊x⌋₊ : ℂ)‖ ≤ 1 := by
    rw [← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hx)))]
    linarith [Nat.lt_floor_add_one x]
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hsplit : disc χ x = (∑ j ∈ range ⌊x⌋₊, (χ (↑j + 1) - pole χ))
      - pole χ * (x - (⌊x⌋₊ : ℂ)) := by
    rw [disc_eq χ hx, sum_sub_distrib, he, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (centered_sum χ _) (mul_le_mul (norm_pole χ) hf (norm_nonneg _)
    zero_le_one)).trans (by linarith)

/-- The discrepancy is locally integrable, bounded at infinity, and zero near zero. -/
private lemma disc_mellin {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (disc χ) (-s) ∧ DifferentiableAt ℂ (mellin (disc χ)) (-s) := by
  have hi : LocallyIntegrableOn (disc χ) (Set.Ioi 0) := by
    have h := locallyIntegrableOn_mul_sum_Icc (fun j : ℕ ↦ χ j) (m := 1)
      (g := fun _ ↦ (1:ℂ)) (le_refl (0:ℝ)) (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    have hc : Continuous (fun t : ℝ ↦ pole χ * t) := by fun_prop
    have hm := (hc.locallyIntegrable (μ := volume)).indicator (measurableSet_Ici (a := (1 : ℝ)))
    simpa only [one_mul, disc] using!
      (h.mono_set Set.Ioi_subset_Ici_self).sub (hm.locallyIntegrableOn _)
  have ht : disc χ =O[atTop] (fun t ↦ t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound (3 * (q:ℝ))
    exact Eventually.of_forall fun t ↦ by simpa using norm_disc χ t
  have hb : disc χ =O[𝓝[>] 0] (fun t ↦ t ^ (-((-s).re - 1))) := by
    apply IsBigO.of_bound'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht'
    simp [disc_zero χ ht']
  exact ⟨mellinConvergent_of_isBigO_rpow hi ht (by simp [hs]) hb (by linarith),
    mellin_differentiableAt_of_isBigO_rpow hi ht (by simp [hs]) hb (by linarith)⟩

/-- Since `s / (s-1) = 1 + 1 / (s-1)`, a constant remains after removing the pole. -/
def regular (s : ℂ) : ℂ := pole χ + s * mellin (disc χ) (-s)

lemma regular_diff (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ (regular χ) s :=
  (differentiableAt_const (pole χ)).add (differentiableAt_id.mul
    ((disc_mellin χ hs).2.comp s differentiableAt_id.neg))

private lemma mellin_disc (s : ℂ) :
    mellin (disc χ) (-s) = ∫ t in Set.Ioi (1 : ℝ), disc χ t * (t:ℂ) ^ (-(s+1)) := by
  simp only [mellin, smul_eq_mul, neg_sub_left, add_comm (1:ℂ) s, mul_comm _ (disc χ _)]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi,
    setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  all_goals intro x hx; simp [disc_zero χ (show x < 1 by simp at hx; linarith)]

lemma norm_regular (s : ℂ) (hs : 0 < s.re) :
    ‖regular χ s‖ ≤ 1 + ‖s‖ * (3 * q / s.re) := by
  rw [regular, mellin_disc]
  refine (norm_add_le _ _).trans (add_le_add (norm_pole χ) ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : -(s.re + 1) < -1 := by linarith
  have hi := Integrable.const_mul (integrableOn_Ioi_rpow_of_lt h zero_lt_one) (3 * (q:ℝ))
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right (norm_disc χ t) (by positivity)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow,
      show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq, mul_one_div]

/-- First evaluate the shifted Mellin integral in the half-plane of absolute convergence. -/
private lemma regular_eq_right (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s = regular χ s + pole χ / (s - 1) := by
  have ho : (fun n : ℕ ↦ ∑ j ∈ Icc 1 n, χ j) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply IsBigO.of_bound 1
    refine Eventually.of_forall fun n ↦ ?_
    refine (norm_sum_le_of_le _ (fun j _ ↦ norm_le_one χ _)).trans ?_
    simp [Nat.card_Icc]
  have hd : IntegrableOn (fun t : ℝ ↦ disc χ t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
    have h := (disc_mellin χ (zero_lt_one.trans hs)).1
    simp only [MellinConvergent, smul_eq_mul, neg_sub_left, add_comm (1:ℂ) s,
      mul_comm _ (disc χ _)] at h
    exact h.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hn : (-s).re < -1 := by simp [hs]
  have hp := (integrableOn_Ioi_cpow_of_lt hn zero_lt_one).const_mul (pole χ)
  have he : (∫ t in Set.Ioi (1 : ℝ), (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t:ℂ) ^ (-(s+1))) =
      ∫ t in Set.Ioi (1 : ℝ), (disc χ t * (t:ℂ) ^ (-(s+1)) + pole χ * (t : ℂ) ^ (-s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : (t : ℂ) ≠ 0 := ne_zero_of_one_lt_re ht
    rw [disc_eq χ (le_of_lt ht), sub_mul, neg_add', cpow_sub _ _ ht', cpow_one,
      mul_assoc (pole χ), mul_div_cancel₀ _ ht', sub_add_cancel]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  rw [LFunction_eq_LSeries χ hs, LSeries_eq_mul_integral _ zero_le_one hs
    (ZMod.LSeriesSummable_of_one_lt_re _ hs) ho, he, integral_add hd hp,
    integral_const_mul, integral_Ioi_cpow_of_lt hn zero_lt_one, ofReal_one, one_cpow,
    show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, regular, mellin_disc]
  field_simp
  ring

/-- Multiply by `s - 1` to use the identity principle on an unpunctured half-plane. -/
private lemma cleared : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    ∀ s : ℂ, s ≠ 1 → G s = (s - 1) * χ.LFunction s := by
  by_cases h : χ = 1
  · subst χ
    exact ⟨LFunctionTrivChar₁ q, differentiable_LFunctionTrivChar₁ q,
      fun s hs ↦ Function.update_of_ne hs _ _⟩
  · exact ⟨fun z ↦ (z - 1) * χ.LFunction z,
      (differentiable_id.sub_const _).mul (differentiable_LFunction h), fun _ _ ↦ rfl⟩

lemma regular_eq (s : ℂ) (hs : 0 < s.re) (hs' : s ≠ 1) :
    χ.LFunction s = regular χ s + pole χ / (s - 1) := by
  obtain ⟨G, hG, hG'⟩ := cleared χ
  let H := fun z : ℂ ↦ (z - 1) * regular χ z + pole χ
  have hH : DifferentiableOn ℂ H {z | 0 < z.re} := by
    intro z hz
    exact (((differentiableAt_id.sub_const _).mul (regular_diff χ z hz)).add_const
      (pole χ)).differentiableWithinAt
  have he : Set.EqOn G H {z | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hG.analyticAt z)
      (hH.analyticOnNhd (isOpen_re_gt _)) (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (2:ℂ)) (by simp) ?_
    filter_upwards [(isOpen_re_gt 1).mem_nhds (by norm_num : (2:ℂ) ∈ {z | 1 < z.re})]
      with z hz
    change 1 < z.re at hz
    have hn : z ≠ 1 := by rintro rfl; simp at hz
    rw [hG' _ hn, regular_eq_right χ z hz, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs')
  rw [← hG' s hs', he hs, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs')]

end E970.PN.Reg
