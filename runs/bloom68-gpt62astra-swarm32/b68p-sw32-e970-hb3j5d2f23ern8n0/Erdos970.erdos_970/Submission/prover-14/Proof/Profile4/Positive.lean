import Submission.Proof.Profile4.Common

/-! # Positivity of the two-component transfer fixed point

The weights `1` and `1 - 1 / x ^ 2` turn a swap of integration order into an
exact mass identity. The negative part of a fixed point is a subsolution, so
mass preservation forces it to be a fixed point as well.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory
open scoped Topology

/-- Transfer from the opposite component, clamped at the cut of the target component. -/
def transfer (b : Bool) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Ici (max s (cut b) - 1), ((u + 1) / u ^ 2) * h u

/-- The invariant density for each of the two components, on its natural domain. -/
def weight (b : Bool) (x : ℝ) : ℝ := if b then 1 - 1 / x ^ 2 else 1

private lemma one_le_lo (b : Bool) : 1 ≤ lo b := by cases b <;> norm_num
private lemma lo_le_cut (b : Bool) : lo b ≤ cut b := by cases b <;> norm_num
private lemma cut_sub_one (b : Bool) : cut b - 1 = lo (!b) := by cases b <;> norm_num

private lemma lo_le_start (b : Bool) (s : ℝ) : lo (!b) ≤ max s (cut b) - 1 := by
  rw [← cut_sub_one]; exact sub_le_sub_right (le_max_right ..) _

private lemma weight_mem (b : Bool) {x : ℝ} (hx : lo b ≤ x) : weight b x ∈ Icc 0 1 := by
  cases b with
  | false => norm_num [weight]
  | true =>
    change 1 ≤ x at hx
    change 0 ≤ 1 - 1 / x ^ 2 ∧ 1 - 1 / x ^ 2 ≤ 1
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hx2), sub_le_self _ (by positivity)⟩

private lemma weight_pos (b : Bool) {x : ℝ} (hx : lo b < x) : 0 < weight b x := by
  cases b with
  | false => norm_num [weight]
  | true =>
    change 1 < x at hx
    change 0 < 1 - 1 / x ^ 2
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg (x - 1)]))

private lemma weight_ct (b : Bool) : ContinuousOn (weight b) (Ici (lo b)) := by
  cases b with
  | false => exact continuousOn_const
  | true =>
    change ContinuousOn (fun x : ℝ ↦ 1 - 1 / x ^ 2) (Ici 1)
    exact continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow _) fun x hx ↦
      pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hx)))

private lemma measurable_weight (b : Bool) : Measurable (weight b) := by
  cases b with
  | false => exact measurable_const
  | true => unfold weight; simp; fun_prop

private lemma kernel_pos {u : ℝ} (hu : 1 ≤ u) : 0 < (u + 1) / u ^ 2 := by positivity

private lemma kernel_integrable {h : ℝ → ℝ} {a : ℝ} (ha : 1 ≤ a) (hi : IntegrableOn h (Ici a)) :
    IntegrableOn (fun u ↦ ((u + 1) / u ^ 2) * h u) (Ici a) := by
  have hm : Measurable fun x : ℝ ↦ (x + 1) / x ^ 2 := by fun_prop
  apply hi.bdd_mul (c := 2) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := a))] with u hu
  have hu' : 1 ≤ u := ha.trans hu
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hu'), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma weight_integrable {h : ℝ → ℝ} {b : Bool} (hi : IntegrableOn h (Ici (lo b))) :
    IntegrableOn (fun s ↦ weight b s * h s) (Ici (lo b)) := by
  apply hi.bdd_mul (c := 1) (measurable_weight b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := lo b))] with s hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg (weight_mem b hs).1] using (weight_mem b hs).2

/-- The tail integral is continuous even at the clamping point. -/
theorem continuous_transfer (b : Bool) {h : ℝ → ℝ} (hi : IntegrableOn h (Ici (lo (!b)))) :
    Continuous (transfer b h) :=
  (kernel_integrable (one_le_lo _) hi).continuousOn_Ici_primitive_Ici.comp_continuous
    ((continuous_id.max continuous_const).sub continuous_const) (lo_le_start b)

/-- Integrating a column of the weighted triangular kernel gives the opposite density. -/
theorem weight_column (b : Bool) {u : ℝ} (hu : lo (!b) ≤ u) :
    (∫ s in Icc (lo b) (u + 1), weight b s) * ((u + 1) / u ^ 2) = weight (!b) u := by
  have hlu : lo b ≤ u + 1 := by linarith [lo_le_cut b, cut_sub_one b]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]
  cases b with
  | false =>
    change 1 ≤ u at hu
    change (∫ _ : ℝ in 2..(u + 1), (1 : ℝ)) * ((u + 1) / u ^ 2) = 1 - 1 / u ^ 2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [show u ≠ 0 by linarith]; ring
  | true =>
    change 2 ≤ u at hu
    change 1 ≤ u + 1 at hlu
    have hder (x : ℝ) (hx : x ∈ uIcc 1 (u + 1)) :
        HasDerivAt (fun t : ℝ ↦ t + t⁻¹) (weight true x) x := by
      rw [uIcc_of_le hlu] at hx
      have h : HasDerivAt (fun t : ℝ ↦ t + t⁻¹) (1 + -(x ^ 2)⁻¹) x :=
        (hasDerivAt_id x).fun_add (hasDerivAt_inv (ne_of_gt (zero_lt_one.trans_le hx.1)))
      simpa only [weight, if_true, Bool.true_eq, one_div, sub_eq_add_neg, id_eq] using h
    rw [lo_true, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((weight_ct true).mono (by rw [lo_true, uIcc_of_le hlu]; exact Icc_subset_Ici_self)).intervalIntegrable]
    change ((u + 1 + (u + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * ((u + 1) / u ^ 2) = 1
    field_simp [show u ≠ 0 by linarith, show u + 1 ≠ 0 by linarith]; ring

/- In the double integral we restrict each coordinate to its natural domain.
The only other restriction on `(s,u)` is `s ≤ u + 1`. -/

private def triangle (b : Bool) (h : ℝ → ℝ) (s u : ℝ) : ℝ :=
  if s ≤ u + 1 then weight b s * (((u + 1) / u ^ 2) * h u) else 0

private lemma triangle_measurable (b : Bool) {h : ℝ → ℝ} (hm : Measurable h) :
    Measurable (Function.uncurry (triangle b h)) := by
  apply Measurable.ite (isClosed_le continuous_fst (continuous_snd.add continuous_const)).measurableSet
  · exact ((measurable_weight b).comp measurable_fst).mul
      (((measurable_snd.add measurable_const).div (measurable_snd.pow_const 2)).mul
        (hm.comp measurable_snd))
  · exact measurable_const

private lemma triangle_row (b : Bool) (h : ℝ → ℝ) (s : ℝ) :
    ∫ u in Ici (lo (!b)), triangle b h s u = weight b s * transfer b h s := by
  classical
  have he : triangle b h s = (Ici (s - 1)).indicator
      (fun u ↦ weight b s * (((u + 1) / u ^ 2) * h u)) := by
    funext u; simp only [triangle, indicator_apply, mem_Ici, sub_le_iff_le_add]
  rw [he, setIntegral_indicator measurableSet_Ici, Ici_inter_Ici, ← cut_sub_one,
    max_comm (cut b - 1), max_sub_sub_right, integral_const_mul, transfer]

private lemma triangle_as_col (b : Bool) (h : ℝ → ℝ) (u : ℝ) :
    (fun s ↦ triangle b h s u) = (Iic (u + 1)).indicator
      (fun s ↦ weight b s * (((u + 1) / u ^ 2) * h u)) := by
  classical
  funext s; simp only [triangle, indicator_apply, mem_Iic]

private lemma triangle_col (b : Bool) (h : ℝ → ℝ) {u : ℝ} (hu : lo (!b) ≤ u) :
    ∫ s in Ici (lo b), triangle b h s u = weight (!b) u * h u := by
  rw [triangle_as_col, setIntegral_indicator measurableSet_Iic, Ici_inter_Iic,
    integral_mul_const, ← mul_assoc, weight_column b hu]

private lemma triangle_integrable_col (b : Bool) (h : ℝ → ℝ) (u : ℝ) :
    IntegrableOn (fun s ↦ triangle b h s u) (Ici (lo b)) := by
  rw [triangle_as_col, IntegrableOn, integrable_indicator_iff measurableSet_Iic,
    IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
  exact ((weight_ct b).mono Icc_subset_Ici_self).integrableOn_Icc.mul_const _

/-- Weighted mass is transferred exactly between the components. This also gives the
integrability on the target component needed to compare subsolutions with their transfers. -/
theorem weight_transfer (b : Bool) {h : ℝ → ℝ} (hm : Measurable h)
    (hi : IntegrableOn h (Ici (lo (!b)))) :
    IntegrableOn (fun s ↦ weight b s * transfer b h s) (Ici (lo b)) ∧
    (∫ s in Ici (lo b), weight b s * transfer b h s) = ∫ u in Ici (lo (!b)), weight (!b) u * h u := by
  have hn (u : ℝ) (hu : lo (!b) ≤ u) :
      (∫ s in Ici (lo b), ‖triangle b h s u‖) = weight (!b) u * |h u| := by
    calc
      _ = ∫ s in Ici (lo b), triangle b (fun t ↦ |h t|) s u := by
        apply setIntegral_congr_fun measurableSet_Ici
        intro s hs
        by_cases hsu : s ≤ u + 1
        · simp only [triangle, if_pos hsu, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (weight_mem b hs).1, abs_of_pos (kernel_pos ((one_le_lo _).trans hu))]
        · simp [triangle, hsu]
      _ = _ := triangle_col b _ hu
  have ht : Integrable (Function.uncurry (triangle b h))
      ((volume.restrict (Ici (lo b))).prod (volume.restrict (Ici (lo (!b))))) := by
    apply (integrable_prod_iff' (triangle_measurable b hm).aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ (triangle_integrable_col b h)
    · apply (weight_integrable (Integrable.abs hi)).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := lo (!b)))] with u hu
      exact (hn u hu).symm
  constructor
  · exact ht.integral_prod_left.congr (ae_of_all _ (triangle_row b h))
  · calc
      _ = ∫ s in Ici (lo b), ∫ u in Ici (lo (!b)), triangle b h s u :=
        integral_congr_ae (ae_of_all _ fun s ↦ (triangle_row b h s).symm)
      _ = ∫ u in Ici (lo (!b)), ∫ s in Ici (lo b), triangle b h s u := integral_integral_swap ht
      _ = _ := setIntegral_congr_fun measurableSet_Ici fun _ hu ↦ triangle_col b h hu

/-- Any continuous integrable subsolution is a fixed point: its weighted masses must
be ordered in *both* directions. No sign assumption is needed for this step. -/
theorem eq_transfer_of_le_transfer {K : Bool → ℝ → ℝ} (hc : ∀ b, Continuous (K b))
    (hi : ∀ b, IntegrableOn (K b) (Ici (lo b)))
    (hle : ∀ b s, lo b ≤ s → K b s ≤ transfer b (K (!b)) s) :
    ∀ b s, lo b ≤ s → K b s = transfer b (K (!b)) s := by
  let mass (b : Bool) := ∫ s in Ici (lo b), weight b s * K b s
  have hT (b : Bool) := weight_transfer b (hc (!b)).measurable (hi (!b))
  have hle' (b : Bool) : (fun s ↦ weight b s * K b s) ≤ᵐ[volume.restrict (Ici (lo b))]
      (fun s ↦ weight b s * transfer b (K (!b)) s) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := lo b))] with s hs
    exact mul_le_mul_of_nonneg_left (hle b s hs) (weight_mem b hs).1
  have hm (b : Bool) : mass b ≤ mass (!b) :=
    (integral_mono_ae (weight_integrable (hi b)) (hT b).1 (hle' b)).trans_eq (hT b).2
  intro b
  have hm' : mass b = mass (!b) := (hm b).antisymm (by simpa only [Bool.not_not] using hm (!b))
  have he := (integral_eq_iff_of_ae_le (weight_integrable (hi b)) (hT b).1 (hle' b)).mp
    (hm'.trans (hT b).2.symm)
  have he' : K b =ᵐ[volume.restrict (Ici (lo b))] transfer b (K (!b)) := by
    filter_upwards [he, ae_restrict_mem (μ := volume) (measurableSet_Ici (a := lo b)),
      (volume.restrict (Ici (lo b))).ae_ne (lo b)] with s hs hlo hne
    exact mul_left_cancel₀ (weight_pos b (lt_of_le_of_ne hlo hne.symm)).ne' hs
  exact fun s hs ↦ Measure.eqOn_of_ae_eq he' (hc b).continuousOn
    (continuous_transfer b (hi (!b))).continuousOn (by rw [interior_Ici, closure_Ioi]) hs

private lemma transfer_mono (b : Bool) {f g : ℝ → ℝ} (hf : IntegrableOn f (Ici (lo (!b))))
    (hg : IntegrableOn g (Ici (lo (!b)))) (hfg : ∀ u, lo (!b) ≤ u → f u ≤ g u) (s : ℝ) :
    transfer b f s ≤ transfer b g s := by
  have hsub := Ici_subset_Ici.mpr (lo_le_start b s)
  apply setIntegral_mono_on ((kernel_integrable (one_le_lo _) hf).mono_set hsub)
    ((kernel_integrable (one_le_lo _) hg).mono_set hsub) measurableSet_Ici
  intro u hu
  exact mul_le_mul_of_nonneg_left (hfg u (hsub hu)) (kernel_pos ((one_le_lo _).trans (hsub hu))).le

private lemma transfer_nonneg (b : Bool) {h : ℝ → ℝ} (hn : ∀ u, lo (!b) ≤ u → 0 ≤ h u) (s : ℝ) :
    0 ≤ transfer b h s := by
  apply setIntegral_nonneg measurableSet_Ici
  intro u hu
  have hu' := (lo_le_start b s).trans hu
  exact mul_nonneg (kernel_pos ((one_le_lo _).trans hu')).le (hn u hu')

private lemma transfer_neg (b : Bool) (h : ℝ → ℝ) (s : ℝ) :
    transfer b (fun u ↦ -h u) s = -transfer b h s := by simp [transfer, integral_neg]

/-- A nonnegative continuous input has zero transfer only if the entire integration tail
vanishes, including its left endpoint. -/
theorem zero_tail_of_transfer_eq_zero (b : Bool) {h : ℝ → ℝ} (hc : Continuous (h))
    (hi : IntegrableOn h (Ici (lo (!b)))) (hn : ∀ u, lo (!b) ≤ u → 0 ≤ h u)
    {s : ℝ} (hz : transfer b h s = 0) : ∀ u, max s (cut b) - 1 ≤ u → h u = 0 := by
  let a := max s (cut b) - 1
  have ha : lo (!b) ≤ a := lo_le_start b s
  have ha1 := (one_le_lo _).trans ha
  have hki := kernel_integrable ha1 (hi.mono_set (Ici_subset_Ici.mpr ha))
  have hn' : 0 ≤ᵐ[volume.restrict (Ici a)] (fun u ↦ ((u + 1) / u ^ 2) * h u) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := a))] with u hu
    exact mul_nonneg (kernel_pos (ha1.trans hu)).le (hn u (ha.trans hu))
  have he := (integral_eq_zero_iff_of_nonneg_ae hn' hki).1 hz
  have hk : ContinuousOn (fun u : ℝ ↦ (u + 1) / u ^ 2) (Ici a) :=
    (continuousOn_id.add continuousOn_const).div (continuousOn_id.pow 2) fun u hu ↦
      pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (ha1.trans hu)))
  have he' := Measure.eqOn_of_ae_eq he (hk.mul hc.continuousOn) continuousOn_const
    (by rw [interior_Ici, closure_Ioi])
  intro u hu
  exact (mul_eq_zero.mp (he' hu)).resolve_left (kernel_pos (ha1.trans hu)).ne'

/-- Nonnegativity requires no tail condition. Even weak signs at the two left
endpoints suffice. The fixed-point hypothesis is imposed only on the natural domains. -/
theorem nonneg_of_transfer {H : Bool → ℝ → ℝ} (hc : ∀ b, Continuous (H b))
    (hi : ∀ b, IntegrableOn (H b) (Ici (lo b)))
    (hfix : ∀ b s, lo b ≤ s → H b s = transfer b (H (!b)) s)
    (hfalse : 0 ≤ H false 2) (htrue : 0 ≤ H true 1) : ∀ b s, lo b ≤ s → 0 ≤ H b s := by
  let N (b : Bool) (s : ℝ) := max (-H b s) 0
  have hNc (b : Bool) : Continuous (N b) := (hc b).neg.max continuous_const
  have hNi (b : Bool) : IntegrableOn (N b) (Ici (lo b)) := Integrable.neg_part (hi b)
  have hN (b : Bool) (s : ℝ) : 0 ≤ N b s := le_max_right ..
  have hNfix : ∀ b s, lo b ≤ s → N b s = transfer b (N (!b)) s := by
    apply eq_transfer_of_le_transfer hNc hNi
    intro b s hs
    apply max_le _ (transfer_nonneg b (fun u _ ↦ hN (!b) u) s)
    calc
      -H b s = transfer b (fun u ↦ -H (!b) u) s := by rw [transfer_neg, hfix b s hs]
      _ ≤ _ := transfer_mono b (Integrable.neg (hi (!b))) (hNi (!b)) (fun _ _ ↦ le_max_left ..) s
  have hbase (b : Bool) : N b (lo b) = 0 := by
    cases b with
    | false => exact max_eq_right (neg_nonpos.mpr hfalse)
    | true => exact max_eq_right (neg_nonpos.mpr htrue)
  have hzero (b : Bool) : ∀ u, lo (!b) ≤ u → N (!b) u = 0 := by
    have hz := (hNfix b (lo b) le_rfl).symm.trans (hbase b)
    simpa only [max_eq_right (lo_le_cut b), cut_sub_one] using
      zero_tail_of_transfer_eq_zero b (hNc (!b)) (hNi (!b)) (fun u _ ↦ hN _ u) hz
  intro b u hu
  have hz : N b u = 0 := by simpa only [Bool.not_not] using hzero (!b) u (by simpa using hu)
  exact neg_nonpos.mp ((le_max_left (-H b u) 0).trans_eq hz)

/-- With weak signs at the endpoints, the only obstruction to strict positivity is a
*joint* zero tail. No separate tail hypothesis for each component is necessary. -/
theorem positive_of_transfer_no_joint_zero_tail {H : Bool → ℝ → ℝ} (hc : ∀ b, Continuous (H b))
    (hi : ∀ b, IntegrableOn (H b) (Ici (lo b)))
    (hfix : ∀ b s, lo b ≤ s → H b s = transfer b (H (!b)) s)
    (hfalse : 0 ≤ H false 2) (htrue : 0 ≤ H true 1)
    (htail : ¬ ∃ a : ℝ, ∀ b u, a ≤ u → H b u = 0) : ∀ b s, lo b ≤ s → 0 < H b s := by
  have hn := nonneg_of_transfer hc hi hfix hfalse htrue
  have hz (b : Bool) (s : ℝ) (hs : lo b ≤ s) (he : H b s = 0) :=
    zero_tail_of_transfer_eq_zero b (hc (!b)) (hi (!b)) (hn (!b)) ((hfix b s hs).symm.trans he)
  intro b s hs
  by_contra! hnp
  let a := max s (cut b) - 1
  have h₁ := hz b s hs (le_antisymm hnp (hn b s hs))
  have h₂ := hz (!b) a (lo_le_start b s) (h₁ a le_rfl)
  apply htail
  refine ⟨max a (max a (cut (!b)) - 1), fun d u hu ↦ ?_⟩
  by_cases hd : d = !b
  · subst d; exact h₁ u ((le_max_left ..).trans hu)
  · rw [Bool.eq_not_of_ne hd]
    exact h₂ u ((le_max_right ..).trans hu)

/-- Positive endpoint values already suffice for strict positivity at every finite point;
there is no need to supply even a joint-tail hypothesis in this case. Positivity propagates
one unit at a time because the transfer kernel is strictly positive at its left endpoint. -/
theorem positive_of_transfer {H : Bool → ℝ → ℝ} (hc : ∀ b, Continuous (H b))
    (hi : ∀ b, IntegrableOn (H b) (Ici (lo b)))
    (hfix : ∀ b s, lo b ≤ s → H b s = transfer b (H (!b)) s)
    (hfalse : 0 < H false 2) (htrue : 0 < H true 1) : ∀ b s, lo b ≤ s → 0 < H b s := by
  have hn := nonneg_of_transfer hc hi hfix hfalse.le htrue.le
  have hbase (b : Bool) : 0 < H b (lo b) := by cases b <;> assumption
  have hclamp (b : Bool) (s : ℝ) (hs : lo b ≤ s) (hsc : s ≤ cut b) : 0 < H b s := by
    have he : H b s = H b (lo b) := by
      rw [hfix b s hs, hfix b (lo b) le_rfl]
      simp only [transfer, max_eq_right hsc, max_eq_right (lo_le_cut b)]
    rw [he]; exact hbase b
  have hp (n : ℕ) : ∀ b s, lo b ≤ s → s ≤ (n : ℝ) + 2 → 0 < H b s := by
    induction n with
    | zero =>
      intro b s hs hs'
      have hs2 : s ≤ 2 := by simpa using hs'
      exact hclamp b s hs (hs2.trans (by cases b <;> norm_num))
    | succ n ih =>
      intro b s hs hs'
      by_cases hsc : s ≤ cut b
      · exact hclamp b s hs hsc
      have he : max s (cut b) = s := max_eq_left (le_of_not_ge hsc)
      have hprev := ih (!b) (s - 1) (by simpa only [he] using lo_le_start b s)
        (by push_cast at hs'; linarith)
      by_contra! hnp
      have hz := (hfix b s hs).symm.trans (le_antisymm hnp (hn b s hs))
      exact hprev.ne' (zero_tail_of_transfer_eq_zero b (hc (!b)) (hi (!b)) (hn (!b)) hz
        (s - 1) (by rw [he]))
  intro b s hs
  obtain ⟨n, hns⟩ := exists_nat_ge s
  exact hp n b s hs (by linarith)

/-- A single exponential majorant suffices for the `IntegrableOn` hypotheses above. -/
theorem integrableOn_of_exp_neg_bound {h : ℝ → ℝ} {a C : ℝ} (hc : ContinuousOn h (Ici a))
    (hb : ∀ x, a ≤ x → |h x| ≤ C * Real.exp (-x)) : IntegrableOn h (Ici a) := by
  have hi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_neg_Ioi a)
  apply (hi.const_mul C).mono' (hc.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := a))] with x hx
  exact hb x hx

end Profile4
