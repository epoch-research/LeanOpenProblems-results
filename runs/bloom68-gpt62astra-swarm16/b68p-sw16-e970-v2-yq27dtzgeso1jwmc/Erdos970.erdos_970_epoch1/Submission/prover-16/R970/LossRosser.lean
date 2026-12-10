import Mathlib

/-!
# Mass and moment estimates for the finite Rosser loss recursion

All kernels are real functions of a real variable, extended by zero off their
specified rays. Integrals are Lebesgue integrals; `Ici b` includes its left
endpoint. The key Fubini calculation is `integral_shiftedTail`: the horizontal
section of the integration region at `t ≥ a` has length `t - a`.

Applying this calculation twice gives `mass_balance`. Since `monotone_L` makes
the loss moment nondecreasing, `integral_B_le_two` bounds the mass uniformly in
the depth, and `L_le_two_div` gives the pointwise estimate.
-/

namespace Erdos970.LossRosser

open Set MeasureTheory Filter Function

noncomputable section

/-- The tail with the lower limit shifted back by one. -/
def shiftedTail (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ici (x - 1), f t

private def wedge (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 + 1 then f p.2 else 0

private theorem measurable_wedge {f : ℝ → ℝ} (hf : Measurable f) : Measurable (wedge f) :=
  (hf.comp measurable_snd).ite (measurableSet_le measurable_fst (measurable_snd.add_const 1))
    measurable_const

private theorem wedge_right (f : ℝ → ℝ) (x : ℝ) :
    (fun t => wedge f (x, t)) = (Ici (x - 1)).indicator f := by
  funext t
  simp [wedge, Set.indicator]

private theorem wedge_left (f : ℝ → ℝ) (t : ℝ) :
    (fun x => wedge f (x, t)) = (Iic (t + 1)).indicator (fun _ => f t) := by
  rfl

theorem measurable_shiftedTail {f : ℝ → ℝ} (hf : Measurable f) : Measurable (shiftedTail f) := by
  have hm := (measurable_wedge hf).stronglyMeasurable.integral_prod_right' (ν := volume)
  change Measurable (fun x : ℝ => ∫ t in Ici (x - 1), f t)
  simpa only [wedge_right, integral_indicator measurableSet_Ici] using hm.measurable

private theorem integral_wedge_left (f : ℝ → ℝ) {a t : ℝ} (ht : a ≤ t) :
    ∫ x in Ici (a + 1), wedge f (x, t) = (t - a) * f t := by
  rw [wedge_left, setIntegral_indicator measurableSet_Iic, Ici_inter_Iic, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-- Integrating the shifted tail on `[a+1,∞)` gives the first moment about `a`
    on `[a,∞)`. This holds even for signed measurable `f`; only integrability
    of the weighted input is needed. -/
theorem integral_shiftedTail (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun t => (t - a) * f t) (Ici a)) :
    ∫ x in Ici (a + 1), shiftedTail f x = ∫ t in Ici a, (t - a) * f t := by
  have hprod : Integrable (wedge f) ((volume.restrict (Ici (a + 1))).prod
      (volume.restrict (Ici a))) := by
    apply (integrable_prod_iff' (measurable_wedge hf).aestronglyMeasurable).2
    constructor
    · refine Eventually.of_forall (fun t => ?_)
      rw [wedge_left]
      apply (integrableOn_indicator_iff measurableSet_Iic).2
      rw [inter_comm, Ici_inter_Iic]
      exact integrableOn_const isCompact_Icc.measure_ne_top
    · refine hi.norm.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
      have hn : (fun x => ‖wedge f (x, t)‖) = fun x => wedge (fun u => ‖f u‖) (x, t) := by
        funext x
        by_cases h : x ≤ t + 1 <;> simp [wedge, h]
      change ‖(t - a) * f t‖ = ∫ x in Ici (a + 1), ‖wedge f (x, t)‖
      rw [hn, integral_wedge_left _ ht, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  calc
    _ = ∫ x in Ici (a + 1), ∫ t in Ici a, wedge f (x, t) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change shiftedTail f x = ∫ t in Ici a, wedge f (x, t)
      rw [wedge_right, setIntegral_indicator measurableSet_Ici,
        inter_eq_right.mpr (Ici_subset_Ici.mpr (by change a + 1 ≤ x at hx; linarith : a ≤ x - 1))]
      rfl
    _ = ∫ t in Ici a, ∫ x in Ici (a + 1), wedge f (x, t) :=
      integral_integral_swap (f := fun x t => wedge f (x, t)) hprod
    _ = _ := setIntegral_congr_fun measurableSet_Ici (fun t ht => integral_wedge_left f ht)

/-- Divide a shifted tail by its argument on `[a,∞)`; set it to zero elsewhere. -/
def step (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if a ≤ x then shiftedTail f x / x else 0

/-- The moment form of `integral_shiftedTail` for the normalized operator. -/
theorem integral_mul_step (a : ℝ) (ha : 0 < a + 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun t => (t - a) * f t) (Ici a)) :
    ∫ x in Ici (a + 1), x * step (a + 1) f x = ∫ t in Ici a, (t - a) * f t := by
  rw [← integral_shiftedTail a hf hi]
  apply setIntegral_congr_fun measurableSet_Ici
  intro x hx
  change a + 1 ≤ x at hx
  change x * step (a + 1) f x = shiftedTail f x
  rw [step, if_pos hx]
  field_simp [(ha.trans_le hx).ne']

/-- A bounded, nonnegative measurable kernel with support in `[lo,hi]`. -/
structure KernelOn (lo hi : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ f
  bounded : ∃ C : ℝ, ∀ x, f x ≤ C
  supp : support f ⊆ Icc lo hi

variable {lo hi : ℝ} {f g : ℝ → ℝ}

theorem KernelOn.compact (h : KernelOn lo hi f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.supp

/-- In particular every continuous weight, not only the two weights in the moment identities,
    is integrable against such a kernel. -/
theorem KernelOn.integrable_weight (h : KernelOn lo hi f) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun t => w t * f t) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right w f).trans h.supp)).1
  obtain ⟨C, hC⟩ := h.bounded
  have hw' : IntegrableOn w (Icc lo hi) := hw.integrableOn_Icc
  exact hw'.mul_bdd h.measurable.aestronglyMeasurable (c := C) <| Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h.nonneg x)]
    exact hC x

theorem KernelOn.integrable (h : KernelOn lo hi f) : Integrable f := by
  simpa using h.integrable_weight (w := fun _ => 1) continuous_const

theorem KernelOn.zero (lo hi : ℝ) : KernelOn lo hi (fun _ => 0) :=
  ⟨measurable_const, fun _ => le_rfl, ⟨0, fun _ => le_rfl⟩, by simp⟩

/-- Applying `step` moves the right end of the support by at most one. -/
theorem KernelOn.apply_step (h : KernelOn lo hi f) (a : ℝ) (ha : 1 ≤ a) :
    KernelOn a (hi + 1) (step a f) := by
  have htot : 0 ≤ ∫ t, f t := integral_nonneg h.nonneg
  refine ⟨((measurable_shiftedTail h.measurable).div measurable_id).ite measurableSet_Ici
    measurable_const, ?_, ⟨∫ t, f t, ?_⟩, support_subset_iff'.2 ?_⟩
  · intro x
    by_cases hx : a ≤ x
    · change 0 ≤ step a f x
      rw [step, if_pos hx]
      exact div_nonneg (integral_nonneg h.nonneg) (by linarith)
    · simp [step, hx]
  · intro x
    by_cases hx : a ≤ x
    · rw [step, if_pos hx]
      have hle : shiftedTail f x ≤ ∫ t, f t :=
        setIntegral_le_integral h.integrable (Eventually.of_forall h.nonneg)
      exact (div_le_div_of_nonneg_right hle (by linarith : 0 ≤ x)).trans
        (div_le_self htot (ha.trans hx))
    · simpa [step, hx] using htot
  · intro x hx
    by_cases hax : a ≤ x
    · have hgt : hi + 1 < x := lt_of_not_ge (fun hle => hx ⟨hax, hle⟩)
      have hz : shiftedTail f x = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        change x - 1 ≤ t at ht
        apply support_subset_iff'.1 h.supp t
        intro hmem
        linarith [hmem.2]
      simp [step, hax, hz]
    · simp [step, hax]

/-- Fill `[0,2)` with ones, retain the old loss at and above 2, and vanish below 0. -/
def extend (f : ℝ → ℝ) (t : ℝ) : ℝ := if 2 ≤ t then f t else if 0 ≤ t then 1 else 0

theorem extend_of_ge {t : ℝ} (ht : 2 ≤ t) : extend f t = f t := if_pos ht

theorem extend_of_mem_Ico {t : ℝ} (ht : t ∈ Ico 0 2) : extend f t = 1 := by
  simp [extend, not_le.mpr ht.2, ht.1]

theorem extend_of_neg {t : ℝ} (ht : t < 0) : extend f t = 0 := by
  simp [extend, show ¬ 2 ≤ t by linarith, not_le.mpr ht]

theorem KernelOn.apply_extend (h : KernelOn 2 hi f) (hhi : 2 ≤ hi) :
    KernelOn 0 hi (extend f) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.measurable.ite measurableSet_Ici (measurable_const.ite measurableSet_Ici measurable_const),
    ?_, ⟨max 1 C, ?_⟩, support_subset_iff'.2 ?_⟩
  · intro t
    change 0 ≤ extend f t
    by_cases ht : 2 ≤ t
    · rw [extend_of_ge ht]; exact h.nonneg t
    · by_cases ht' : 0 ≤ t
      · rw [extend_of_mem_Ico ⟨ht', lt_of_not_ge ht⟩]; norm_num
      · rw [extend_of_neg (lt_of_not_ge ht')]
  · intro t
    by_cases ht : 2 ≤ t
    · rw [extend_of_ge ht]; exact (hC t).trans (le_max_right ..)
    · by_cases ht' : 0 ≤ t
      · rw [extend_of_mem_Ico ⟨ht', lt_of_not_ge ht⟩]; exact le_max_left ..
      · rw [extend_of_neg (lt_of_not_ge ht')]; exact zero_le_one.trans (le_max_left ..)
  · intro t ht
    by_cases ht2 : 2 ≤ t
    · rw [extend_of_ge ht2]
      exact support_subset_iff'.1 h.supp t (fun hmem => ht ⟨by linarith, hmem.2⟩)
    · exact extend_of_neg (lt_of_not_ge (fun hz => ht ⟨hz, (lt_of_not_ge ht2).le.trans hhi⟩))

/-- The boundary fill has first moment exactly two. -/
theorem integral_mul_extend (hf : IntegrableOn (fun t => t * f t) (Ici 2)) :
    ∫ t in Ici 0, t * extend f t = 2 + ∫ t in Ici 2, t * f t := by
  have he₁ : EqOn (fun t => t * extend f t) id (Ico 0 2) := fun t ht => by
    simp [extend_of_mem_Ico ht]
  have he₂ : EqOn (fun t => t * extend f t) (fun t => t * f t) (Ici 2) := fun t ht => by
    simp [extend_of_ge ht]
  have hi₁ : IntegrableOn id (Ico (0 : ℝ) 2) :=
    continuous_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hd : Disjoint (Ico (0 : ℝ) 2) (Ici 2) :=
    disjoint_left.2 (fun _ ht => not_le.mpr ht.2)
  calc
    _ = (∫ t in Ico 0 2, t * extend f t) + ∫ t in Ici 2, t * extend f t := by
      rw [← setIntegral_union hd measurableSet_Ici (hi₁.congr_fun he₁.symm measurableSet_Ico)
        (hf.congr_fun he₂.symm measurableSet_Ici), Ico_union_Ici_eq_Ici (by norm_num)]
    _ = (∫ t in Ico (0 : ℝ) 2, t) + ∫ t in Ici 2, t * f t := by
      rw [setIntegral_congr_fun measurableSet_Ico he₁, setIntegral_congr_fun measurableSet_Ici he₂]
      rfl
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 by norm_num),
        integral_id]
      norm_num

/-- Loss at finite depth `n`. At depth zero there is no loss. -/
def L : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => step 2 (step 1 (extend (L n)))

/-- Intermediate kernel. Only positive depths are needed; `B 0` is set to zero. -/
def B : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => step 1 (extend (L n))

@[simp] theorem L_zero : L 0 = 0 := rfl
@[simp] theorem B_zero : B 0 = 0 := rfl

theorem B_succ (n : ℕ) : B (n + 1) = step 1 (extend (L n)) := rfl

theorem L_succ (n : ℕ) : L (n + 1) = step 2 (B (n + 1)) := rfl

theorem B_succ_apply (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    B (n + 1) y = (∫ t in Ici (y - 1), extend (L n) t) / y := by
  rw [B_succ, step, if_pos hy, shiftedTail]

theorem L_succ_apply (n : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    L (n + 1) x = (∫ y in Ici (x - 1), B (n + 1) y) / x := by
  rw [L_succ, step, if_pos hx, shiftedTail]

/-- Explicit support bounds also certify measurability, nonnegativity and boundedness. -/
theorem L_kernel (n : ℕ) : KernelOn 2 (2 * (n : ℝ) + 2) (L n) := by
  induction n with
  | zero => exact KernelOn.zero _ _
  | succ n ih =>
    rw [show 2 * ((n + 1 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) + 2 + 1 + 1 by push_cast; ring]
    have h := ih.apply_extend (le_add_of_nonneg_left (by positivity))
    exact (h.apply_step 1 (by norm_num)).apply_step 2 (by norm_num)

theorem extend_L_kernel (n : ℕ) : KernelOn 0 (2 * (n : ℝ) + 2) (extend (L n)) :=
  (L_kernel n).apply_extend (le_add_of_nonneg_left (by positivity))

theorem B_kernel (n : ℕ) : KernelOn 1 (2 * (n : ℝ) + 1) (B n) := by
  cases n with
  | zero => exact KernelOn.zero _ _
  | succ n =>
    rw [show 2 * ((n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 + 1 by push_cast; ring]
    exact (extend_L_kernel n).apply_step 1 (by norm_num)

theorem L_hasCompactSupport (n : ℕ) : HasCompactSupport (L n) := (L_kernel n).compact

theorem B_hasCompactSupport (n : ℕ) : HasCompactSupport (B n) := (B_kernel n).compact

theorem extend_mono (hle : f ≤ g) : extend f ≤ extend g := by
  intro t
  by_cases ht : 2 ≤ t <;> simp [extend, ht, hle t]

theorem step_mono (a : ℝ) (ha : 0 ≤ a) (hf : Integrable f) (hg : Integrable g) (hle : f ≤ g) :
    step a f ≤ step a g := by
  intro x
  by_cases hx : a ≤ x
  · simp only [step, if_pos hx]
    exact div_le_div_of_nonneg_right (setIntegral_mono hf.integrableOn hg.integrableOn hle) (ha.trans hx)
  · simp [step, hx]

/-- Increasing the truncation depth cannot decrease the loss. -/
theorem monotone_L : Monotone L := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (L_kernel 1).nonneg
  | succ n ih =>
    apply step_mono 2 (by norm_num) (B_kernel (n + 1)).integrable (B_kernel (n + 2)).integrable
    exact step_mono 1 (by norm_num) (extend_L_kernel n).integrable (extend_L_kernel (n + 1)).integrable
      (extend_mono ih)

/-- First Fubini calculation: the outer normalization at `x` cancels. -/
theorem moment_L_succ (n : ℕ) :
    ∫ x in Ici 2, x * L (n + 1) x = ∫ y in Ici 1, (y - 1) * B (n + 1) y := by
  have hB := B_kernel (n + 1)
  simpa only [L_succ, one_add_one_eq_two] using integral_mul_step 1 (by norm_num) hB.measurable
    (hB.integrable_weight (w := fun t => t - 1) (by fun_prop)).integrableOn

/-- Second Fubini calculation: the intermediate moment is the boundary contribution
    `∫₀² t dt = 2` plus the preceding loss moment. -/
theorem moment_B_succ (n : ℕ) :
    ∫ y in Ici 1, y * B (n + 1) y = 2 + ∫ t in Ici 2, t * L n t := by
  have he := extend_L_kernel n
  calc
    _ = ∫ t in Ici 0, t * extend (L n) t := by
      simpa only [B_succ, zero_add, sub_zero] using integral_mul_step 0 (by norm_num) he.measurable
        (he.integrable_weight (w := fun t => t - 0) (by fun_prop)).integrableOn
    _ = _ := integral_mul_extend ((L_kernel n).integrable_weight continuous_id).integrableOn

/-- Exact mass budget before discarding the nonnegative increment of the loss moment. -/
theorem mass_balance (n : ℕ) :
    (∫ y in Ici 1, B (n + 1) y) + (∫ x in Ici 2, x * L (n + 1) x) =
      2 + ∫ x in Ici 2, x * L n x := by
  have hB := B_kernel (n + 1)
  rw [moment_L_succ, ← moment_B_succ, ← integral_add hB.integrable.integrableOn
    (hB.integrable_weight (w := fun y => y - 1) (by fun_prop)).integrableOn]
  apply setIntegral_congr_fun measurableSet_Ici
  intro y _
  change B (n + 1) y + (y - 1) * B (n + 1) y = y * B (n + 1) y
  ring

/-- The mass of every intermediate kernel is at most two, uniformly in the depth. -/
theorem integral_B_le_two (n : ℕ) : (∫ y in Ici 1, B n y) ≤ 2 := by
  cases n with
  | zero => norm_num [B]
  | succ n =>
    have hm : (∫ x in Ici 2, x * L n x) ≤ ∫ x in Ici 2, x * L (n + 1) x := by
      apply setIntegral_mono_on ((L_kernel n).integrable_weight continuous_id).integrableOn
        ((L_kernel (n + 1)).integrable_weight continuous_id).integrableOn measurableSet_Ici
      intro x hx
      exact mul_le_mul_of_nonneg_left (monotone_L (Nat.le_succ n) x)
        ((by norm_num : (0 : ℝ) ≤ 2).trans hx)
    linarith [mass_balance n]

/-- Uniform pointwise loss estimate on its natural ray. -/
theorem L_le_two_div (n : ℕ) {s : ℝ} (hs : 2 ≤ s) : L n s ≤ 2 / s := by
  cases n with
  | zero => exact div_nonneg (by norm_num) (by linarith)
  | succ n =>
    rw [L_succ_apply n hs]
    apply div_le_div_of_nonneg_right _ (by linarith)
    refine le_trans ?_ (integral_B_le_two (n + 1))
    have hB := B_kernel (n + 1)
    exact setIntegral_mono_set hB.integrable.integrableOn (Eventually.of_forall hB.nonneg)
      (Eventually.of_forall (fun t ht => (by linarith : (1 : ℝ) ≤ s - 1).trans ht))

end
end Erdos970.LossRosser
