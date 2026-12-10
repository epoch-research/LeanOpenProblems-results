import FormalConjecturesUtil

/-!
# Quadrature with bounded prefix-mass discrepancy

On `(a,b]` place weight `w i` at each `x i`, `i ∈ S`. The prefix includes nodes
*equal* to its right endpoint. `quadrature_error_eq` is the interval Abel identity;
its continuum term uses integration by parts with `t ↦ t - a`.

The weights may even be signed and the nodes need not be distinct. The test
function is specified by its endpoint and the tail integrals of an integrable
`dF`; in particular there is no differentiability requirement at a kink.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Set MeasureTheory

variable {ι : Type*} (S : Finset ι) (x w : ι → ℝ) {a b : ℝ} {f dF : ℝ → ℝ}

/-- Total weight of nodes at or to the left of `t`. -/
def prefixMass (t : ℝ) : ℝ := ∑ i ∈ S with x i ≤ t, w i

/-- Discrepancy between the finite prefix mass and length from `a`. -/
def prefixDiscrepancy (a t : ℝ) : ℝ := prefixMass S x w t - (t - a)

private lemma mul_prefixMass_apply (dF : ℝ → ℝ) (t : ℝ) :
    dF t * prefixMass S x w t =
      ∑ i ∈ S, (Ici (x i)).indicator (fun u ↦ w i * dF u) t := by
  rw [prefixMass, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ≤ t <;> simp [indicator, hi, mul_comm]

private lemma intervalIntegrable_node (hd : IntervalIntegrable dF volume a b) (i : ι) :
    IntervalIntegrable ((Ici (x i)).indicator (fun t ↦ w i * dF t)) volume a b :=
  ⟨(hd.const_mul (w i)).1.indicator measurableSet_Ici,
   (hd.const_mul (w i)).2.indicator measurableSet_Ici⟩

private lemma intervalIntegrable_mul_prefixMass (hd : IntervalIntegrable dF volume a b) :
    IntervalIntegrable (fun t ↦ dF t * prefixMass S x w t) volume a b := by
  simp_rw [mul_prefixMass_apply S x w dF]
  simpa only [← Finset.sum_apply] using
    IntervalIntegrable.sum S (fun i _ ↦ intervalIntegrable_node x w hd i)

private lemma integral_indicator_node {c : ℝ} (hc : c ∈ Ioc a b) (g : ℝ → ℝ) :
    (∫ t in a..b, (Ici c).indicator g t) = ∫ t in c..b, g t := by
  have he : Ioc a b ∩ Ici c = Icc c b := by
    ext t
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hc.1.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [intervalIntegral.integral_of_le (hc.1.le.trans hc.2), setIntegral_indicator measurableSet_Ici,
    he, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc.2]

/-- Finite prefix Fubini: each atom contributes the tail integral from its node to `b`. -/
theorem integral_mul_prefixMass (hx : ∀ i ∈ S, x i ∈ Ioc a b)
    (hd : IntervalIntegrable dF volume a b) :
    (∫ t in a..b, dF t * prefixMass S x w t) = ∑ i ∈ S, w i * ∫ t in x i..b, dF t := by
  simp_rw [mul_prefixMass_apply S x w dF]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ intervalIntegrable_node x w hd i)]
  exact Finset.sum_congr rfl fun i hi ↦
    (integral_indicator_node (hx i hi) _).trans (intervalIntegral.integral_const_mul _ _)

/-- Lebesgue analogue of finite prefix Fubini, written as integration by parts.
The tail formula already implies continuity of `f` on the interval. -/
theorem integral_eq_endpoint_sub_of_tail (hab : a ≤ b) (hd : IntervalIntegrable dF volume a b)
    (htail : ∀ y ∈ Icc a b, f b - f y = ∫ t in y..b, dF t) :
    (∫ t in a..b, f t) = f b * (b - a) - ∫ t in a..b, dF t * (t - a) := by
  let u := fun y ↦ ∫ t in b..y, dF t
  have hu : AbsolutelyContinuousOnInterval u a b :=
    hd.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
  have hv : AbsolutelyContinuousOnInterval (fun t ↦ t - a) a b :=
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hdu : (∫ t in a..b, deriv u t * (t - a)) = ∫ t in a..b, dF t * (t - a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd.ae_hasDerivAt_integral] with t ht htab
    exact congrArg (· * (t - a)) (ht (uIoc_subset_uIcc htab) b right_mem_uIcc).deriv
  have hi : (∫ t in a..b, u t) = -(∫ t in a..b, dF t * (t - a)) := by
    simpa only [deriv_sub_const, deriv_id'', mul_one, show u b = 0 by simp [u], zero_mul,
      sub_self, mul_zero, sub_zero, zero_sub, hdu] using hu.integral_mul_deriv_eq_deriv_mul hv
  have heq : EqOn f (fun y ↦ f b + u y) (uIcc a b) := by
    intro y hy
    have h := htail y (uIcc_of_le hab ▸ hy)
    change f y = f b + ∫ t in b..y, dF t
    rw [intervalIntegral.integral_symm y b]
    linarith
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add intervalIntegrable_const
    hu.continuousOn.intervalIntegrable, intervalIntegral.integral_const, hi, smul_eq_mul]
  ring

/-- Interval Abel identity for the quadrature error, including the discrepancy at `b`. -/
theorem quadrature_error_eq (hab : a ≤ b) (hx : ∀ i ∈ S, x i ∈ Ioc a b)
    (hd : IntervalIntegrable dF volume a b)
    (htail : ∀ y ∈ Icc a b, f b - f y = ∫ t in y..b, dF t) :
    (∑ i ∈ S, w i * f (x i)) - (∫ t in a..b, f t) =
      f b * prefixDiscrepancy S x w a b - ∫ t in a..b, dF t * prefixDiscrepancy S x w a t := by
  have hb : prefixMass S x w b = ∑ i ∈ S, w i := by
    rw [prefixMass, Finset.filter_eq_self.mpr (fun i hi ↦ (hx i hi).2)]
  have hs : (∑ i ∈ S, w i * f (x i)) = f b * prefixMass S x w b -
      ∫ t in a..b, dF t * prefixMass S x w t := by
    rw [hb, integral_mul_prefixMass S x w hx hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← htail _ (Ioc_subset_Icc_self (hx i hi))]
    ring
  have he (t : ℝ) : dF t * prefixDiscrepancy S x w a t =
      dF t * prefixMass S x w t - dF t * (t - a) := mul_sub ..
  simp_rw [he]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_prefixMass S x w hd)
    (hd.mul_continuousOn (g := fun t ↦ t - a) (by fun_prop)),
    integral_eq_endpoint_sub_of_tail hab hd htail, hs, prefixDiscrepancy]
  ring

/-- A uniform bound on prefix discrepancy controls the weighted quadrature error
by the endpoint value and the integral of the absolute derivative. -/
theorem abs_quadrature_error_le {M : ℝ} (hab : a ≤ b) (hx : ∀ i ∈ S, x i ∈ Ioc a b)
    (hd : IntervalIntegrable dF volume a b)
    (htail : ∀ y ∈ Icc a b, f b - f y = ∫ t in y..b, dF t)
    (hE : ∀ t ∈ Icc a b, |prefixDiscrepancy S x w a t| ≤ M) :
    |(∑ i ∈ S, w i * f (x i)) - (∫ t in a..b, f t)| ≤ M * (|f b| + ∫ t in a..b, |dF t|) := by
  let E := prefixDiscrepancy S x w a
  have hi : |∫ t in a..b, dF t * E t| ≤ M * ∫ t in a..b, |dF t| := calc
    _ ≤ ∫ t in a..b, M * |dF t| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hd.abs.const_mul M)
      exact Filter.Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _
  rw [quadrature_error_eq S x w hab hx hd htail]
  calc
    _ ≤ |f b * E b| + |∫ t in a..b, dF t * E t| := abs_sub ..
    _ ≤ |f b| * M + M * ∫ t in a..b, |dF t| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hE b ⟨hab, le_rfl⟩) (abs_nonneg _)) hi
    _ = _ := by ring

/-- On `[0,b]`, a quadratic endpoint bound and a linear derivative bound give
`2 M K b² / L³`. This includes `b = 0`; the scale `L` is positive. -/
theorem abs_quadrature_error_le_quadratic {M K L : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hL : 0 < L)
    (hx : ∀ i ∈ S, x i ∈ Ioc 0 b) (hd : IntervalIntegrable dF volume 0 b)
    (htail : ∀ y ∈ Icc 0 b, f b - f y = ∫ t in y..b, dF t)
    (hE : ∀ t ∈ Icc 0 b, |prefixDiscrepancy S x w 0 t| ≤ M)
    (hfb : |f b| ≤ K * b ^ 2 / L ^ 3) (hd_bound : ∀ t ∈ Icc 0 b, |dF t| ≤ K * t / L ^ 3) :
    |(∑ i ∈ S, w i * f (x i)) - (∫ t in 0..b, f t)| ≤ 2 * M * K * b ^ 2 / L ^ 3 := by
  have hM := (abs_nonneg _).trans (hE b ⟨hb, le_rfl⟩)
  have hi : (∫ t in 0..b, |dF t|) ≤ K * b ^ 2 / L ^ 3 := calc
    _ ≤ ∫ t in 0..b, K * t / L ^ 3 := intervalIntegral.integral_mono_on hb hd.abs
      (ContinuousOn.intervalIntegrable (by fun_prop)) hd_bound
    _ = (K * b ^ 2 / L ^ 3) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
      ring
    _ ≤ _ := half_le_self (by positivity)
  calc
    _ ≤ M * (|f b| + ∫ t in 0..b, |dF t|) := abs_quadrature_error_le S x w hb hx hd htail hE
    _ ≤ M * (K * b ^ 2 / L ^ 3 + K * b ^ 2 / L ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add hfb hi) hM
    _ = _ := by ring

private lemma sub_eq_integral_off_finset (s : Finset ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : IntervalIntegrable dF volume a b)
    (hder : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f (dF t) t) :
    f b - f a = ∫ t in a..b, dF t := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun t ht ↦ hder t ht (by simp)) hd).symm
  | insert c s _ ih =>
    -- On intervals not straddling `c` it is enough to exclude just `s`.
    have piece {l r : ℝ} (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) (hc : c ∉ Ioo l r) :
        f r - f l = ∫ t in l..r, dF t := by
      apply ih hlr (hf.mono (Icc_subset_Icc hl hr)) (hd.mono_set (uIcc_subset_uIcc
        (mem_uIcc_of_le hl (hlr.trans hr)) (mem_uIcc_of_le (hl.trans hlr) hr)))
      intro t ht hts
      apply hder t (Ioo_subset_Ioo hl hr ht)
      simpa only [Finset.mem_insert, not_or] using And.intro (fun h : t = c ↦ hc (h ▸ ht)) hts
    by_cases hc : c ∈ Ioo a b
    · have hint := (IntervalIntegrable.trans_iff (Icc_subset_uIcc (Ioo_subset_Icc_self hc))).mp hd
      rw [← intervalIntegral.integral_add_adjacent_intervals hint.1 hint.2,
        ← piece le_rfl hc.1.le hc.2.le (by simp), ← piece hc.1.le hc.2.le le_rfl (by simp)]
      abel
    · exact piece le_rfl hab le_rfl hc

/-- Supply the tail hypothesis of `abs_quadrature_error_le` from the ordinary
FTC off finitely many kinks. No derivative is required at the endpoints or at
points of `s` (use `{c}` for a single kink). -/
theorem tail_integral_of_hasDerivAt_off_finset (s : Finset ℝ) (hf : ContinuousOn f (Icc a b))
    (hd : IntervalIntegrable dF volume a b)
    (hder : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f (dF t) t) :
    ∀ y ∈ Icc a b, f b - f y = ∫ t in y..b, dF t := by
  intro y hy
  exact sub_eq_integral_off_finset s hy.2 (hf.mono (Icc_subset_Icc_left hy.1))
    (hd.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hy)))
    (fun t ht ↦ hder t ⟨hy.1.trans_lt ht.1, ht.2⟩)

end Profile4
