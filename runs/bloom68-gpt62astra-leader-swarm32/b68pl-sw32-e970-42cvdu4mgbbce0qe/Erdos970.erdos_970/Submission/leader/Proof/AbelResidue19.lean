import FormalConjecturesUtil
import Submission.Proof.Thin7

/-! # Effective continuation from an arithmetic summatory estimate

Mellin continuation and a quantitative truncation formula in the presence of
one real main term. Intended, for instance, to use nonnegative Dirichlet
convolutions evaluated between the summatory-error exponent and the pole.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Complex Asymptotics Set Filter MeasureTheory
open scoped Topology
namespace Erdos970.AbelResidue19
noncomputable section

def S (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k

def R (f : ℕ → ℝ) (A : ℝ) : ℝ → ℂ :=
  (Ioi 1).indicator (fun t ↦ ((S f t - A*t : ℝ) : ℂ))

/-- All parameters are explicit in this version of a summatory estimate. -/
def ErrorBound (f : ℕ → ℝ) (A K θ : ℝ) : Prop :=
  ∀ x ≥ 1, |S f x - A*x| ≤ K*x^θ

lemma ErrorBound.of_nat {f : ℕ → ℝ} {A K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : ∀ n : ℕ, 0 < n → |(∑ k ∈ Finset.Icc 1 n, f k) - A*n| ≤ K*(n:ℝ)^θ) :
    ErrorBound f A (K+|A|) θ := by
  intro x hx
  have h0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
  have h2 := h ⌊x⌋₊ h1
  have h3 : |(⌊x⌋₊:ℝ)-x| ≤ 1 := by
    rw [abs_of_nonpos (by linarith [Nat.floor_le h0])]
    linarith [Nat.lt_floor_add_one x]
  have h4 : (⌊x⌋₊:ℝ)^θ ≤ x^θ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le h0) hθ
  have h5 := Real.one_le_rpow hx hθ
  calc
    |S f x-A*x| = |(S f x - A*⌊x⌋₊) + A*((⌊x⌋₊:ℝ)-x)| := by ring_nf
    _ ≤ |S f x - A*⌊x⌋₊| + |A| * |(⌊x⌋₊:ℝ)-x| := by rw [← abs_mul]; exact abs_add_le ..
    _ ≤ (K+|A|)*x^θ := by
      change |S f x - A*⌊x⌋₊| ≤ _ at h2
      rw [add_mul]
      exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h4 hK))
        (mul_le_mul_of_nonneg_left (h3.trans h5) (abs_nonneg _))

lemma R_measurable (f : ℕ → ℝ) (A : ℝ) : Measurable (R f A) := by
  apply Measurable.indicator _ measurableSet_Ioi
  apply Complex.measurable_ofReal.comp
  exact ((measurable_of_countable (fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k)).comp
    (measurable_id.nat_floor (R:=ℝ))).sub (measurable_const.mul measurable_id)

private lemma R_norm {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (x : ℝ) : ‖R f A x‖ ≤ K * ‖x^θ‖ := by
  by_cases hx : 1 < x
  · have hx0 : 0 ≤ x := by linarith
    rw [R,indicator_of_mem (s:=Ioi 1) hx,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    exact h x hx.le
  · rw [R,indicator_of_notMem (s:=Ioi 1) hx,norm_zero]; exact mul_nonneg hK (norm_nonneg _)

private lemma R_loc {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) : LocallyIntegrableOn (R f A) (Ioi 0) := by
  apply (((continuous_const (y:=K)).mul (Real.continuous_rpow_const hθ)).locallyIntegrable.locallyIntegrableOn (Ioi 0)).mono
    (R_measurable f A).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by simpa only [Pi.mul_apply,norm_mul, Real.norm_of_nonneg hK] using R_norm h hK x

private lemma R_top {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K) :
    R f A =O[atTop] fun t : ℝ ↦ t ^ (-(-θ)) := by
  simp only [neg_neg]
  exact IsBigO.of_bound K (Eventually.of_forall (R_norm h hK))

private lemma R_bot (f : ℕ → ℝ) (A b : ℝ) : R f A =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-b) := by
  apply IsBigO.of_bound 0
  filter_upwards [nhdsWithin_le_nhds <| Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
  simp [R,show ¬ 1<x from not_lt_of_ge (le_of_lt hx)]

lemma mellin_regular {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) {z : ℂ} (hz : θ < z.re) : DifferentiableAt ℂ (fun s ↦ mellin (R f A) (-s)) z := by
  exact (mellin_differentiableAt_of_isBigO_rpow (R_loc h hK hθ) (R_top h hK) (by simpa using hz)
    (R_bot f A ((-z).re-1)) (by linarith)).comp z differentiableAt_id.neg

lemma mellin_eq_tail (f : ℕ → ℝ) (A : ℝ) (z : ℂ) :
    mellin (R f A) (-z) = ∫ t in Ioi (1:ℝ), ((S f t-A*t:ℝ):ℂ)*(t:ℂ)^(-z-1) := by
  change (∫ t in Ioi (0:ℝ), (t:ℂ)^(-z-1)* (Ioi 1).indicator (fun t : ℝ ↦ ((S f t-A*t:ℝ):ℂ)) t) = _
  have he : (fun t : ℝ ↦ (t:ℂ)^(-z-1) * (Ioi 1).indicator (fun t : ℝ ↦ ((S f t-A*t:ℝ):ℂ)) t) =
      (Ioi 1).indicator (fun t : ℝ ↦ (t:ℂ)^(-z-1) * ((S f t-A*t:ℝ):ℂ)) :=
    funext fun t ↦ (indicator_mul_right (i:=t) (Ioi 1) (fun u : ℝ ↦ (u:ℂ)^(-z-1)) (fun u : ℝ ↦ ((S f u-A*u:ℝ):ℂ))).symm
  rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm ..

lemma tail_integrable {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) {z : ℂ} (hz : θ < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((S f t-A*t:ℝ):ℂ)*(t:ℂ)^(-z-1)) (Ioi 1) := by
  have conv := mellinConvergent_of_isBigO_rpow (R_loc h hK hθ) (R_top h hK) (by simpa using hz : (-z).re < -θ)
    (R_bot f A ((-z).re-1)) (by linarith)
  simp only [MellinConvergent, smul_eq_mul] at conv
  refine (conv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp [R,ht,mul_comm]

/-- Pole-cancelled Riemann zeta function. -/
def Z := Function.update (fun z : ℂ ↦ (z-1)*riemannZeta z) 1 1

lemma Z_differentiable : Differentiable ℂ Z := by
  have h1 : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ Z z := by
    intro z hz
    refine ((_root_.differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..
  intro z
  rcases eq_or_ne z 1 with rfl|hz
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using h1 t ht
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact h1 z hz

private lemma cpow_id {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t:ℂ) * (t:ℂ)^(-s-1) = (t:ℂ)^(-s) := by
  have e := Complex.cpow_add (x:=(t:ℂ)) 1 (-s-1) (by exact_mod_cast ht.ne')
  simpa only [Complex.cpow_one, show 1 + (-s-1) = -s by ring] using e.symm

private lemma S_bigO {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : θ ≤ 1) : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (f k : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n:ℝ)^(1:ℝ) := by
  apply IsBigO.of_bound (K+|A|)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := h (n:ℝ) hn'
  rw [S,Nat.floor_natCast] at he
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg _), add_mul]
  calc
    _ = |((∑ k ∈ Finset.Icc 1 n, f k) - A*n) + A*n| := by ring_nf
    _ ≤ |(∑ k ∈ Finset.Icc 1 n, f k) - A*n| + |A*n| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
      gcongr
      exact he.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hn' hθ).trans_eq
        (Real.rpow_one _)) hK)

/-- Exact integral obtained on the original half-plane of convergence. -/
lemma at_right {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable (fun n ↦ (f n:ℂ)) s) :
    LSeries (fun n ↦ (f n:ℂ)) s = s * (mellin (R f A) (-s) + A/(s-1)) := by
  rw [LSeries_eq_mul_integral _ zero_le_one hs hsum (S_bigO h hK hθ')]
  simp_rw [← Complex.ofReal_sum]
  change s * (∫ t in Ioi (1:ℝ), (S f t:ℂ) * (t:ℂ)^(-(s+1))) = _
  rw [neg_add',mellin_eq_tail]
  congr 1
  have hz : (-s).re < -1 := by simpa using hs
  have hint := (integrableOn_Ioi_cpow_of_lt hz zero_lt_one).const_mul (A:ℂ)
  have he : (∫ t in Ioi (1:ℝ), (A:ℂ) * (t:ℂ)^(-s)) = A/(s-1) := by
    rw [integral_const_mul,integral_Ioi_cpow_of_lt hz zero_lt_one,Complex.ofReal_one,Complex.one_cpow]
    rw [show -s+1 = -(s-1) by ring, div_neg, neg_div, neg_neg, mul_one_div]
  rw [← he, ← integral_add (tail_integrable h hK hθ (hθ'.trans_lt hs)) hint]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [Complex.ofReal_sub, Complex.ofReal_mul, ← cpow_id (zero_lt_one.trans ht)]
  ring

/-- Analytic continuation of `ζ·g` computed from any representation by an
arithmetic sequence with one summatory main term. -/
theorem regularize {f : ℕ → ℝ} {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (f n:ℂ)) s)
    (hc : ∀ s : ℂ, 1 < s.re → riemannZeta s * g s = LSeries (fun n ↦ (f n:ℂ)) s)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * g s = s * (mellin (R f A) (-s) + A/(s-1)) := by
  let U : Set ℂ := {z | θ < z.re}
  have hop : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ (fun z ↦ Z z * g z) U :=
    ((Z_differentiable.mul hg).differentiableOn.analyticOnNhd hop)
  have hD : AnalyticOnNhd ℂ (fun z ↦ z * ((z-1) * mellin (R f A) (-z) + A)) U := by
    apply DifferentiableOn.analyticOnNhd _ hop
    intro z hz
    exact (differentiableAt_id.mul (((differentiableAt_id.sub_const 1).mul (mellin_regular h hK hθ hz)).add_const _)).differentiableWithinAt
  have h2 : (2:ℂ) ∈ U := by change θ < (2:ℂ).re; norm_num; linarith
  have he := hL.eqOn_of_preconnected_of_eventuallyEq hD (convex_halfSpace_re_gt θ).isPreconnected h2 ?_ hs
  · change Z s * g s = _ at he
    rw [Z,Function.update_of_ne hs1] at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
    calc
      _ = s * ((s-1)*mellin (R f A) (-s)+A) := by linear_combination he
      _ = _ := by field_simp [sub_ne_zero.mpr hs1]
  · have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    change 1 < z.re at hz
    have hnz : z ≠ 1 := by intro hf; simp [hf] at hz
    change Z z * g z = _
    rw [Z,Function.update_of_ne hnz,mul_assoc,hc z hz,at_right h hK hθ hθ' hz (hsum z hz)]
    field_simp [sub_ne_zero.mpr hnz]

/-- The real Mellin representation, without any need to reason about the
imaginary part of the unknown `g` on the critical segment. -/
def W (f : ℕ → ℝ) (A s t : ℝ) := (S f t-A*t)*t^(-s-1)

private lemma cast_W (f : ℕ → ℝ) (A s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (W f A s t:ℂ) = ((S f t-A*t:ℝ):ℂ)*(t:ℂ)^(-(s:ℂ)-1) := by
  rw [W,Complex.ofReal_mul, Complex.ofReal_cpow ht]
  push_cast
  rfl

lemma mellin_real (f : ℕ → ℝ) (A s : ℝ) :
    mellin (R f A) (-(s:ℂ)) = ((∫ t in Ioi 1, W f A s t : ℝ) : ℂ) := by
  rw [mellin_eq_tail, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    (cast_W f A s (by linarith [show 1<t from ht])).symm

private lemma weighted_int {f : ℕ → ℝ} {A K θ s : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hs : θ < s) : IntegrableOn (W f A s) (Ioi 1) := by
  have hc := (tail_integrable h hK hθ (by simpa using hs : θ<(s:ℂ).re)).re
  apply IntegrableOn.congr_fun hc _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [← cast_W f A s (t:=t) (by linarith [show 1<t from ht])]
  rfl

lemma tail_bound {f : ℕ → ℝ} {A K θ s T : ℝ} (h : ErrorBound f A K θ)
    (hs : θ < s) (hT : 1 ≤ T) :
    |∫ t in Ioi T, W f A s t| ≤ K*T^(θ-s)/(s-θ) := by
  have ht0 : 0 < T := by linarith
  have hj : θ-s-1 < -1 := by linarith
  have hh := norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hj ht0).const_mul K) (f:=W f A s) ?_
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt hj ht0,sub_add_cancel] at hh
    rw [Real.norm_eq_abs] at hh
    have hi : -(θ-s) = s-θ := by ring
    calc
      _ ≤ _ := hh
      _ = _ := by rw [← hi, div_neg, ← neg_div]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht0.trans ht
    rw [W,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht'.le _),
      show θ-s-1 = θ+(-s-1) by ring,Real.rpow_add ht',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t (hT.trans ht.le)) (Real.rpow_nonneg ht'.le _)

private lemma pow_int {a b p : ℝ} (ha : 0 < a) (_hab : a ≤ b) : IntegrableOn (fun t : ℝ ↦ t^p) (Ioc a b) := by
  apply (ContinuousOn.integrableOn_Icc (μ:=volume) ?_).mono_set Ioc_subset_Icc_self
  exact continuousOn_of_forall_continuousAt fun _ ht ↦ Real.continuousAt_rpow_const _ _ (.inl (ha.trans_le ht.1).ne')

lemma prefix_identity (f : ℕ → ℝ) (h0 : f 0 = 0) {s : ℝ} (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (k:ℝ)^(-s)*f k) =
      (N:ℝ)^(-s)*S f N + s*(∫ t in Ioc 1 (N:ℝ), t^(-s-1)*S f t) := by
  have hNe : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hS {g : ℕ → ℝ} (hg : g 0 = 0) (n : ℕ) :
      ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,Finset.sum_insert (by simp),hg,zero_add,zero_add]
  have hd : ∀ t ∈ Icc 1 (N:ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ t^(-s)) t :=
    fun t ht ↦ (Real.hasDerivAt_rpow_const (x:=t) (p := -s) (.inl (zero_lt_one.trans_le ht.1).ne')).differentiableAt
  have hi : IntegrableOn (deriv (fun t : ℝ ↦ t^(-s))) (Icc 1 (N:ℝ)) := by
    rw [show deriv (fun t : ℝ ↦ t^(-s)) = (fun t : ℝ ↦ -s*t^(-s-1)) by funext t; exact Real.deriv_rpow_const ..]
    exact Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc ((pow_int zero_lt_one hNe).const_mul _)
  have he := sum_mul_eq_sub_integral_mul₀' f h0 N hd hi
  rw [hS (g:=fun k ↦ (k:ℝ)^(-s)*f k) (by simp [h0])] at he
  simp only [Real.deriv_rpow_const,hS h0] at he
  have hi' : (fun t : ℝ ↦ -s*t^(-s-1)*(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k)) =
      fun t : ℝ ↦ -s*(t^(-s-1)*S f t) := funext fun _ ↦ mul_assoc ..
  rw [hi',integral_const_mul] at he
  simpa [S,Nat.floor_natCast] using he

private lemma W_split (f : ℕ → ℝ) (A : ℝ) {s T : ℝ} (hT : 1 ≤ T) (hs : s < 1) :
    (∫ t in Ioc 1 T, W f A s t) = (∫ t in Ioc 1 T, t^(-s-1)*S f t) - A*(T^(1-s)-1)/(1-s) := by
  have hij : IntegrableOn (fun t : ℝ ↦ t^(-s-1)*S f t) (Ioc 1 T) := by
    exact (integrableOn_mul_sum_Icc (m:=1) f zero_le_one <|
      Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc (pow_int zero_lt_one hT)).mono_set Ioc_subset_Icc_self
  have hj := (pow_int (p := -s) zero_lt_one hT).const_mul A
  have hp : (∫ t in Ioc 1 T, t^(-s)) = (T^(1-s)-1)/(1-s) := by
    rw [← intervalIntegral.integral_of_le hT,integral_rpow (.inl (by linarith)),Real.one_rpow,
      show -s+1=1-s by ring]
  rw [← mul_div_assoc', ← hp, ← integral_const_mul, ← integral_sub hij hj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change (S f t-A*t)*t^(-s-1) = t^(-s-1)*S f t-A*t^(-s)
  have h1 : t^(-s) = t*t^(-s-1) := by
    have := Real.rpow_add (zero_lt_one.trans ht.1) 1 (-s-1)
    simpa only [Real.rpow_one,show 1+(-s-1)=-s by ring] using this
  rw [h1]; ring

/-- Effective finite truncation beyond absolute convergence. The analytic
continuation is computed by Mellin transform; nothing here assumes convergence
of a subtracted Dirichlet series as a `tsum` below 1. -/
lemma truncation {f : ℕ → ℝ} (hf0 : f 0 = 0) {A K θ : ℝ} (h : ErrorBound f A K θ)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (f n:ℂ)) s)
    (hc : ∀ s : ℂ, 1 < s.re → riemannZeta s * g s = LSeries (fun n ↦ (f n:ℂ)) s)
    {s : ℝ} (hs : θ < s) (hs' : s < 1) (N : ℕ) (hN : 1 ≤ N) :
    |(riemannZeta s*g s).re - (∑ k ∈ Finset.Icc 1 N, (k:ℝ)^(-s)*f k)
      + A*(N:ℝ)^(1-s)/(1-s)| ≤ K*(N:ℝ)^(θ-s)*(1+s/(s-θ)) := by
  have hs0 := hθ.trans_lt hs
  have hNe : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hNe
  have hs1 : (s:ℂ) ≠ 1 := by exact_mod_cast hs'.ne
  have hr := regularize h hK hθ (hs.le.trans hs'.le) g hg hsum hc (s:=(s:ℂ)) (by simpa using hs) hs1
  rw [mellin_real] at hr
  have hr' : (riemannZeta s*g s).re = s * ((∫ t in Ioi 1, W f A s t) + A/(s-1)) := by
    apply congrArg Complex.re at hr
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub,← Complex.ofReal_div,
      ← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_re] using hr
  have hi := weighted_int h hK hθ hs
  have hset : Ioc (1:ℝ) N ∪ Ioi (N:ℝ) = Ioi 1 := by
    simpa [min_eq_left hNe] using (Ioc_union_Ioi (a:=1) (b:=(N:ℝ)) (c:=(N:ℝ)) (le_max_right ..))
  have hsplit := setIntegral_union (s:=Ioc (1:ℝ) N) (t:=Ioi (N:ℝ)) (f:=W f A s)
    (Set.disjoint_left.mpr fun _ ht ht' ↦ ht'.not_ge ht.2) measurableSet_Ioi
    (hi.mono_set fun _ ht ↦ ht.1) (hi.mono_set <| Ioi_subset_Ioi hNe)
  rw [hset,W_split f A hNe hs'] at hsplit
  have hNs : (N:ℝ)^(1-s) = N*(N:ℝ)^(-s) := by
    rw [sub_eq_add_neg,Real.rpow_add hNp, Real.rpow_one]
  have hx : (riemannZeta s*g s).re - (∑ k ∈ Finset.Icc 1 N, (k:ℝ)^(-s)*f k)
      + A*(N:ℝ)^(1-s)/(1-s) = -(N:ℝ)^(-s)*(S f N-A*N)+s*(∫ t in Ioi (N:ℝ), W f A s t) := by
    rw [hr',hsplit,prefix_identity f hf0 N hN, hNs]
    field_simp [sub_ne_zero.mpr hs'.ne, sub_ne_zero.mpr hs'.ne']; ring
  rw [hx]
  have ht := tail_bound h hs hNe
  have hpow : (N:ℝ)^θ*(N:ℝ)^(-s) = (N:ℝ)^(θ-s) := by rw [← Real.rpow_add hNp,sub_eq_add_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg hNp.le _),abs_mul, abs_of_nonneg hs0.le]
  calc
    _ ≤ (N:ℝ)^(-s)*(K*(N:ℝ)^θ) + s*(K*(N:ℝ)^(θ-s)/(s-θ)) := by
      gcongr
      exact h N hNe
    _ = _ := by rw [← hpow]; ring

/-- At a real zero of `g`, the pole and the truncation tail must pay for
the unit coefficient of a nonnegative Dirichlet convolution. -/
theorem positivity_at_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (f n:ℂ)) s)
    (hc : ∀ s : ℂ, 1 < s.re → riemannZeta s * g s = LSeries (fun n ↦ (f n:ℂ)) s)
    {s : ℝ} (hs : θ < s) (hs' : s < 1) (hz : g s = 0) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ A*(N:ℝ)^(1-s)/(1-s) + K*(N:ℝ)^(θ-s)*(1+s/(s-θ)) := by
  have ht := (abs_le.mp (truncation hf0 h hK hθ g hg hsum hc hs hs' N hN)).1
  rw [hz,mul_zero,Complex.zero_re] at ht
  have h1 := Finset.single_le_sum (s:=Finset.Icc 1 N) (f:=fun k : ℕ ↦ (k:ℝ)^(-s)*f k)
    (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hf _)) (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩)
  rw [Nat.cast_one, Real.one_rpow,hf1,one_mul] at h1
  linarith

private lemma S_one (x : ℝ) : S (fun _ ↦ 1) x = ⌊x⌋₊ := by simp [S,Nat.card_Icc]

/-- On the real segment `(0,1)` the zeta function is negative. This follows
here solely from `floor x ≤ x` in its real summatory representation. -/
lemma zeta_neg {s : ℝ} (hs : 0 < s) (hs' : s < 1) : (riemannZeta s).re < 0 := by
  have h : ErrorBound (fun _ ↦ 1) 1 1 0 := by
    intro x hx
    rw [S_one,one_mul,Real.rpow_zero,one_mul, abs_of_nonpos (sub_nonpos.mpr <| Nat.floor_le (by linarith))]
    linarith [Nat.lt_floor_add_one x]
  have hi : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun _ : ℕ ↦ ((1:ℝ):ℂ)) z :=
    fun _ hz ↦ LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (by simp) hz
  have hc : ∀ z : ℂ, 1 < z.re → riemannZeta z * 1 = LSeries (fun _ : ℕ ↦ ((1:ℝ):ℂ)) z := by
    intro z hz
    rw [mul_one,zeta_eq_tsum_one_div_nat_cpow hz,LSeries]
    congr 1 with n
    rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hz),Complex.ofReal_one]
  have hr := regularize h zero_le_one le_rfl zero_le_one (fun _ ↦ 1) (differentiable_const _) hi hc
    (s:=(s:ℂ)) (by simpa using hs) (by exact_mod_cast hs'.ne)
  rw [mul_one, mellin_real] at hr
  have hi' : ∫ t in Ioi 1, W (fun _ ↦ 1) 1 s t ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.rpow_nonneg (by linarith [show 1<t from ht]) _)
    rw [S_one,one_mul]
    exact sub_nonpos.mpr (Nat.floor_le (by linarith [show 1<t from ht]))
  rw [hr,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_add,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg hs (add_neg_of_nonpos_of_neg hi' <| div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hs'))

/-- If the residue and truncation error cannot pay for the unit coefficient,
a real zero is forced. This is the other half of the elementary Siegel
positivity argument, prior to choosing a fixed exceptional character. -/
lemma zero_if_small {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    {A K θ : ℝ} (h : ErrorBound f A K θ) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (f n:ℂ)) s)
    (hc : ∀ s : ℂ, 1 < s.re → riemannZeta s * g s = LSeries (fun n ↦ (f n:ℂ)) s)
    {s : ℝ} (hs : θ < s) (hs' : s < 1) (hreal : ∀ t ∈ Icc s 1, (g (t:ℂ)).im = 0)
    (hpos : 0 < (g 1).re) (N : ℕ) (hN : 1 ≤ N)
    (hsmall : A*(N:ℝ)^(1-s)/(1-s) + K*(N:ℝ)^(θ-s)*(1+s/(s-θ)) < 1) :
    ∃ β ∈ Ioo s 1, g (β:ℂ) = 0 := by
  have ht := (abs_le.mp (truncation hf0 h hK hθ g hg hsum hc hs hs' N hN)).1
  have h1 := Finset.single_le_sum (s:=Finset.Icc 1 N) (f:=fun k : ℕ ↦ (k:ℝ)^(-s)*f k)
    (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hf _)) (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩)
  rw [Nat.cast_one, Real.one_rpow,hf1,one_mul] at h1
  rw [Complex.mul_re,hreal _ (left_mem_Icc.mpr hs'.le),mul_zero,sub_zero] at ht
  have hgneg : (g (s:ℂ)).re < 0 := by
    apply neg_of_mul_pos_right (by linarith : 0 < (riemannZeta s).re * (g (s:ℂ)).re)
    exact (zeta_neg (hθ.trans_lt hs) hs').le
  have hcont : Continuous (fun t : ℝ ↦ (g (t:ℂ)).re) := continuous_re.comp (hg.continuous.comp continuous_ofReal)
  obtain ⟨t, hst, ht1⟩ := intermediate_value_Ioo hs'.le hcont.continuousOn
    (show (0:ℝ) ∈ Ioo (g (s:ℂ)).re (g ((1:ℝ):ℂ)).re from ⟨hgneg, by simpa using hpos⟩)
  exact ⟨t,hst,Complex.ext (by simpa using ht1) (by simpa using hreal t (mem_Icc_of_Ioo hst))⟩

end
end Erdos970.AbelResidue19
