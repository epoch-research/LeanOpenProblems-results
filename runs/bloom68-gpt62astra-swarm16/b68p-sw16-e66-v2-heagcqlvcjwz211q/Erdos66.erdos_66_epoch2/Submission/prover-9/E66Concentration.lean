import FormalConjecturesUtil

/-! # Exponential bounds for sums of nonnegative independent variables

The maximum individual mass may be much greater than one, but if the mean of the
sum is very small the upper tail exponent gains a logarithmic factor.  The estimates
below are one-sided forms of the exponential-moment bound, stated for arbitrary
finite sets of indices.
-/

namespace Erdos66.Concentration

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Convexity of the scalar exponential between the endpoints of `[0,b]`. -/
lemma exp_mul_le_chord {b x : ℝ} (hb : 0 < b) (hx₀ : 0 ≤ x) (hxb : x ≤ b) (t : ℝ) :
    exp (t*x) ≤ 1 + ((exp (t*b)-1)/b)*x := by
  have h := @convexOn_exp.2 0 (Set.mem_univ (0 : ℝ)) (t*b) (Set.mem_univ (t*b))
    (1 - x/b) (x/b) (sub_nonneg.mpr ((div_le_one hb).2 hxb))
    (div_nonneg hx₀ hb.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [show x/b * (t*b) = t*x by field_simp] at h
  exact h.trans_eq (by ring)

/-- The exponential-moment bound for one variable, with mean sensitivity (unlike
Hoeffding's bound). -/
lemma mgf_le_poisson {X : Ω → ℝ} (hm : Measurable X) {b : ℝ} (hb : 0 < b)
    (hx : ∀ ω, X ω ∈ Set.Icc 0 b) (t : ℝ) :
    mgf X μ t ≤ exp (((exp (t*b)-1)/b) * (∫ ω, X ω ∂μ)) := by
  let c := (exp (t*b)-1)/b
  have hX : Integrable X μ := Integrable.of_bound hm.aestronglyMeasurable b
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_of_nonneg (hx ω).1] using (hx ω).2)
  have hE := integrable_exp_mul_of_mem_Icc (t := t) (μ := μ) hm.aemeasurable (ae_of_all _ hx)
  calc
    mgf X μ t = ∫ ω, exp (t*X ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + c*X ω) ∂μ := integral_mono_ae hE ((integrable_const 1).add (hX.const_mul c))
      (ae_of_all _ fun ω ↦ exp_mul_le_chord hb (hx ω).1 (hx ω).2 t)
    _ = 1 + c * (∫ ω, X ω ∂μ) := by rw [integral_add (integrable_const 1) (hX.const_mul c), integral_const_mul]; simp
    _ ≤ exp (c * (∫ ω, X ω ∂μ)) := by rw [add_comm 1]; exact add_one_le_exp (c * (∫ ω, X ω ∂μ))

variable {X : ι → Ω → ℝ}

/-- A finite-sum mgf bound valid on *both* sides of 0. -/
lemma mgf_sum_le (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b) (t : ℝ) :
    mgf (∑ i ∈ s, X i) μ t ≤ exp (((exp (t*b)-1)/b) * ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by
  rw [hind.mgf_sum hm, Finset.mul_sum, exp_sum]
  exact prod_le_prod (fun _ _ ↦ mgf_nonneg) fun i hi ↦ mgf_le_poisson (hm i) hb (hx i hi) t

/-- Parameterized right-tail bound. -/
lemma rightTail (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b) (w : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | w ≤ ∑ i ∈ s, X i ω} ≤
    exp (-t*w + ((exp (t*b)-1)/b)*(∑ i ∈ s, ∫ ω, X i ω ∂μ)) := by
  have H := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, X i) w ht
    (hind.integrable_exp_mul_sum hm fun i hi ↦
      integrable_exp_mul_of_mem_Icc (hm i).aemeasurable (ae_of_all _ (hx i hi)))
  simp only [Finset.sum_apply] at H
  rw [exp_add]
  exact H.trans (mul_le_mul_of_nonneg_left (mgf_sum_le hind hm s hb hx t) (exp_pos _).le)

/-- Parameterized left-tail bound. -/
lemma leftTail (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b) (w : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    μ.real {ω | (∑ i ∈ s, X i ω) ≤ w} ≤
    exp (-t*w + ((exp (t*b)-1)/b)*(∑ i ∈ s, ∫ ω, X i ω ∂μ)) := by
  have H := measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, X i) w ht
    (hind.integrable_exp_mul_sum hm fun i hi ↦
      integrable_exp_mul_of_mem_Icc (hm i).aemeasurable (ae_of_all _ (hx i hi)))
  simp only [Finset.sum_apply] at H
  rw [exp_add]
  exact H.trans (mul_le_mul_of_nonneg_left (mgf_sum_le hind hm s hb hx t) (exp_pos _).le)

/-- Tail estimate when `w` is substantially larger than the upper bound `m` on
the total expected mass. -/
lemma rareUpper (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b)
    {w m : ℝ} (hm₀ : 0 < m) (hmw : m ≤ w) (hmean : (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ m) :
    μ.real {ω | w ≤ ∑ i ∈ s, X i ω} ≤ exp (-(w/b) * (log (w/m)-1)) := by
  have hw : 0 < w := hm₀.trans_le hmw
  have hrl : 0 ≤ log (w/m) := log_nonneg ((one_le_div hm₀).2 hmw)
  have H := rightTail hind hm s hb hx w (div_nonneg hrl hb.le)
  apply H.trans (exp_le_exp.mpr ?_)
  rw [div_mul_cancel₀ _ hb.ne', exp_log (div_pos hw hm₀)]
  have hr₁ : 0 ≤ w/m-1 := sub_nonneg.mpr ((one_le_div hm₀).2 hmw)
  calc
    _ ≤ -(log (w/m)/b)*w + ((w/m-1)/b)*m := by gcongr
    _ ≤ _ := by field_simp; nlinarith [mul_pos hm₀ hm₀]

private lemma exp_sub_one_le_linear_sq (x : ℝ) (hx : |x| ≤ 1) :
    exp x - 1 ≤ x + x^2 := by
  have h : |exp x-1-x| ≤ x^2 := by simpa only [Real.norm_eq_abs, sq_abs] using
    Real.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by simpa using hx)
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

/-- Upper-tail estimate with an absolute error scale. Useful when the mean may
be smaller than the scale against which the deviation is measured. -/
lemma upper (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b)
    {D η m : ℝ} (_hD : 0 ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1) (hmD : m ≤ D)
    (hmean : (∑ i ∈ s, ∫ ω, X i ω ∂μ) = m) :
    μ.real {ω | m+η*D ≤ ∑ i ∈ s, X i ω} ≤ exp (-(η^2*D)/(4*b)) := by
  have hm₀ : 0 ≤ m := hmean ▸ sum_nonneg fun i hi ↦ integral_nonneg fun ω ↦ (hx i hi ω).1
  have H := rightTail hind hm s hb hx (m+η*D) (div_nonneg (show 0 ≤ η/2 by positivity) hb.le)
  apply H.trans (exp_le_exp.mpr ?_)
  rw [div_mul_cancel₀ _ hb.ne', hmean]
  have E := exp_sub_one_le_linear_sq (η/2) (by rw [abs_le]; constructor <;> linarith)
  calc
    _ ≤ -(η/2/b)*(m+η*D) + ((η/2 + (η/2)^2)/b)*m := by gcongr
    _ ≤ _ := by field_simp; nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hmD)]

/-- Matching lower-tail estimate. -/
lemma lower (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) (s : Finset ι)
    {b : ℝ} (hb : 0 < b) (hx : ∀ i ∈ s, ∀ ω, X i ω ∈ Set.Icc 0 b)
    {D η m : ℝ} (_hD : 0 ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1) (hmD : m ≤ D)
    (hmean : (∑ i ∈ s, ∫ ω, X i ω ∂μ) = m) :
    μ.real {ω | (∑ i ∈ s, X i ω) ≤ m-η*D} ≤ exp (-(η^2*D)/(4*b)) := by
  have hm₀ : 0 ≤ m := hmean ▸ sum_nonneg fun i hi ↦ integral_nonneg fun ω ↦ (hx i hi ω).1
  have H := leftTail hind hm s hb hx (m-η*D) (div_nonpos_of_nonpos_of_nonneg (show -(η/2) ≤ 0 by linarith) hb.le)
  apply H.trans (exp_le_exp.mpr ?_)
  rw [div_mul_cancel₀ _ hb.ne', hmean]
  have E := exp_sub_one_le_linear_sq (-(η/2)) (by rw [abs_le]; constructor <;> linarith)
  calc
    _ ≤ -(-(η/2)/b)*(m-η*D) + ((-(η/2) + (-(η/2))^2)/b)*m := by gcongr
    _ ≤ _ := by field_simp; nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hmD)]

/-- A finite list of target profiles at each scale may be handled simultaneously by
summing probabilities just over the different profiles, rather than over all targets. -/
lemma ae_eventually_avoid_profiles {κ : ℕ → Type*} (prof : (j : ℕ) → Finset (κ j))
    (bad : (j : ℕ) → κ j → Set Ω) (p : ℕ → ℝ)
    (hprob : ∀ᶠ j in atTop, ∀ k ∈ prof j, μ.real (bad j k) ≤ p j)
    (hs : Summable fun j ↦ (prof j).card * p j) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ k ∈ prof j, ω ∉ bad j k := by
  let E j := ⋃ k ∈ prof j, bad j k
  have hS : Summable fun j ↦ μ.real (E j) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [hprob] with j hj
    have H := (measureReal_biUnion_finset_le (μ := μ) (prof j) (bad j)).trans
      (Finset.sum_le_sum hj)
    simpa only [E, Finset.sum_const, nsmul_eq_mul, Real.norm_of_nonneg measureReal_nonneg] using H
  have hS' : (∑' j, μ (E j)) < ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hS.tsum_ofReal_lt_top
  filter_upwards [ae_eventually_notMem (s := E) hS'.ne] with ω hω
  filter_upwards [hω] with j hj
  simpa only [E, Set.mem_iUnion, exists_prop, not_exists, not_and] using hj

/-- Functions of pairwise disjoint blocks of independent coordinates are independent.
The parametrization by an injective map from a sigma type allows varying block sizes. -/
lemma indep_blocks {J I : Type*} {κ : J → Type*} {Z : I → Type*}
    [∀ i, MeasurableSpace (Z i)] (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)]
    (ix : (j : J) → κ j → I) (hinj : Function.Injective fun q : Sigma κ ↦ ix q.1 q.2)
    (F : (j : J) → ((k : κ j) → Z (ix j k)) → ℝ) (hm : ∀ j, Measurable (F j)) :
    iIndepFun (fun j (ω : ∀ i, Z i) ↦ F j (fun k ↦ ω (ix j k))) (Measure.infinitePi P) := by
  have h : iIndepFun (fun j (ω : ∀ i, Z i) (k : κ j) ↦ ω (ix j k)) (Measure.infinitePi P) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    have hp := Measure.infinitePi_map_piCurry (fun j k ↦ P (ix j k))
    rw [← Measure.map_infinitePi_infinitePi_of_inj (P := P) hinj] at hp
    rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable (by fun_prop)] at hp
    apply hp.trans
    congr 1; funext j
    apply Eq.symm
    apply Measure.map_infinitePi_infinitePi_of_inj
    intro k l he
    exact (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨j,k⟩) (a₂ := ⟨j,l⟩) he)).2.eq
  exact h.comp F hm

end Erdos66.Concentration
