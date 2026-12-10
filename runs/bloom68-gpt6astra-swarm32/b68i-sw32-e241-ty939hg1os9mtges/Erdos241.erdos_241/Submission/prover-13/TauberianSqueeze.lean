import Submission.TauberianDefs

open Filter Topology MeasureTheory

namespace PrimeProximity

lemma integrable_movingAverage {u k : ℝ → ℝ} {C : ℝ}
    (hu : Measurable u) (hub : ∀ t, 0 ≤ u t ∧ u t ≤ C)
    (hk : Integrable k) (T : ℝ) :
    Integrable (fun v : ℝ ↦ u (T + v) * k v) := by
  apply hk.bdd_mul (c := C)
    ((hu.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun v ↦ by
    simpa only [Function.comp_apply, Pi.add_apply, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (hub (T + v)).1] using (hub (T + v)).2

lemma weighted_mono_le {u : ℝ → ℝ}
    (hu : Monotone (fun t : ℝ ↦ Real.exp t * u t)) {x y : ℝ} (hxy : x ≤ y) :
    u x ≤ Real.exp (y - x) * u y := by
  calc
    u x = Real.exp (-x) * (Real.exp x * u x) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-x) * (Real.exp y * u y) :=
      mul_le_mul_of_nonneg_left (hu hxy) (Real.exp_pos _).le
    _ = Real.exp (y - x) * u y := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

lemma future_window_bound {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hm : Monotone (fun t : ℝ ↦ Real.exp t * u t))
    {δ T v : ℝ} (hv : v ∈ Set.Icc (-δ) δ) :
    Real.exp (-(2 * δ)) * u T ≤ u (T + δ + v) := by
  have h : u T ≤ Real.exp (2 * δ) * u (T + δ + v) := by
    calc
      u T ≤ Real.exp (T + δ + v - T) * u (T + δ + v) :=
        weighted_mono_le hm (by linarith [hv.1])
      _ ≤ Real.exp (2 * δ) * u (T + δ + v) := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv.2]))
          (hu _)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(2 * δ))).le
  simpa [← mul_assoc, ← Real.exp_add] using h'

lemma past_window_bound {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hm : Monotone (fun t : ℝ ↦ Real.exp t * u t))
    {δ T v : ℝ} (hv : v ∈ Set.Icc (-δ) δ) :
    u (T - δ + v) ≤ Real.exp (2 * δ) * u T := by
  calc
    u (T - δ + v) ≤ Real.exp (T - (T - δ + v)) * u T :=
      weighted_mono_le hm (by linarith [hv.2])
    _ ≤ Real.exp (2 * δ) * u T := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv.1]))
        (hu _)

lemma future_average_bound {u k : ℝ → ℝ} {C δ τ : ℝ}
    (hu : Measurable u) (hub : ∀ t, 0 ≤ u t ∧ u t ≤ C)
    (hm : Monotone (fun t : ℝ ↦ Real.exp t * u t))
    (hki : Integrable k) (hk0 : ∀ v, 0 ≤ k v) (hk1 : (∫ v : ℝ, k v) = 1)
    (hkt : (∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, k v) < τ) (T : ℝ) :
    Real.exp (-(2 * δ)) * (1 - τ) * u T ≤ movingAverage u k (T + δ) := by
  have hmass : 1 - τ ≤ ∫ v : ℝ in Set.Icc (-δ) δ, k v := by
    have h := integral_add_compl (s := Set.Icc (-δ) δ) measurableSet_Icc hki
    rw [hk1] at h
    linarith
  have hnonneg : 0 ≤ Real.exp (-(2 * δ)) * u T :=
    mul_nonneg (Real.exp_pos _).le (hub T).1
  have hi := integrable_movingAverage hu hub hki (T + δ)
  calc
    Real.exp (-(2 * δ)) * (1 - τ) * u T =
        (Real.exp (-(2 * δ)) * u T) * (1 - τ) := by ring
    _ ≤ (Real.exp (-(2 * δ)) * u T) * (∫ v : ℝ in Set.Icc (-δ) δ, k v) :=
      mul_le_mul_of_nonneg_left hmass hnonneg
    _ = ∫ v : ℝ in Set.Icc (-δ) δ,
        (Real.exp (-(2 * δ)) * u T) * k v := (integral_const_mul _ _).symm
    _ ≤ ∫ v : ℝ in Set.Icc (-δ) δ, u (T + δ + v) * k v := by
      apply setIntegral_mono_on (hki.const_mul _).integrableOn hi.integrableOn measurableSet_Icc
      intro v hv
      exact mul_le_mul_of_nonneg_right (future_window_bound (fun t ↦ (hub t).1) hm hv) (hk0 v)
    _ ≤ movingAverage u k (T + δ) := by
      apply setIntegral_le_integral hi
      exact Filter.Eventually.of_forall fun v ↦ mul_nonneg (hub _).1 (hk0 v)

lemma past_average_bound {u k : ℝ → ℝ} {C δ τ : ℝ}
    (hu : Measurable u) (hub : ∀ t, 0 ≤ u t ∧ u t ≤ C)
    (hm : Monotone (fun t : ℝ ↦ Real.exp t * u t))
    (hki : Integrable k) (hk0 : ∀ v, 0 ≤ k v) (hk1 : (∫ v : ℝ, k v) = 1)
    (hkt : (∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, k v) < τ) (T : ℝ) :
    movingAverage u k (T - δ) ≤ Real.exp (2 * δ) * u T + C * τ := by
  have hC : 0 ≤ C := (hub 0).1.trans (hub 0).2
  have hmass : (∫ v : ℝ in Set.Icc (-δ) δ, k v) ≤ 1 := by
    rw [← hk1]
    exact setIntegral_le_integral hki (Filter.Eventually.of_forall hk0)
  have hi := integrable_movingAverage hu hub hki (T - δ)
  have hmain : (∫ v : ℝ in Set.Icc (-δ) δ, u (T - δ + v) * k v) ≤
      Real.exp (2 * δ) * u T := by
    calc
      _ ≤ ∫ v : ℝ in Set.Icc (-δ) δ, (Real.exp (2 * δ) * u T) * k v := by
        apply setIntegral_mono_on hi.integrableOn (hki.const_mul _).integrableOn measurableSet_Icc
        intro v hv
        exact mul_le_mul_of_nonneg_right (past_window_bound (fun t ↦ (hub t).1) hm hv) (hk0 v)
      _ = (Real.exp (2 * δ) * u T) * (∫ v : ℝ in Set.Icc (-δ) δ, k v) :=
        integral_const_mul _ _
      _ ≤ Real.exp (2 * δ) * u T := by
        simpa using mul_le_mul_of_nonneg_left hmass (mul_nonneg (Real.exp_pos _).le (hub T).1)
  have htail : (∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, u (T - δ + v) * k v) ≤ C * τ := by
    calc
      _ ≤ ∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, C * k v := by
        apply integral_mono hi.integrableOn (hki.const_mul C).integrableOn
        intro v
        exact mul_le_mul_of_nonneg_right (hub _).2 (hk0 v)
      _ = C * ∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, k v := integral_const_mul _ _
      _ ≤ C * τ := mul_le_mul_of_nonneg_left hkt.le hC
  have hsum := integral_add_compl (s := Set.Icc (-δ) δ) measurableSet_Icc hi
  dsimp [movingAverage]
  linarith

lemma exists_small_positive {P : ℝ → Prop}
    (hP : ∀ᶠ δ : ℝ in 𝓝 0, P δ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ P δ := by
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  exact (hpos.and (hsmall.and (hP.filter_mono nhdsWithin_le_nhds))).exists

/-- The elementary squeeze completing the bounded Laplace Tauberian argument once
localized positive moving averages have been shown to converge. -/
theorem tendsto_of_concentratedMovingAverages {u : ℝ → ℝ} {C : ℝ}
    (hu : Measurable u) (hub : ∀ t, 0 ≤ u t ∧ u t ≤ C)
    (hm : Monotone (fun t : ℝ ↦ Real.exp t * u t))
    (hA : ConcentratedMovingAverages u) : Tendsto u atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : ContinuousAt (fun δ : ℝ ↦ Real.exp (2 * δ) * a + C * δ) 0 := by fun_prop
    have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, Real.exp (2 * δ) * a + C * δ < 1 :=
      hc.tendsto.eventually (eventually_lt_nhds (by simpa using ha))
    obtain ⟨δ, hδ, _, hparam⟩ := exists_small_positive hsmall
    obtain ⟨k, hki, hk0, hk1, hkt, hlim⟩ := hA δ δ hδ hδ
    have hshift : Tendsto (fun T : ℝ ↦ movingAverage u k (T - δ)) atTop (𝓝 1) := by
      apply hlim.comp
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-δ)
        (show Tendsto (fun T : ℝ ↦ T) atTop atTop from tendsto_id)
    filter_upwards [hshift.eventually (eventually_gt_nhds hparam)] with T hT
    have hb := past_average_bound hu hub hm hki hk0 hk1 hkt T
    apply (mul_lt_mul_iff_right₀ (Real.exp_pos (2 * δ))).mp
    linarith
  · intro b hb
    have hc : ContinuousAt
        (fun δ : ℝ ↦ Real.exp (-(2 * δ)) * (1 - δ) * b) 0 := by fun_prop
    have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, 1 < Real.exp (-(2 * δ)) * (1 - δ) * b :=
      hc.tendsto.eventually (eventually_gt_nhds (by simpa using hb))
    obtain ⟨δ, hδ, hδ1, hparam⟩ := exists_small_positive hsmall
    obtain ⟨k, hki, hk0, hk1, hkt, hlim⟩ := hA δ δ hδ hδ
    have hshift : Tendsto (fun T : ℝ ↦ movingAverage u k (T + δ)) atTop (𝓝 1) :=
      hlim.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)
    filter_upwards [hshift.eventually (eventually_lt_nhds hparam)] with T hT
    have hb := future_average_bound hu hub hm hki hk0 hk1 hkt T
    have hp : 0 < Real.exp (-(2 * δ)) * (1 - δ) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr hδ1)
    exact (mul_lt_mul_iff_right₀ hp).mp (hb.trans_lt hT)

end PrimeProximity
