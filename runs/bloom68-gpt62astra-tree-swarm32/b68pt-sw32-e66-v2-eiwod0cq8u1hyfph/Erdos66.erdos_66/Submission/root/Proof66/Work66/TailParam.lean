import FormalConjecturesUtil

/-! # Eventually valid numerical choices for the sparse and midrange estimates -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.TailParam
open Filter Real Asymptotics
open scoped Topology

/-- Scalar eventual hypotheses of the chosen near-sparse estimate. -/
def Near (T K ε β c : ℝ) : Prop :=
  0 < β ∧ β ≤ ε^2 ∧ 4 ≤ log (1/β) ∧ ε*c ≤ β*(2*K) ∧
    80*K ≤ ε*log (ε/β^2) ∧ 1 ≤ T

/-- Produce the near-sparse cutoff `β = exp(-ℓ)` and early scale `c = exp(-ν)`.
This stronger form permits the target tolerance to change with the stage (e.g. proportional
to the reciprocal of the number of components). -/
theorem eventually_near_variable {T K ε ℓ ν : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hK : ∀ᶠ j in atTop, 1 ≤ K j) (he : ∀ᶠ j in atTop, 0 < ε j ∧ ε j ≤ 1)
    (hsmall : (fun j ↦ K j / ε j) =o[atTop] ℓ) (hν : ∀ᶠ j in atTop, ℓ j ≤ ν j) :
    ∀ᶠ j in atTop, Near (T j) (K j) (ε j) (exp (-ℓ j)) (exp (-ν j)) := by
  filter_upwards [hT.eventually_ge_atTop 1, hℓ.eventually_ge_atTop 4, hK, he, hν,
    hsmall.bound (show (0:ℝ) < 1/100 by norm_num)] with j hjT hjℓ hjK ⟨hε₀,hε₁⟩ hjν hb
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos (zero_lt_one.trans_le hjK) hε₀),
    abs_of_nonneg (show 0 ≤ ℓ j by linarith)] at hb
  have hεlog : -log (ε j) ≤ K j / ε j := calc
    -log (ε j) = log ((ε j)⁻¹) := (log_inv _).symm
    _ ≤ (ε j)⁻¹ := (log_le_sub_one_of_pos (inv_pos.mpr hε₀)).trans (by linarith)
    _ ≤ _ := by simpa only [one_div] using div_le_div_of_nonneg_right hjK hε₀.le
  have hlogb : log (ε j / exp (-ℓ j)^2) = log (ε j) + 2*ℓ j := by
    rw [log_div hε₀.ne' (pow_ne_zero _ (exp_pos _).ne'), log_pow, log_exp]
    norm_num
  have hB : exp (-(ℓ j)) ≤ ε j ^2 := by
    rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hε₀ 2), log_exp, log_pow]
    norm_num; linarith
  have hεmul : K j ≤ 1/100 * ℓ j * ε j := (div_le_iff₀ hε₀).mp hb
  refine ⟨exp_pos _, hB, ?_, ?_, ?_, hjT⟩
  · simpa only [one_div, log_inv, log_exp, neg_neg] using hjℓ
  · calc ε j * exp (-ν j) ≤ 1 * exp (-ℓ j) :=
           mul_le_mul hε₁ (exp_le_exp.mpr (neg_le_neg hjν)) (exp_pos _).le zero_le_one
         _ ≤ exp (-ℓ j) * (2*K j) := by nlinarith [mul_nonneg (exp_pos (-ℓ j)).le (by linarith : 0 ≤ 2 * K j - 1)]
  · rw [hlogb]
    have hlog : -(ℓ j) ≤ log (ε j) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog hε₀.le, mul_nonneg hε₀.le (show 0≤ℓ j by linarith)]

/-- Fixed-tolerance specialization in terms of `K = o(ℓ)`. -/
theorem eventually_near {T K ℓ ν : ℕ → ℝ} {ε : ℝ}
    (hT : Tendsto T atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hK : ∀ᶠ j in atTop, 1 ≤ K j) (hε : 0 < ε) (he : ε ≤ 1)
    (hsmall : K =o[atTop] ℓ) (hν : ∀ᶠ j in atTop, ℓ j ≤ ν j) :
    ∀ᶠ j in atTop, Near (T j) (K j) ε (exp (-ℓ j)) (exp (-ν j)) := by
  apply eventually_near_variable (ε := fun _ ↦ ε) hT hℓ hK
    (Eventually.of_forall (fun _ ↦ ⟨hε,he⟩)) _ hν
  simpa only [div_eq_mul_inv,mul_comm] using hsmall.const_mul_left ε⁻¹

/-- Scalar hypotheses for the intermediate range with threshold `z` and scale `c`. -/
def Mid (T K z c : ℝ) : Prop := 2 ≤ z ∧ 2*c < z ∧ 8*K*T ≤ z*(log (z/(2*c)) - 1)

/-- Obtain the intermediate-range logarithmic gain for a possibly changing target tolerance.
A lower bound on `T` compared with `ν` suffices; in particular no relative precision
on `T/ν` is needed. -/
theorem eventually_mid_variable {T K q ν ε : ℕ → ℝ}
    (hv : Tendsto ν atTop atTop) (hK : ∀ᶠ j in atTop, 1 ≤ K j) (hq : ∀ᶠ j in atTop, 1 ≤ q j)
    (he : ∀ᶠ j in atTop, 0 < ε j) (hsmall : (fun j ↦ K j * q j / ε j) =o[atTop] ν)
    (hνT : ∀ᶠ j in atTop, ν j ≤ T j) :
    ∀ᶠ j in atTop, Mid (T j) (K j) (ε j*T j/q j) (exp (-ν j)) := by
  filter_upwards [hv.eventually_ge_atTop 2, hK,hq,he,hνT,
    hsmall.bound (show (0:ℝ) < 1/32 by norm_num)] with j hjv hjK hjq hjε hjT hb
  have hk : 0 < K j := zero_lt_one.trans_le hjK
  have hq' : 0 < q j := zero_lt_one.trans_le hjq
  have hν : 0 < ν j := by linarith
  have hT : 0 < T j := hν.trans_le hjT
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos hk hq') hjε), abs_of_pos hν] at hb
  have hB := (div_le_iff₀ hjε).mp hb
  let z := ε j*T j/q j
  let c := exp (-ν j)
  have hcpos : 0<c := exp_pos _
  have hc : c < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)
  have hz : 2 ≤ z := (le_div_iff₀ hq').mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hjK hq'.le, mul_le_mul_of_nonneg_left hjT hjε.le])
  have hratio : 1/c ≤ z/(2*c) := by
    apply (div_le_div_iff₀ hcpos (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hz hcpos.le]
  have hL := Real.log_le_log (by positivity : 0<1/c) hratio
  rw [one_div, log_inv] at hL
  dsimp only [c] at hL
  rw [log_exp, neg_neg] at hL
  refine ⟨hz, by linarith, ?_⟩
  change 8*K j*T j ≤ z * (log (z/(2*c))-1)
  have hbase : 8*K j*T j ≤ z*(ν j/2) := by
    dsimp only [z]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hB hT.le, mul_pos (mul_pos hk hq') hT]
  apply hbase.trans (mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ z))
  dsimp only [c] at *
  linarith

theorem eventually_mid {T K q ν : ℕ → ℝ} {ε : ℝ}
    (hv : Tendsto ν atTop atTop) (hK : ∀ᶠ j in atTop, 1 ≤ K j) (hq : ∀ᶠ j in atTop, 1 ≤ q j)
    (hε : 0 < ε) (hsmall : (fun j ↦ K j * q j) =o[atTop] ν) (hνT : ∀ᶠ j in atTop, ν j ≤ T j) :
    ∀ᶠ j in atTop, Mid (T j) (K j) (ε*T j/q j) (exp (-ν j)) := by
  apply eventually_mid_variable (ε:=fun _ ↦ ε) hv hK hq (Eventually.of_forall (fun _ ↦ hε)) _ hνT
  simpa only [div_eq_mul_inv,mul_comm] using hsmall.const_mul_left ε⁻¹

/-- Any fixed `0<θ≤1` allows `ν = T^θ`; set `θ = 3/5` in the model. -/
theorem power_scale {T : ℕ → ℝ} {θ : ℝ} (hT : Tendsto T atTop atTop)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun j ↦ (T j)^θ) atTop atTop ∧ ∀ᶠ j in atTop, (T j)^θ ≤ T j :=
  ⟨(tendsto_rpow_atTop hθ).comp hT, (hT.eventually_ge_atTop 1).mono fun _ h ↦
    rpow_le_self_of_one_le h hθ₁⟩

/-- If the scale comparison is given as `ν=o(T)`, it implies the one-sided upper
    bound assumed by `eventually_mid`. -/
theorem scale_le_of_littleO {T ν : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hv : ν =o[atTop] T) :
    ∀ᶠ j in atTop, ν j ≤ T j := by
  filter_upwards [hT.eventually_ge_atTop 0, hv.bound (show (0:ℝ)<1 by norm_num)] with j hjT hj
  simp only [Real.norm_eq_abs, abs_of_nonneg hjT, one_mul] at hj
  exact (le_abs_self _).trans hj

/-- Concrete intermediate component corollary with `ν = T^(3/5)`. -/
theorem eventually_mid_threeFifths {T K q : ℕ → ℝ} {ε : ℝ}
    (hT : Tendsto T atTop atTop) (hK : ∀ᶠ j in atTop, 1 ≤ K j) (hq : ∀ᶠ j in atTop, 1 ≤ q j)
    (hε : 0 < ε) (hsmall : (fun j ↦ K j * q j) =o[atTop] (fun j ↦ (T j)^(3/5 : ℝ))) :
    ∀ᶠ j in atTop, Mid (T j) (K j) (ε*T j/q j) (exp (-(T j)^(3/5 : ℝ))) := by
  obtain ⟨hv,hvT⟩ := power_scale (θ:=(3/5 : ℝ)) hT (by norm_num) (by norm_num)
  exact eventually_mid hv hK hq hε hsmall hvT

/-- Concrete near component corollary with `ν = T^(3/5)`. -/
theorem eventually_near_threeFifths {T K ℓ : ℕ → ℝ} {ε : ℝ}
    (hT : Tendsto T atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hK : ∀ᶠ j in atTop, 1 ≤ K j) (hε : 0 < ε) (he : ε ≤ 1) (hsmall : K =o[atTop] ℓ)
    (hv : ∀ᶠ j in atTop, ℓ j ≤ (T j)^(3/5 : ℝ)) :
    ∀ᶠ j in atTop, Near (T j) (K j) ε (exp (-ℓ j)) (exp (-(T j)^(3/5 : ℝ))) :=
  eventually_near hT hℓ hK hε he hsmall hv

end E66.TailParam
