import Submission.PNDef

/-! The twisted logarithmic derivative, with the main term subtracted
coefficient by coefficient. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Real Filter DirichletCharacter
open scoped Topology

lemma band_re {T : ℝ} (hT : 4 ≤ T) {k : ℕ} {s : ℂ} (hs : s ∈ band T k) :
    3/4 ≤ s.re ∧ |s.re - 1| ≤ 1/T := by
  have ht : 0 < T := by linarith
  have hle : T ≤ T^100 := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 1 ≤ 100))
  have hu := hs.1.trans (one_div_le_one_div_of_le ht hle)
  exact ⟨by linarith [(abs_le.mp hu).1, one_div_le_one_div_of_le (by norm_num) hT], hu⟩

/-- Consequence of the regular L-function bounds for modulus one. -/
lemma regular_zeta (hr : RegBound) (k : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∃ G : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = G s + 1 / (s-1)) ∧
      (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s) ∧
      ∀ s : ℂ, |s.re-1| ≤ 1/T → |s.im| ≤ T^k → ‖G s‖ ≤ T^4 := by
  filter_upwards [hr k, eventually_ge_atTop (1:ℝ)] with T h hT
  obtain ⟨G, hG, hd, hb⟩ := h 1 (by simpa using (one_le_pow₀ hT (n := k))) 1
  refine ⟨G, fun s hs hs' ↦ ?_, hd, fun s hs hi ↦ (hb s hs hi).1⟩
  simpa [pole] using hG s hs hs'

variable {q : ℕ} [NeZero q]

/-- `χ Λ` less the principal indicator. -/
def twistSub (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0

lemma small_twistSub (χ : DirichletCharacter ℂ q) : Small (twistSub χ) := by
  intro n _
  unfold twistSub
  apply (norm_sub_le _ _).trans
  rw [add_comm (1:ℝ), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine add_le_add ?_ (by split <;> simp)
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log


private lemma series_twistSub (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistSub χ) s = -logDeriv χ.LFunction s - if χ = 1 then riemannZeta s else 0 := by
  let a := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
  have he : LSeries a s = -logDeriv χ.LFunction s := by
    simp only [logDeriv, Pi.div_apply]
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  by_cases hχ : χ = 1
  · have h : twistSub χ = a - 1 := by funext n; simp [twistSub, a, hχ]
    rw [h, if_pos hχ, LSeries_sub (χ.LSeriesSummable_twist_vonMangoldt hs)
      (LSeriesSummable_one_iff.mpr hs), LSeries_one_eq_riemannZeta hs]
    exact congrArg (· - riemannZeta s) he
  · have h : twistSub χ = a := by funext n; simp [twistSub, a, hχ]
    rw [h, he, if_neg hχ, sub_zero]

private lemma logDeriv_aux {χ : DirichletCharacter ℂ q} {H : ℂ → ℂ}
    (he : ∀ z : ℂ, 1 < z.re → H z = if χ = 1 then (z-1) * χ.LFunction z else χ.LFunction z)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv H s = logDeriv χ.LFunction s + if χ = 1 then 1/(s-1) else 0 := by
  have h₁ : ∀ᶠ z in 𝓝 s, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  by_cases hχ : χ = 1
  · have hH : H =ᶠ[𝓝 s] fun z ↦ (z-1) * χ.LFunction z := by
      filter_upwards [h₁] with z hz
      rw [he z hz, if_pos hχ]
    have hne : s ≠ 1 := by intro h; simp [h] at hs
    have hL := χ.LFunction_ne_zero_of_one_le_re (.inr hne) hs.le
    have h := logDeriv_mul (f:=fun z ↦ z-1) (g:=χ.LFunction) s
      (sub_ne_zero.mpr hne) hL (by fun_prop) (χ.differentiableAt_LFunction s (.inl hne))
    simp only [logDeriv, Pi.div_apply] at h ⊢
    rw [hH.deriv_eq, hH.eq_of_nhds, h, deriv_sub_const, deriv_id'', if_pos hχ]
    exact add_comm _ _
  · have hH : H =ᶠ[𝓝 s] χ.LFunction := by
      filter_upwards [h₁] with z hz
      rw [he z hz, if_neg hχ]
    simp only [logDeriv, Pi.div_apply]
    rw [hH.deriv_eq, hH.eq_of_nhds, if_neg hχ, add_zero]

private lemma diff_logDeriv {H : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ H z)
    {s : ℂ} (hs : 0 < s.re) (hn : H s ≠ 0) :
    DifferentiableAt ℂ (logDeriv H) s := by
  have ho : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hD : DifferentiableOn ℂ H {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (hd z hz).differentiableWithinAt
  exact (hD.analyticAt ho).deriv.differentiableAt.div (hd s hs) hn

lemma nice_twistSub (hz : ZeroBound) (hr : RegBound) (k : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ T^k → ∀ χ : DirichletCharacter ℂ q,
      Nice (twistSub χ) T k := by
  filter_upwards [hz k, regular_zeta hr k, eventually_ge_atTop (4:ℝ)] with T hZ hG hT
  intro q inst hq χ
  obtain ⟨H, he, hd, hb⟩ := hZ q hq χ
  obtain ⟨G, hG, hdG, hbG⟩ := hG
  refine ⟨fun s ↦ -logDeriv H s - if χ = 1 then G s else 0, ?_, ?_⟩
  · intro s hs
    have hne : s ≠ 1 := by intro h; simp [h] at hs
    dsimp only
    rw [series_twistSub χ hs, logDeriv_aux he hs, hG _ (by linarith) hne]
    split <;> ring
  · intro s hs
    obtain ⟨hn,hb'⟩ := hb s hs
    obtain ⟨hr', hre⟩ := band_re hT hs
    have hs₀ : 0 < s.re := by linarith
    have ht : 0 < T := by linarith
    have ht' : 1 ≤ T := by linarith
    have hne : H s ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 1/T^100).trans_le hn)
    constructor
    · have hdiff := (diff_logDeriv hd hs₀ hne).neg
      by_cases hχ : χ = 1
      · simp only [if_pos hχ]
        exact hdiff.sub (hdG s hs₀)
      · simp only [if_neg hχ, sub_zero]
        exact hdiff
    · apply (norm_sub_le _ _).trans
      rw [norm_neg]
      calc
        _ ≤ T^150 + T^4 := by
          refine add_le_add hb' ?_
          split
          · exact hbG _ hre hs.2
          · rw [norm_zero]; positivity
        _ ≤ T^150 * T := by
          linarith only [show 0 ≤ T^150 by positivity, pow_le_pow_right₀ ht' (by decide : 4 ≤ 150),
            mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ T^150)]
        _ ≤ T^200 := by rw [← pow_succ]; exact pow_le_pow_right₀ ht' (by decide)

end E970.PN
