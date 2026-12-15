import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier and geometric-kernel estimates for the cap-five argument

On the unit additive circle with normalized Haar measure, this file proves
Parseval and the Cauchy product for absolutely convergent one-sided Fourier
series, and the relevant L¹–L² triangle estimate.

For radii `ρₙ = 1 - 1/(n+2)`, the normalized geometric kernels
`Yₙ = √(1-ρₙ²) / |1-ρₙ z|` have squared integral 1 and converge to zero
away from the point `z = 1`.  Clipping at an arbitrary level and applying
dominated convergence, with the squared-integral bound controlling the
clipping tail, proves that their L¹ integrals tend to zero.  This avoids
needing an explicit logarithmic integral estimate.
-/

open Filter MeasureTheory AddCircle
open scoped BigOperators ENNReal Real ComplexConjugate Topology
noncomputable section
namespace Erdos28CapFiveFourier

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
abbrev Circle := AddCircle (1 : ℝ)
abbrev μ : Measure Circle := AddCircle.haarAddCircle

def series (c : ℕ → ℂ) : C(Circle, ℂ) := ∑' n, c n • fourier (n : ℤ)

lemma series_summable (c : ℕ → ℂ) (hc : Summable fun n => ‖c n‖) :
    Summable (fun n : ℕ => c n • (fourier (n : ℤ) : C(Circle,ℂ))) := by
  apply Summable.of_norm_bounded hc
  intro n
  simp [norm_smul, fourier_norm]

theorem series_eval (c : ℕ → ℂ) (hc : Summable fun n => ‖c n‖) (x : Circle) :
    series c x = ∑' n, c n * fourier (n : ℤ) x := by
  have hs := series_summable c hc
  have h := (ContinuousMap.evalCLM ℂ x).map_tsum hs
  simpa [series, smul_eq_mul] using h

/-- Parseval for an absolutely convergent one-sided Fourier series. -/
theorem series_parseval (c : ℕ → ℂ) (hc : Summable fun n => ‖c n‖) :
    ∫ x : Circle, ‖series c x‖^2 ∂μ = ∑' n : ℕ, ‖c n‖^2 := by
  let v : ℕ → Lp ℂ 2 μ := fun n => fourierLp 2 (n : ℤ)
  have hv : Orthonormal ℂ v := by
    exact (orthonormal_fourier (T := (1 : ℝ))).comp (fun n : ℕ => (n : ℤ)) (by intro i j h; change (i : ℤ) = (j : ℤ) at h; exact Int.ofNat.inj h)
  have hs := series_summable c hc
  let F := series c
  let F₂ : Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ) F
  have hh : HasSum (fun n => c n • v n) F₂ := by
    have hh' := (ContinuousMap.toLp 2 μ ℂ).hasSum hs.hasSum
    convert hh' using 1
    · funext n
      simp only [map_smul]
      rfl
    · rfl
  have hfin : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, c n • v n‖^2 =
      ∑ n ∈ Finset.range N, ‖c n‖^2 := by
    intro N
    have h := hv.inner_sum c c (Finset.range N)
    apply_fun Complex.re at h
    simpa [inner_self_eq_norm_sq_to_K, RCLike.conj_mul, ← Complex.ofReal_pow] using h
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖c n‖^2)
      atTop (𝓝 (‖F₂‖^2)) := by
    have ht := hh.tendsto_sum_nat.norm.pow 2
    simp_rw [hfin] at ht
    exact ht
  have hsum : HasSum (fun n => ‖c n‖^2) (‖F₂‖^2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => sq_nonneg _) _).mpr hlim
  have hnorm : ‖F₂‖^2 = ∫ x : Circle, ‖F x‖^2 ∂μ := by
    have h := congrArg RCLike.re (@L2.inner_def Circle ℂ ℂ _ _ _ _ _ F₂ F₂)
    rw [← integral_re] at h
    · simp only [← norm_sq_eq_re_inner] at h
      calc
        ‖F₂‖^2 = ∫ x : Circle, ‖F₂ x‖^2 ∂μ := h
        _ = ∫ x : Circle, ‖F x‖^2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ F] with x hx
          rw [hx]
    · exact L2.integrable_inner F₂ F₂
  change (∫ x : Circle, ‖F x‖^2 ∂μ) = _
  rw [← hnorm]
  exact hsum.tsum_eq.symm


/-- Cauchy product on the coefficient side. -/
def conv (c d : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * d p.2

lemma conv_summable (c d : ℕ → ℂ)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    Summable (fun n => ‖conv c d n‖) := by
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm hc hd

/-- Multiplication of uniformly convergent one-sided Fourier series is
    the Cauchy product of their coefficients. -/
theorem series_mul (c d : ℕ → ℂ)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    series c * series d = series (conv c d) := by
  let f : ℕ → C(Circle,ℂ) := fun n => c n • fourier (n : ℤ)
  let g : ℕ → C(Circle,ℂ) := fun n => d n • fourier (n : ℤ)
  have hf : Summable (fun n => ‖f n‖) := by simpa only [f, norm_smul, fourier_norm, mul_one] using hc
  have hg : Summable (fun n => ‖g n‖) := by simpa only [g, norm_smul, fourier_norm, mul_one] using hd
  have hp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  change (∑' n, f n) * (∑' n, g n) = _ at hp
  unfold series
  rw [hp]
  apply tsum_congr
  intro n
  unfold conv
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  ext x
  dsimp only [f,g]
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hfour : fourier (i : ℤ) x * fourier (j : ℤ) x = fourier (n : ℤ) x := by
    rw [← fourier_add, ← Nat.cast_add, hij']
  rw [← hfour]
  ring

lemma series_sub (c d : ℕ → ℂ)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    series (fun n => c n - d n) = series c - series d := by
  unfold series
  have hf := series_summable c hc
  have hg := series_summable d hd
  rw [← hf.tsum_sub hg]
  apply tsum_congr
  intro n
  simp [sub_smul]

lemma series_const_mul (z : ℂ) (c : ℕ → ℂ)
    (hc : Summable fun n => ‖c n‖) :
    series (fun n => z*c n) = z • series c := by
  unfold series
  have hf := series_summable c hc
  rw [← hf.tsum_const_smul z]
  apply tsum_congr
  intro n
  simp [mul_smul]


lemma continuous_integrable {f : Circle → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- On a probability circle, L¹ is at most L². -/
lemma l1_le_l2 (f : C(Circle,ℂ)) :
    (∫ x : Circle, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x : Circle, ‖f x‖^2 ∂μ) := by
  have hf : MemLp (fun x => f x) (ENNReal.ofReal 2) μ := by
    simpa using (f.memLp μ ℂ (p := 2))
  have hg : MemLp (fun _ : Circle => (1 : ℂ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simpa [Real.sqrt_eq_rpow, Real.rpow_natCast] using h

/-- The core L¹-versus-L² triangle inequality on normalized Haar measure. -/
theorem l1_l2_square_minus (f g : C(Circle, ℂ)) :
    (∫ x : Circle, ‖f x‖^2 ∂μ) ≤
      Real.sqrt (∫ x : Circle, ‖(f*f-g) x‖^2 ∂μ) +
      ∫ x : Circle, ‖g x‖ ∂μ := by
  let h : C(Circle, ℂ) := f*f-g
  have hf : Integrable (fun x : Circle => ‖f x‖^2) μ :=
    continuous_integrable (f.continuous.norm.pow 2)
  have hh : Integrable (fun x : Circle => ‖h x‖) μ :=
    continuous_integrable h.continuous.norm
  have hg : Integrable (fun x : Circle => ‖g x‖) μ :=
    continuous_integrable g.continuous.norm
  have ht : (∫ x : Circle, ‖f x‖^2 ∂μ) ≤ ∫ x : Circle, (‖h x‖+‖g x‖) ∂μ := by
    apply integral_mono hf (hh.add hg)
    intro x
    change ‖f x‖^2 ≤ ‖h x‖+‖g x‖
    have hn := norm_add_le (h x) (g x)
    have he : h x + g x = f x * f x := by simp [h]
    rw [he, norm_mul] at hn
    nlinarith
  rw [integral_add hh hg] at ht
  change (∫ x : Circle, ‖f x‖^2 ∂μ) ≤
    Real.sqrt (∫ x : Circle, ‖h x‖^2 ∂μ) + ∫ x : Circle, ‖g x‖ ∂μ
  have hc := l1_le_l2 h
  linarith


/-- The geometric kernel as a uniformly convergent Fourier series. -/
def kernel (ρ : ℝ) : C(Circle,ℂ) := series (fun n => (ρ : ℂ)^n)

lemma geom_coeff_summable (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => ‖(ρ : ℂ)^n‖) := by
  simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg h0] using
    summable_geometric_of_lt_one h0 h1

lemma fourier_nat_pow (x : Circle) (n : ℕ) :
    fourier (n : ℤ) x = (fourier 1 x)^n := by
  rw [fourier_one]
  simp only [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem kernel_eval (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (x : Circle) :
    kernel ρ x = (1-(ρ : ℂ)*fourier 1 x)⁻¹ := by
  rw [kernel, series_eval _ (geom_coeff_summable ρ h0 h1)]
  have hn : ‖(ρ : ℂ)*fourier 1 x‖ < 1 := by
    have hunit : ‖fourier 1 x‖ = 1 := by
      rw [fourier_one]; exact Circle.norm_coe _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, hunit, mul_one]
    exact h1
  have hgeom := tsum_geometric_of_norm_lt_one hn
  have heq (n : ℕ) : (ρ : ℂ)^n * fourier (n : ℤ) x = ((ρ : ℂ)*fourier 1 x)^n := by
    rw [fourier_nat_pow, mul_pow]
  simp_rw [heq]
  exact hgeom

/-- Parseval and the geometric series give the exact squared L² norm. -/
theorem kernel_sq_integral (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (∫ x : Circle, ‖kernel ρ x‖^2 ∂μ) = (1-ρ^2)⁻¹ := by
  rw [kernel, series_parseval _ (geom_coeff_summable ρ h0 h1)]
  have hρ2 : ρ^2 < 1 := by nlinarith
  have he (n : ℕ) : ‖(ρ : ℂ)^n‖^2 = (ρ^2)^n := by
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [he]
  exact tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2

/-- The additive circle is not discrete at zero. -/
local instance circle_nhds_ne_zero_neBot : (𝓝[≠] (0 : Circle)).NeBot := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [r, Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1=2 by norm_num] using h
  have hc : Tendsto (fun n => (r n : Circle)) atTop (𝓝 0) := by
    have h := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hr
    simpa only [Function.comp_def, QuotientAddGroup.mk'_apply, map_zero] using h
  have hn : ∀ n, (r n : Circle) ≠ 0 := by
    intro n
    have hp : 0 < (n : ℝ) + 2 := by positivity
    have hmem : r n ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact (div_pos one_pos hp).le
      · apply (div_lt_one hp).2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    intro he
    have hz : r n = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp he
    exact (ne_of_gt (div_pos one_pos hp)) hz
  exact ((tendsto_nhdsWithin_iff).2 ⟨hc, Filter.Eventually.of_forall hn⟩).neBot

local instance : NullSingletonClass μ := Measure.IsAddHaarMeasure.nullSingletonClass μ

/-- A concrete sequence of radii approaching the boundary from below. -/
def radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 < (n : ℝ) + 2 := by linarith
  have hl : 1 / ((n : ℝ)+2) ≤ 1 := (div_le_one hp).2 (by linarith)
  dsimp [radius]; linarith

lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  have hp : 0 < (n : ℝ) + 2 := by positivity
  have hi := div_pos one_pos hp
  dsimp [radius]; linarith

lemma radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have h := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1=2 by norm_num] using h
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h')

def normalizedKernel (n : ℕ) (x : Circle) : ℝ :=
  Real.sqrt (1-(radius n)^2) * ‖kernel (radius n) x‖

lemma normalizedKernel_nonneg (n : ℕ) (x : Circle) : 0 ≤ normalizedKernel n x :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

lemma normalizedKernel_continuous (n : ℕ) : Continuous (normalizedKernel n) := by
  exact continuous_const.mul (kernel (radius n)).continuous.norm

lemma normalizedKernel_sq_integral (n : ℕ) :
    ∫ x : Circle, (normalizedKernel n x)^2 ∂μ = 1 := by
  have hρ0 := radius_nonneg n
  have hρ1 := radius_lt_one n
  have hp : 0 < 1-(radius n)^2 := by nlinarith
  calc
    (∫ x : Circle, (normalizedKernel n x)^2 ∂μ) =
        (1-(radius n)^2) * ∫ x : Circle, ‖kernel (radius n) x‖^2 ∂μ := by
      simp_rw [normalizedKernel, mul_pow, Real.sq_sqrt hp.le]
      rw [integral_const_mul]
    _ = 1 := by rw [kernel_sq_integral _ hρ0 hρ1]; exact mul_inv_cancel₀ (ne_of_gt hp)

lemma fourier_one_ne_one {x : Circle} (hx : x ≠ 0) : fourier 1 x ≠ 1 := by
  intro h
  apply hx
  apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
  apply Subtype.ext
  simpa only [fourier_one, AddCircle.toCircle_zero, Circle.coe_one] using h

lemma normalizedKernel_tendsto_zero {x : Circle} (hx : x ≠ 0) :
    Tendsto (fun n => normalizedKernel n x) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (1-(radius n)^2)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (radius_tendsto.pow 2)).sqrt
  have hd : (1 : ℂ) - fourier 1 x ≠ 0 := sub_ne_zero.mpr (Ne.symm (fourier_one_ne_one hx))
  have hc : Tendsto (fun n => ((1 : ℂ) - (radius n : ℂ)*fourier 1 x)⁻¹)
      atTop (𝓝 (((1 : ℂ)-fourier 1 x)⁻¹)) := by
    have hr : Tendsto (fun n => (radius n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp radius_tendsto
    have hd' : (1 : ℂ) - 1 * fourier 1 x ≠ 0 := by simpa only [one_mul] using hd
    simpa only [one_mul] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).sub
        (hr.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => fourier 1 x) atTop (𝓝 (fourier 1 x))))).inv₀ hd'
  have ht := hs.mul hc.norm
  have heq : (fun n => normalizedKernel n x) =
      (fun n => Real.sqrt (1-(radius n)^2) *
        ‖((1 : ℂ)-(radius n : ℂ)*fourier 1 x)⁻¹‖) := by
    funext n
    rw [normalizedKernel, kernel_eval _ (radius_nonneg n) (radius_lt_one n)]
  rw [heq]
  simpa using ht

/-- Clipping at a constant yields a uniformly bounded dominated-convergence family. -/
lemma normalizedKernel_clip_tendsto (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n => ∫ x : Circle, min (normalizedKernel n x) C ∂μ) atTop (𝓝 0) := by
  have hc (n : ℕ) : Continuous (fun x => min (normalizedKernel n x) C) :=
    (normalizedKernel_continuous n).min continuous_const
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => min (normalizedKernel n x) C) (f := fun _ => (0 : ℝ))
    (fun _ => C)
    (fun n => (hc n).aestronglyMeasurable)
    (integrable_const C)
    (by
      intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (le_min (normalizedKernel_nonneg n x) hC)]
      exact min_le_right _ _)
    (by
      filter_upwards [Measure.ae_ne μ (0 : Circle)] with x hx
      simpa [min_eq_left hC] using (normalizedKernel_tendsto_zero hx).min
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)))
  simpa using ht

/-- A uniformly L²-bounded family which converges pointwise away from zero
has normalized L¹ norm tending to zero. -/
theorem normalized_kernel_l1_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      Real.sqrt (1-(radius n)^2) * (∫ x : Circle, ‖kernel (radius n) x‖ ∂μ) < ε := by
  let C : ℝ := 2 / ε
  have hC : 0 < C := div_pos (by norm_num) he
  have hCinv : 1 / C = ε / 2 := by dsimp [C]; field_simp
  have hc := normalizedKernel_clip_tendsto C hC.le
  have hh : ∀ᶠ n in atTop, (∫ x : Circle, min (normalizedKernel n x) C ∂μ) < ε/2 :=
    hc.eventually_lt_const (by linarith)
  filter_upwards [hh] with n hn
  have hi : (∫ x : Circle, normalizedKernel n x ∂μ) ≤
      (∫ x : Circle, min (normalizedKernel n x) C ∂μ) + 1 / C := by
    have hy : Integrable (normalizedKernel n) μ :=
      continuous_integrable (normalizedKernel_continuous n)
    have hclip : Integrable (fun x => min (normalizedKernel n x) C) μ :=
      continuous_integrable ((normalizedKernel_continuous n).min continuous_const)
    have hsq : Integrable (fun x => (normalizedKernel n x)^2 / C) μ :=
      continuous_integrable ((normalizedKernel_continuous n).pow 2 |>.div_const C)
    have hb : (∫ x : Circle, normalizedKernel n x ∂μ) ≤
        ∫ x : Circle, (min (normalizedKernel n x) C + (normalizedKernel n x)^2/C) ∂μ := by
      apply integral_mono hy (hclip.add hsq)
      intro x
      let y := normalizedKernel n x
      have hy0 : 0 ≤ y := normalizedKernel_nonneg n x
      change y ≤ min y C + y^2/C
      rcases le_total y C with h | h
      · rw [min_eq_left h]
        have : 0 ≤ y^2/C := div_nonneg (sq_nonneg y) hC.le
        linarith
      · rw [min_eq_right h]
        have hh : y*C ≤ y*y := mul_le_mul_of_nonneg_left h hy0
        have hh' : y ≤ y^2/C := (le_div_iff₀ hC).2 (by nlinarith)
        linarith
    rw [integral_add hclip hsq, integral_div, normalizedKernel_sq_integral] at hb
    exact hb
  rw [hCinv] at hi
  have heq : (∫ x : Circle, normalizedKernel n x ∂μ) =
      Real.sqrt (1-(radius n)^2) * ∫ x : Circle, ‖kernel (radius n) x‖ ∂μ := by
    exact integral_const_mul _ _
  rw [heq] at hi
  linarith

#print axioms normalized_kernel_l1_small
#print axioms normalizedKernel_tendsto_zero
#print axioms kernel_eval
#print axioms kernel_sq_integral
#print axioms l1_l2_square_minus
#print axioms series_mul
#print axioms series_parseval
end Erdos28CapFiveFourier
