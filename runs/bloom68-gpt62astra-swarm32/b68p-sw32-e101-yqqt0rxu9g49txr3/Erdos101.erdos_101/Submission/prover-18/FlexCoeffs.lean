import FormalConjecturesUtil

/-! # Coefficient readout for degree-two four-web leaf profiles

Moments on the fixed interior slab `(-1,1)` give bounded, measurable coefficients depending
only on the single line type. They need not be chosen measurably from the witness polynomials
supplied separately at each true event tuple.
-/
noncomputable section
namespace E101FlexCoeffs
open Set MeasureTheory Filter

/-- Lebesgue measure on the interior intercept slab. -/
def band : Measure ℝ := volume.restrict (Ioo (-1) 1)

instance : IsFiniteMeasure band := by
  dsimp [band]
  exact ⟨by simp [Measure.restrict_apply,Real.volume_Ioo]⟩

@[simp] theorem mass_band : band.real univ = 2 := by
  norm_num [band,Measure.real,Measure.restrict_apply,Real.volume_Ioo]

private theorem int_pow (k : ℕ) : (∫ x : ℝ, x^k ∂band) =
    (1-(-1:ℝ)^(k+1))/((k:ℝ)+1) := by
  unfold band
  rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le (by norm_num),integral_pow,one_pow]

private theorem itegr_pow (k : ℕ) : Integrable (fun x : ℝ => x^k) band := by
  exact (continuous_pow k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Unnormalized moment against `x^k`. -/
def mom (k : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, x^k * f x ∂band

@[fun_prop] theorem mom_meas {A : Type*} [MeasurableSpace A] {F : A → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (k : ℕ) : Measurable fun a => mom k (F a) := by
  have u : Measurable fun z : A × ℝ => z.2^k * F z.1 z.2 :=
    (measurable_snd.pow_const k).mul hF
  exact (u.stronglyMeasurable.integral_prod_right' (ν:=band)).measurable

/-- Uniform boundedness even when the bound is only a.e. on the intercept slab. -/
theorem abs_mom {f : ℝ → ℝ} {B : ℝ} (hb : ∀ᵐ x ∂band, |f x| ≤ B) (k : ℕ) :
    |mom k f| ≤ 2*B := by
  have h : ∀ᵐ x ∂band, ‖x^k * f x‖ ≤ B := by
    filter_upwards [hb,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(-1:ℝ)) (b:=1))] with x hi hm
    simp only [Real.norm_eq_abs,abs_mul,abs_pow]
    have hy : |x| ≤ 1 := abs_le.mpr ⟨hm.1.le,hm.2.le⟩
    have hx : |x|^k ≤ 1 := pow_le_one₀ (abs_nonneg x) hy
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hi
  simpa [mom,mul_comm] using norm_integral_le_of_norm_le_const h

private theorem quad_mom {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ᵐ x ∂band, f x = a+b*x+c*x^2) (k : ℕ) : mom k f =
    a * ((1-(-1:ℝ)^(k+1))/((k:ℝ)+1)) +
    b * ((1-(-1:ℝ)^(k+1+1))/(((k+1:ℕ):ℝ)+1)) +
    c * ((1-(-1:ℝ)^(k+2+1))/(((k+2:ℕ):ℝ)+1)) := by
  unfold mom
  calc
    _ = ∫ x : ℝ, (a*x^k+b*x^(k+1))+c*x^(k+2) ∂band := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx];ring
    _ = _ := by
      have hu : Integrable (fun x : ℝ => a*x^k+b*x^(k+1)) band := ((itegr_pow k).const_mul a).add ((itegr_pow (k+1)).const_mul b)
      rw [integral_add hu ((itegr_pow (k+2)).const_mul c),
        integral_add ((itegr_pow k).const_mul a) ((itegr_pow (k+1)).const_mul b)]
      simp only [integral_const_mul,int_pow]

/-- The three inverse-moment coordinates for a quadratic profile. -/
def c0 (f : ℝ → ℝ) := (9*mom 0 f-15*mom 2 f)/8

def c1 (f : ℝ → ℝ) := (3*mom 1 f)/2

def c2 (f : ℝ → ℝ) := (45*mom 2 f-15*mom 0 f)/8

/-- The canonical coefficients agree with any polynomial witness, even if only a.e. -/
theorem quad_readout {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ᵐ x ∂band, f x = a+b*x+c*x^2) : c0 f=a ∧ c1 f=b ∧ c2 f=c := by
  have h0 := quad_mom hf 0
  have h1 := quad_mom hf 1
  have h2 := quad_mom hf 2
  norm_num at h0 h1 h2
  dsimp [c0,c1,c2];rw [h0,h1,h2];constructor
  · ring
  exact ⟨by ring,by ring⟩

theorem lin_readout {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ᵐ x ∂band, f x = a+b*x) :
    c0 f=a ∧ c1 f=b := by
  have h := quad_readout (c:=0) (by simpa using hf)
  exact ⟨h.1,h.2.1⟩

theorem coeffs_meas {A : Type*} [MeasurableSpace A] {F : A → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    (Measurable fun a => c0 (F a)) ∧ (Measurable fun a => c1 (F a)) ∧ Measurable fun a => c2 (F a) := by
  have h (k) := mom_meas hF k
  dsimp [c0,c1,c2]; exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem bounds {f : ℝ → ℝ} {B : ℝ} (hb : ∀ᵐ x ∂band, |f x| ≤ B) :
    |c0 f| ≤ 6*B ∧ |c1 f| ≤ 3*B ∧ |c2 f| ≤ 15*B := by
  have h0 := abs_le.mp (abs_mom hb 0); have h1 := abs_le.mp (abs_mom hb 1)
  have h2 := abs_le.mp (abs_mom hb 2)
  simp only [c0,c1,c2,abs_le];constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

end E101FlexCoeffs
