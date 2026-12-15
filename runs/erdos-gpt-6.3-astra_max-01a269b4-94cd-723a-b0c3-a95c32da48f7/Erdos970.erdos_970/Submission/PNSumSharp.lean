import Submission.PNDef

/-! Quantitative passage from ramp sums to sharp sums. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Real Filter Finset

private lemma mul_ramp {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ) :
    (x:ℂ) * ramp x a = ∑ n ∈ seg x, ((x:ℂ) - n) * a n := by
  unfold ramp
  rw [Finset.mul_sum]
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp

private lemma diff_ramp {x y d : ℝ} (hx : 0 < x) (hd : 1 ≤ d) (hy : y = x + d)
    (a : ℕ → ℂ) :
    (d:ℂ) * (∑ n ∈ seg x, a n) = (y:ℂ) * ramp y a - (x:ℂ) * ramp x a -
      ∑ n ∈ seg y \ seg x, ((y:ℂ) - n) * a n := by
  have hxy : seg x ⊆ seg y := fun n hn ↦ by
    obtain ⟨h₁,h₂⟩ := mem_seg.mp hn
    exact mem_seg.mpr ⟨h₁, by linarith⟩
  rw [mul_ramp (by linarith : 0 < y), mul_ramp hx, Finset.sum_sdiff_eq_sub hxy,
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hy, Complex.ofReal_add]
  ring

private lemma interval_bound {x y d : ℝ} (hx : 0 < x) (hd : 1 ≤ d) (hy : y = x + d)
    {a : ℕ → ℂ} (ha : Small a) :
    ‖∑ n ∈ seg y \ seg x, ((y:ℂ) - n) * a n‖ ≤ 2 * d * (d * (1 + log y)) := by
  have h₀ : 0 ≤ d := by linarith
  have h₁ : 1 ≤ y := by linarith
  have hlog := Real.log_nonneg h₁
  have hcard : ((seg y \ seg x).card:ℝ) ≤ 2 * d := by
    have hsub : seg x ⊆ seg y := fun n hn ↦ by
      obtain ⟨h,h'⟩ := mem_seg.mp hn
      exact mem_seg.mpr ⟨h, by linarith⟩
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    simp only [seg, Nat.card_Ioc, Nat.sub_zero]
    linarith [Nat.floor_le (by linarith : 0 ≤ y), Nat.sub_one_lt_floor x]
  calc
    _ ≤ ∑ _n ∈ seg y \ seg x, d * (1 + log y) := by
      refine norm_sum_le_of_le _ fun n hn ↦ ?_
      obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hp,hn'⟩ := mem_seg.mp hm
      have hxn : x < (n:ℝ) := lt_of_not_ge fun h ↦ hnot (mem_seg.mpr ⟨hp,h⟩)
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hn')]
      exact mul_le_mul (by linarith) ((ha n hp).trans (by
        gcongr)) (norm_nonneg _) h₀
    _ = ((seg y \ seg x).card:ℝ) * (d * (1 + log y)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma unsmooth {x y d : ℝ} (hx : 0 < x) (hd : 1 ≤ d) (hy : y = x + d)
    {a : ℕ → ℂ} (ha : Small a) (hrx : x * ‖ramp x a‖ ≤ d^2)
    (hry : y * ‖ramp y a‖ ≤ 4 * d^2) :
    ‖∑ n ∈ seg x, a n‖ ≤ d * (7 + 2 * log y) := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < d)
  calc
    _ = ‖(d:ℂ) * (∑ n ∈ seg x, a n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ d)]
    _ ≤ ‖(y:ℂ) * ramp y a‖ + ‖(x:ℂ) * ramp x a‖ +
        ‖∑ n ∈ seg y \ seg x, ((y:ℂ) - n) * a n‖ := by
      rw [diff_ramp hx hd hy]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 4 * d^2 + d^2 + 2 * d * (d * (1 + log y)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ y), Real.norm_of_nonneg hx.le]
      exact add_le_add (add_le_add hry hrx) (interval_bound hx hd hy ha)
    _ = _ := by ring

/-- Convenient common scale for applying the analytic estimates. -/
def sharpT (x : ℝ) : ℝ := (log x) ^ ((200 : ℕ) : ℝ)⁻¹

theorem sharpT_atTop : Tendsto sharpT atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < ((200 : ℕ) : ℝ)⁻¹)).comp tendsto_log_atTop

theorem sharpT_pow {x : ℝ} (hx : 1 ≤ x) : sharpT x ^ 200 = log x :=
  Real.rpow_inv_natCast_pow (Real.log_nonneg hx) (by decide)

theorem log_pow_le_x (m : ℕ) : ∀ᶠ x : ℝ in atTop, (log x)^m ≤ x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (m:ℝ) (s:=1) zero_lt_one).bound zero_lt_one] with x hx h
  simp only [Real.rpow_one, Real.rpow_natCast, one_mul, Real.norm_of_nonneg (by linarith : 0 ≤ x),
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) m)] at h
  exact h

private lemma weighted_ramp_le {x y D : ℝ} (hD : 0 < D)
    (hy : 0 < y) (hxy : y ≤ x) {a : ℕ → ℂ} (h : ‖ramp y a‖ ≤ y / D^2) :
    y * ‖ramp y a‖ ≤ (x / D)^2 := by
  calc
    _ ≤ y * (y / D^2) := mul_le_mul_of_nonneg_left h hy.le
    _ = (y / D)^2 := by rw [div_pow, ← mul_div_assoc, sq y]
    _ ≤ _ := by gcongr

/-- Difference `y ramp(y) - x ramp(x)` at separation `x / T^m`.
We choose enough extra powers in the ramp estimate to pay for differencing. -/
private lemma sharp_step {x T : ℝ} (hx : 1 ≤ x) (hT : 11 ≤ T) (hl : T^200 = log x)
    (A m : ℕ) (hm : m = 200 * A + 201) (hb : T^m ≤ x) {a : ℕ → ℂ} (ha : Small a)
    (hr : ∀ y : ℝ, 0 < y → T^200 ≤ log y → log y ≤ 2*T^200 → ‖ramp y a‖ ≤ y / T^(m*2)) :
    ‖∑ n ∈ seg x, a n‖ ≤ x / (log x)^A := by
  have hx₀ : 0 < x := by linarith
  have ht : 1 ≤ T := by linarith
  have ht₀ : 0 < T := by linarith
  have ht' : 1 ≤ T^200 := one_le_pow₀ ht
  let d := x / T^m
  let y := x + d
  have hd : 1 ≤ d := (one_le_div (by positivity : 0 < T^m)).mpr hb
  have hdx : d ≤ x := div_le_self hx₀.le (one_le_pow₀ ht)
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hy : y ≤ 2*x := by dsimp [y]; linarith
  have hylog : log y ≤ 2*T^200 := calc
    log y ≤ log (2*x) := Real.log_le_log (by linarith) hy
    _ = log 2 + log x := Real.log_mul (by norm_num) hx₀.ne'
    _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hrx := hr x hx₀ hl.le (by linarith)
  have hry := hr y (hx₀.trans_le hxy) (hl.le.trans (Real.log_le_log hx₀ hxy)) hylog
  rw [pow_mul T m 2] at hrx hry
  have hbx : x * ‖ramp x a‖ ≤ d^2 :=
    weighted_ramp_le (by positivity) hx₀ le_rfl hrx
  have hby : y * ‖ramp y a‖ ≤ 4*d^2 := by
    refine (weighted_ramp_le (by positivity) (by linarith) hy hry).trans ?_
    rw [mul_div_assoc, mul_pow]
    exact le_of_eq (by change (2:ℝ)^2 * d^2 = 4*d^2; norm_num)
  calc
    _ ≤ d * (7 + 2 * log y) := unsmooth hx₀ hd rfl ha hbx hby
    _ ≤ d * T^201 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ d)
      rw [show 201 = 200+1 from rfl, pow_succ]
      linarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ T^200)]
    _ = x / (log x)^A := by
      dsimp [d]
      rw [hm, pow_add, pow_mul, ← hl]
      field_simp

/-- A sharp-cutoff estimate uniform in the coefficients, with the bandwidth
exponent at least the prescribed parameter `b`. -/
theorem sharp (hh : RampBound) (A b : ℕ) :
    ∃ k : ℕ, b ≤ k ∧ ∀ᶠ x : ℝ in atTop, ∀ a : ℕ → ℂ,
      Small a → Nice a (sharpT x) k → ‖∑ n ∈ seg x, a n‖ ≤ x / (log x)^A := by
  let m := 200 * A + 201
  obtain ⟨j, hj⟩ := hh (m*2)
  refine ⟨max b j, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), sharpT_atTop.eventually (eventually_ge_atTop 11),
    sharpT_atTop.eventually hj, log_pow_le_x m] with x hx ht hr hb
  intro a ha hn
  have hT : 1 ≤ sharpT x := by linarith
  have hlog := sharpT_pow hx
  have hmx : sharpT x ^ m ≤ x := calc
    _ ≤ sharpT x ^ (200 * m) := pow_le_pow_right₀ hT (by omega)
    _ = (log x)^m := by rw [pow_mul, hlog]
    _ ≤ _ := hb
  refine sharp_step hx ht hlog A m rfl hmx ha (fun y hy h₁ h₂ ↦ hr y hy h₁ h₂ a ha ?_)
  obtain ⟨F, hF, hbnd⟩ := hn
  exact ⟨F, hF, fun s hs ↦ hbnd s ⟨hs.1, hs.2.trans (pow_le_pow_right₀ hT (le_max_right _ _))⟩⟩

end E970.PN
