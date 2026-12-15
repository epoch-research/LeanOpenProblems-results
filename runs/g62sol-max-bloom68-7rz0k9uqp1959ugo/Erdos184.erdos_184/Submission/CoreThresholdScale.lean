import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Numerical decay along the core chain

The stopping argument bounds `K^i`, where `K = 100^20`. Taking a twentieth
root bounds the `100^i` factor in the affine recurrence for `-log cᵢ`.
-/

namespace Erdos184.CoreThreshold

/-- Growth factor tested at each stage. -/
def growthFactor : ℕ := 100 ^ 20

/-- Divisor in the density recurrence. -/
def decayDivisor : ℝ := 2000000

/-- The density used at the next step of the peeling argument. -/
noncomputable def nextScale (c : ℝ) : ℝ := c ^ 100 / decayDivisor

/-- The outside-neighbor threshold, equal to the next core threshold. -/
noncomputable def attachment (q c : ℝ) : ℝ := nextScale c * q

lemma attachment_eq (q c : ℝ) : attachment q c = q * c ^ 100 / 2000000 := by
  unfold attachment nextScale decayDivisor
  ring

/-- Iterate the density recurrence starting at `c₀`. -/
noncomputable def scale (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | i + 1 => nextScale (scale c₀ i)

@[simp] lemma scale_zero (c₀ : ℝ) : scale c₀ 0 = c₀ := rfl

lemma scale_succ (c₀ : ℝ) (i : ℕ) : scale c₀ (i + 1) = nextScale (scale c₀ i) := rfl

lemma nextScale_pos {c : ℝ} (hc : 0 < c) : 0 < nextScale c := by
  unfold nextScale decayDivisor
  positivity

lemma nextScale_le {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) : nextScale c ≤ c := by
  have hp := pow_le_pow_of_le_one hc hc' (show 1 ≤ (100 : ℕ) by decide)
  rw [pow_one] at hp
  unfold nextScale decayDivisor
  apply (div_le_iff₀ (by norm_num)).2
  linarith only [hp, hc]

lemma scale_pos {c₀ : ℝ} (hc : 0 < c₀) (i : ℕ) : 0 < scale c₀ i := by
  induction i with
  | zero => exact hc
  | succ i ih => exact nextScale_pos ih

lemma scale_le_initial {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ ≤ 1) (i : ℕ) :
    scale c₀ i ≤ c₀ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (nextScale_le (scale_pos hc i).le (ih.trans hc')).trans ih

private noncomputable def logOffset : ℝ := Real.log decayDivisor / 99

private lemma logOffset_nonneg : 0 ≤ logOffset := by
  unfold logOffset
  have h : 0 ≤ Real.log decayDivisor := Real.log_nonneg (by norm_num [decayDivisor])
  positivity

/-- The exact solution of the shifted logarithmic recurrence. -/
lemma neg_log_scale {c₀ : ℝ} (hc : 0 < c₀) (i : ℕ) :
    -Real.log (scale c₀ i) = (100 : ℝ) ^ i *
      (-Real.log c₀ + Real.log decayDivisor / 99) - Real.log decayDivisor / 99 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hne : scale c₀ i ^ (100 : ℕ) ≠ 0 := pow_ne_zero _ (scale_pos hc i).ne'
    rw [scale_succ, nextScale, Real.log_div hne (by norm_num [decayDivisor]),
      Real.log_pow, pow_succ]
    push_cast
    linarith only [ih]

/-- The polynomial factor in the order bound. -/
noncomputable def orderFactor (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2

/-- The initial density, so `initialScale j q * q = 2^j / 4` for `q > 0`. -/
noncomputable def initialScale (j : ℕ) (q : ℝ) : ℝ := (2 : ℝ) ^ j / (4 * q)

lemma initialScale_pos (j : ℕ) {q : ℝ} (hq : 0 < q) : 0 < initialScale j q := by
  unfold initialScale
  positivity

lemma initialScale_mul (j : ℕ) {q : ℝ} (hq : 0 < q) :
    initialScale j q * q = (2 : ℝ) ^ j / 4 := by
  unfold initialScale
  field_simp

lemma initialScale_le_quarter {j : ℕ} {q : ℝ} (hq : (2 : ℝ) ^ j ≤ q) :
    initialScale j q ≤ 1 / 4 := by
  have hq0 : 0 < q := (by positivity : 0 < (2 : ℝ) ^ j).trans_le hq
  unfold initialScale
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hq]

/-- A bound for `-log cᵢ₊₁`, uniform over the admissible orders and stopping indices. -/
noncomputable def logBound (j : ℕ) : ℝ :=
  100 * (Real.sqrt 6 * orderFactor j) ^ (1 / 20 : ℝ) *
    (Real.log (12 * orderFactor j ^ 2) + Real.log decayDivisor / 99)

private lemma one_le_orderFactor (j : ℕ) : 1 ≤ orderFactor j := by
  unfold orderFactor
  exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) j])

private lemma pow_le_root_of_growth {i : ℕ} {z : ℝ}
    (h : (growthFactor : ℝ) ^ i ≤ z) : (100 : ℝ) ^ i ≤ z ^ (1 / 20 : ℝ) := by
  have he : ((100 : ℝ) ^ i) ^ (20 : ℕ) = (growthFactor : ℝ) ^ i := by
    rw [growthFactor, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm i]
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ ((100 : ℝ) ^ i) ^ (20 : ℕ))
    (he.trans_le h) (by norm_num : 0 ≤ (1 / 20 : ℝ))
  rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by decide : (20 : ℕ) ≠ 0)] at hr
  simpa only [show ((20 : ℕ) : ℝ)⁻¹ = (1 / 20 : ℝ) by norm_num] using hr

lemma neg_log_scale_succ_le_logBound {j i : ℕ} {q : ℝ} (hq : 0 < q)
    (hu : q ≤ 3 * (2 : ℝ) ^ j * orderFactor j ^ 2)
    (hi : (growthFactor : ℝ) ^ i ≤ Real.sqrt 6 * orderFactor j) :
    -Real.log (scale (initialScale j q) (i + 1)) ≤ logBound j := by
  let f := orderFactor j
  let d : ℝ := 2 ^ j
  let c₀ := initialScale j q
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c₀ := initialScale_pos _ hq
  have hf : 1 ≤ f := one_le_orderFactor j
  have hff : 1 ≤ f ^ (2 : ℕ) := one_le_pow₀ hf
  have hbase : (12 * f ^ 2)⁻¹ ≤ c₀ := by
    change (12 * f ^ 2)⁻¹ ≤ d / (4 * q)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hu]
  have hlog : -Real.log c₀ ≤ Real.log (12 * f ^ 2) := by
    have hm := Real.log_le_log (by positivity : 0 < (12 * f ^ 2)⁻¹) hbase
    rw [Real.log_inv] at hm
    linarith only [hm]
  have hlog0 : 0 ≤ Real.log (12 * f ^ 2) := Real.log_nonneg (by linarith only [hff])
  have hp := pow_le_root_of_growth hi
  change -Real.log (scale c₀ (i + 1)) ≤ _
  rw [neg_log_scale hc, pow_succ]
  change (100 : ℝ) ^ i * 100 * (-Real.log c₀ + logOffset) - logOffset ≤
    100 * (Real.sqrt 6 * f) ^ (1 / 20 : ℝ) * (Real.log (12 * f ^ 2) + logOffset)
  calc
    _ ≤ (100 : ℝ) ^ i * 100 * (Real.log (12 * f ^ 2) + logOffset) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hlog logOffset)
        (by positivity : 0 ≤ (100 : ℝ) ^ i * 100)
      linarith only [h, logOffset_nonneg]
    _ ≤ _ := by
      rw [mul_comm ((100 : ℝ) ^ i) 100]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
        (add_nonneg hlog0 logOffset_nonneg)

lemma logBound_le_sqrt (j : ℕ) :
    logBound j ≤ 300 * (Real.log 12 + 16 + Real.log decayDivisor / 99) *
      Real.sqrt ((j : ℝ) + 1) := by
  let x : ℝ := (j : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsix : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : (Real.sqrt 6 * x ^ (2 : ℕ)) ^ (1 / 20 : ℝ) ≤ 3 * x ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (3 * x ^ (2 : ℕ)) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hsix (by positivity))
          (by norm_num)
      _ = (3 : ℝ) ^ (1 / 20 : ℝ) * x ^ (1 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast_mul hx0.le 2, show (2 : ℕ) * (1 / 20 : ℝ) = 1 / 10 by norm_num]
      _ ≤ _ := by
        have h3 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h3
        exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
          (by positivity) (by norm_num)
  have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have h16 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_le_rpow_div hx0.le (show 0 < (1 / 4 : ℝ) by norm_num)
  have hlog : Real.log (12 * (x ^ (2 : ℕ)) ^ (2 : ℕ)) + logOffset ≤
      (Real.log 12 + 16 + logOffset) * x ^ (1 / 4 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left h16 (add_nonneg h12 logOffset_nonneg)
    norm_num at hl ⊢
    linarith only [hl, hmul]
  change 100 * (Real.sqrt 6 * x ^ (2 : ℕ)) ^ (1 / 20 : ℝ) *
      (Real.log (12 * (x ^ (2 : ℕ)) ^ (2 : ℕ)) + logOffset) ≤ _
  have hlog0 : 0 ≤ Real.log (12 * (x ^ (2 : ℕ)) ^ (2 : ℕ)) + logOffset := by
    have h1 : 1 ≤ (x ^ (2 : ℕ)) ^ (2 : ℕ) := one_le_pow₀ (one_le_pow₀ hx)
    exact add_nonneg (Real.log_nonneg (by linarith only [h1])) logOffset_nonneg
  calc
    _ ≤ (100 * (3 * x ^ (1 / 4 : ℝ))) *
        ((Real.log 12 + 16 + logOffset) * x ^ (1 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hlog hlog0 (by positivity)
    _ = _ := by
      change _ = 300 * (Real.log 12 + 16 + logOffset) * Real.sqrt x
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hx0]
      ring

/-- The uniform log bound is sublinear in the dyadic index, in eventual-inequality form. -/
lemma exists_eventual_logBound_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ j ≥ J, logBound j ≤ δ * j := by
  let A : ℝ := 300 * (Real.log 12 + 16 + logOffset)
  obtain ⟨J, hJ⟩ := exists_nat_gt ((2 * A / δ) ^ 2)
  refine ⟨max J 1, fun j hj ↦ ?_⟩
  have hjJ : (J : ℝ) ≤ j := by exact_mod_cast (le_max_left J 1).trans hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_right J 1).trans hj
  have hsq : (2 * A / δ) ^ 2 ≤ (j : ℝ) + 1 := by linarith only [hJ, hjJ]
  have hs : 2 * A / δ ≤ Real.sqrt ((j : ℝ) + 1) := by
    exact Real.le_sqrt_of_sq_le hsq
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hs)
    (Real.sqrt_nonneg ((j : ℝ) + 1))
  calc
    logBound j ≤ A * Real.sqrt ((j : ℝ) + 1) := logBound_le_sqrt j
    _ ≤ (δ / 2) * ((j : ℝ) + 1) := by
      rw [show Real.sqrt ((j : ℝ) + 1) * δ * Real.sqrt ((j : ℝ) + 1) =
          δ * ((j : ℝ) + 1) by
        rw [mul_right_comm, Real.mul_self_sqrt (by positivity), mul_comm]] at hmul
      linarith only [hmul]
    _ ≤ δ * j := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hj1)]

/-- The uniform bound for the logarithmic loss is little-o of the dyadic index. -/
theorem logBound_isLittleO : Asymptotics.IsLittleO Filter.atTop logBound (fun j : ℕ ↦ (j : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro δ hδ
  obtain ⟨J, hJ⟩ := exists_eventual_logBound_le hδ
  apply Filter.eventually_atTop.mpr
  refine ⟨J, fun j hj ↦ ?_⟩
  have hf : 1 ≤ orderFactor j ^ (2 : ℕ) := one_le_pow₀ (one_le_orderFactor j)
  have hlog : 0 ≤ Real.log (12 * orderFactor j ^ 2) := Real.log_nonneg (by linarith only [hf])
  have hnonneg : 0 ≤ logBound j := by
    change 0 ≤ 100 * (Real.sqrt 6 * orderFactor j) ^ (1 / 20 : ℝ) *
      (Real.log (12 * orderFactor j ^ 2) + logOffset)
    have hf0 : 0 ≤ orderFactor j := zero_le_one.trans (one_le_orderFactor j)
    exact mul_nonneg (by positivity) (add_nonneg hlog logOffset_nonneg)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    using hJ j hj

/-- The next scale at any admissible stopping index is eventually at least `q^(-ε)`. -/
theorem exists_eventual_scale_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ {i : ℕ} {q : ℝ},
      (2 : ℝ) ^ j ≤ q → q ≤ 3 * (2 : ℝ) ^ j * orderFactor j ^ 2 →
      (growthFactor : ℝ) ^ i ≤ Real.sqrt 6 * orderFactor j →
      q ^ (-ε) ≤ scale (initialScale j q) (i + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨J, hJ⟩ := exists_eventual_logBound_le (mul_pos hε hl2)
  refine ⟨J, fun j hj i q hq hqu hi ↦ ?_⟩
  have hq0 : 0 < q := (by positivity : 0 < (2 : ℝ) ^ j).trans_le hq
  have hlq := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j) hq
  rw [Real.log_pow] at hlq
  have hlog := (neg_log_scale_succ_le_logBound hq0 hqu hi).trans ((hJ j hj).trans
    (show ε * Real.log 2 * j ≤ ε * Real.log q by
      simpa only [mul_comm (Real.log 2), mul_assoc] using mul_le_mul_of_nonneg_left hlq hε.le))
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hq0 _) (scale_pos (initialScale_pos j hq0) _)).mp
  rw [Real.log_rpow hq0]
  linarith only [hlog]

end Erdos184.CoreThreshold
