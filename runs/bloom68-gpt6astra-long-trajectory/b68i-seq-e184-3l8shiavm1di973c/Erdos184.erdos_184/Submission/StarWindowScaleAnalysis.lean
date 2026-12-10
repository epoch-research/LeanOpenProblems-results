import Submission.StarWindowScaleData

/-!
# Uniform logarithmic-power bounds, with constants proved rather than assumed

`UniformBound f a k` means one fixed finite positive constant bounds `f` by
`C (log h)^k h^a`, simultaneously for EVERY admissible natural order at every
sufficiently large real scale. This file proves the elementary bound calculus
and its all-real limiting theorem. Subsequent files construct all bounds from
the actual scale definitions; none is an input to the public cutoff theorem.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Asymptotics Topology
noncomputable section
namespace StarWindowCutoff

/-- Uniform eventuality over the entire admissible order window. -/
def UniformEventually (P : ScaleData → Prop) : Prop :=
  ∀ᶠ h : ℝ in atTop, ∀ N : ℕ, Admissible N h → P (scaleData N h)

/-- A logarithmic-power monomial in the original real scale. -/
def monomial (a : ℝ) (k : ℕ) (h : ℝ) : ℝ := Real.log h ^ k * h ^ a

/-- A genuinely uniform bound with a once-fixed, positive, finite real constant. -/
def UniformBound (f : ScaleData → ℝ) (a : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ UniformEventually (fun D => |f D| ≤ C * monomial a k D.h)

lemma eventually_log_one : ∀ᶠ h : ℝ in atTop, 1 ≤ Real.log h :=
  Real.tendsto_log_atTop.eventually_ge_atTop 1

lemma monomial_nonneg {h : ℝ} (hh : 1 ≤ h) (a : ℝ) (k : ℕ) :
    0 ≤ monomial a k h := by
  unfold monomial
  exact mul_nonneg (pow_nonneg (Real.log_nonneg hh) _) (Real.rpow_nonneg (by linarith) _)

lemma monomial_mul {h : ℝ} (hh : 0 < h) (a b : ℝ) (k l : ℕ) :
    monomial a k h * monomial b l h = monomial (a + b) (k + l) h := by
  unfold monomial
  rw [pow_add, Real.rpow_add hh]
  ring

lemma monomial_mono {h a b : ℝ} {k l : ℕ} (hh : 1 ≤ h)
    (hlog : 1 ≤ Real.log h) (hab : a ≤ b) (hkl : k ≤ l) :
    monomial a k h ≤ monomial b l h := by
  unfold monomial
  exact mul_le_mul (pow_le_pow_right₀ hlog hkl)
    (Real.rpow_le_rpow_of_exponent_le hh hab)
    (Real.rpow_nonneg (by linarith) _) (by positivity)

/-- The only analytic limit used in discharging all the gates. -/
theorem monomial_tendsto_zero (a : ℝ) (k : ℕ) (ha : a < 0) :
    Tendsto (monomial a k) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (neg_pos.mpr ha)).tendsto_div_nhds_zero
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  simp only [monomial, Real.rpow_natCast, Real.rpow_neg hh.le, div_inv_eq_mul]

namespace UniformBound

lemma congr {f g : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (hfg : ∀ D, f D = g D) : UniformBound g a k := by
  simpa only [show f = g from funext hfg] using hf

lemma mono {f g : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hg : UniformBound g a k) (hfg : UniformEventually (fun D => |f D| ≤ |g D|)) :
    UniformBound f a k := by
  obtain ⟨C, hC, hg⟩ := hg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg, hfg] with h hg hfg
  exact fun N hN => (hfg N hN).trans (hg N hN)

lemma congr_eventually {f g : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (hfg : UniformEventually (fun D => f D = g D)) :
    UniformBound g a k := by
  apply hf.mono
  filter_upwards [hfg] with h he N hN
  rw [he N hN]

lemma const (c : ℝ) : UniformBound (fun _ => c) 0 0 := by
  refine ⟨|c| + 1, by positivity, ?_⟩
  exact Filter.Eventually.of_forall (fun h N hN => by simp [monomial, scaleData])

lemma rpow (a : ℝ) : UniformBound (fun D => D.h ^ a) a 0 := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hN
  simp [scaleData, monomial, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ h) a)]

lemma log : UniformBound (fun D => Real.log D.h) 0 1 := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh N hN
  simp [scaleData, monomial, abs_of_nonneg (Real.log_nonneg hh)]

lemma weaken {f : ScaleData → ℝ} {a b : ℝ} {k l : ℕ}
    (hf : UniformBound f a k) (hab : a ≤ b) (hkl : k ≤ l) : UniformBound f b l := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (1 : ℝ), eventually_log_one] with h hf hh hl N hN
  exact (hf N hN).trans (mul_le_mul_of_nonneg_left (monomial_mono hh hl hab hkl) hC.le)

lemma add {f g : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (hg : UniformBound g a k) :
    UniformBound (fun D => f D + g D) a k := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C + E, add_pos hC hE, ?_⟩
  filter_upwards [hf, hg] with h hf hg N hN
  exact (abs_add_le _ _).trans ((add_le_add (hf N hN) (hg N hN)).trans_eq (by ring))

lemma mul {f g : ScaleData → ℝ} {a b : ℝ} {k l : ℕ}
    (hf : UniformBound f a k) (hg : UniformBound g b l) :
    UniformBound (fun D => f D * g D) (a + b) (k + l) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨C * E, mul_pos hC hE, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℝ)] with h hf hg hh N hN
  rw [abs_mul]
  calc
    |f (scaleData N h)| * |g (scaleData N h)| ≤
        (C * monomial a k h) * (E * monomial b l h) :=
      mul_le_mul (hf N hN) (hg N hN) (abs_nonneg _) (by
        exact mul_nonneg hC.le (monomial_nonneg hh a k))
    _ = (C * E) * monomial (a + b) (k + l) h := by
      rw [← monomial_mul (by linarith : 0 < h)]
      ring

lemma smul {f : ScaleData → ℝ} {a : ℝ} {k : ℕ} (hf : UniformBound f a k) (c : ℝ) :
    UniformBound (fun D => c * f D) a k := by
  simpa only [zero_add] using (const c).mul hf

lemma mul_const {f : ScaleData → ℝ} {a : ℝ} {k : ℕ} (hf : UniformBound f a k) (c : ℝ) :
    UniformBound (fun D => f D * c) a k := by
  simpa only [mul_comm] using hf.smul c

lemma div_const {f : ScaleData → ℝ} {a : ℝ} {k : ℕ} (hf : UniformBound f a k) (c : ℝ) :
    UniformBound (fun D => f D / c) a k := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

lemma pow {f : ScaleData → ℝ} {a : ℝ} {k : ℕ} (hf : UniformBound f a k) (n : ℕ) :
    UniformBound (fun D => f D ^ n) (a * n) (k * n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Nat.mul_add,
      Nat.mul_one] using ih.mul hf

lemma abs {f : ScaleData → ℝ} {a : ℝ} {k : ℕ} (hf : UniformBound f a k) :
    UniformBound (fun D => |f D|) a k := by
  apply hf.mono
  exact Filter.Eventually.of_forall (fun h N hN => by simp)

/-- Explicit additive `+1` slack for every natural ceiling. -/
lemma ceil {f : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (ha : 0 ≤ a) :
    UniformBound (fun D => (⌈f D⌉₊ : ℝ)) a k := by
  apply (hf.abs.add ((const 1).weaken ha (Nat.zero_le _))).mono
  exact Filter.Eventually.of_forall (fun h N hN => by
    dsimp only
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : 0 ≤ |f (scaleData N h)| + 1)]
    have hc : (⌈f (scaleData N h)⌉₊ : ℝ) ≤ (⌈|f (scaleData N h)|⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_mono (le_abs_self (f (scaleData N h)))
    exact hc.trans (Nat.ceil_lt_add_one (abs_nonneg _)).le)

/-- An all-real, all-orders smallness conclusion, with no asymptotic hypothesis left. -/
theorem small {f : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (ha : a < 0) {eps : ℝ} (heps : 0 < eps) :
    UniformEventually (fun D => |f D| < eps) := by
  obtain ⟨C, hC, hf⟩ := hf
  have ht : Tendsto (fun h => C * monomial a k h) atTop (𝓝 0) := by
    simpa only [mul_zero] using (monomial_tendsto_zero a k ha).const_mul C
  filter_upwards [hf, ht.eventually_lt_const heps] with h hf hh N hN
  exact lt_of_le_of_lt (hf N hN) hh

lemma lt {f : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (ha : a < 0) {eps : ℝ} (heps : 0 < eps) :
    UniformEventually (fun D => f D < eps) := by
  filter_upwards [hf.small ha heps] with h hh N hN
  exact lt_of_le_of_lt (le_abs_self _) (hh N hN)

lemma le {f : ScaleData → ℝ} {a : ℝ} {k : ℕ}
    (hf : UniformBound f a k) (ha : a < 0) {eps : ℝ} (heps : 0 < eps) :
    UniformEventually (fun D => f D ≤ eps) := by
  filter_upwards [hf.lt ha heps] with h hh N hN
  exact (hh N hN).le

/-- Logs of polynomially bounded positive quantities are uniformly `O(log h)`.
The constant is explicitly constructed from the already proved bound. -/
lemma log_of_one_le {f : ScaleData → ℝ} {a : ℝ}
    (hf : UniformBound f a 0) (hone : UniformEventually (fun D => 1 ≤ f D)) :
    UniformBound (fun D => Real.log (f D)) 0 1 := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨|Real.log C| + |a| + 1, by positivity, ?_⟩
  filter_upwards [hf, hone, eventually_ge_atTop (1 : ℝ), eventually_log_one]
    with h hf hone hh hl N hN
  have hf1 := hone N hN
  have hf0 : 0 < f (scaleData N h) := by linarith
  have hb := hf N hN
  simp only [monomial, pow_zero, one_mul] at hb
  rw [abs_of_pos hf0] at hb
  have hlog := Real.log_le_log hf0 hb
  change Real.log (f (scaleData N h)) ≤ Real.log (C * h ^ a) at hlog
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith : 0 < h) a).ne',
    Real.log_rpow (by linarith : 0 < h)] at hlog
  have hC1 := mul_le_mul_of_nonneg_left hl (abs_nonneg (Real.log C))
  have ha1 := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : 0 ≤ Real.log h)
  have hcabs := le_abs_self (Real.log C)
  rw [abs_of_nonneg (Real.log_nonneg hf1)]
  simp only [monomial, pow_one, Real.rpow_zero, mul_one]
  apply hlog.trans
  change Real.log C + a * Real.log h ≤ (|Real.log C| + |a| + 1) * Real.log h
  nlinarith

end UniformBound
end StarWindowCutoff
