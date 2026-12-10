import Submission.StarWindowCoreExceptions

/-!
# Preparation scales and the abstract positive retuning

Only `u` is retuned, with planned value `1/100`; all old geometry scales remain
unchanged. The cut ledger is proved with abstract positive `u`. The sole
large-scale mass gate is left as an explicit numeric hypothesis for the cutoff
owner, not replaced by an existence axiom.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

/-- `η = 1/200`. -/
def coreEta : ℝ := 1 / 200
/-- The new planned retuning, rather than the obsolete `1/10`. -/
def plannedRetuning : ℝ := 1 / 100
/-- Helper minimum `d₀ = h^.995`. -/
def coreScale (h : ℝ) : ℝ := h ^ (199 / 200 : ℝ)
/-- Good-anchor external tolerance `t = h^.9975`. -/
def trimScale (h : ℝ) : ℝ := h ^ (399 / 400 : ℝ)
/-- All-label exceptional-rank threshold `q₀ = h^.99875`. -/
def exceptionScale (h : ℝ) : ℝ := h ^ (799 / 800 : ℝ)
/-- `F = 1 + ceil(log₂ N)`; natural ceiling agrees with ordinary ceiling for `N ≥ 1`. -/
def coreLogFactor (N : ℕ) : ℝ := 1 + (⌈Real.logb 2 N⌉₊ : ℝ)
/-- Cut threshold with the retuning kept abstract. -/
def coreCutThreshold (h u : ℝ) (N : ℕ) : ℝ :=
  coreScale h * h ^ (-u) / (64 * coreLogFactor N)
/-- The proved absolute Rayleigh gap. -/
def coreGap (h u : ℝ) (N : ℕ) : ℝ := coreCutThreshold h u N ^ 2 / (2 * (N : ℝ))

lemma plannedRetuning_pos : 0 < plannedRetuning := by norm_num [plannedRetuning]
lemma coreScale_pos {h : ℝ} (hh : 0 < h) : 0 < coreScale h := Real.rpow_pos_of_pos hh _
lemma trimScale_pos {h : ℝ} (hh : 0 < h) : 0 < trimScale h := Real.rpow_pos_of_pos hh _
lemma exceptionScale_pos {h : ℝ} (hh : 0 < h) : 0 < exceptionScale h := Real.rpow_pos_of_pos hh _
lemma coreLogFactor_pos (N : ℕ) : 0 < coreLogFactor N := by unfold coreLogFactor; positivity

lemma log_le_coreLogFactor (N : ℕ) : (Nat.log 2 N : ℝ) ≤ coreLogFactor N := by
  have hl : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have hc := Nat.le_ceil (Real.logb 2 (N : ℝ))
  unfold coreLogFactor
  linarith

lemma coreCutThreshold_pos {h : ℝ} (hh : 0 < h) (u : ℝ) (N : ℕ) :
    0 < coreCutThreshold h u N := by
  unfold coreCutThreshold
  exact div_pos (mul_pos (coreScale_pos hh) (Real.rpow_pos_of_pos hh _))
    (mul_pos (by norm_num) (coreLogFactor_pos N))

lemma coreCutThreshold_budget (h u : ℝ) (N : ℕ) :
    coreCutThreshold h u N * coreLogFactor N * (N : ℝ) =
      (N : ℝ) * coreScale h * h ^ (-u) / 64 := by
  have hF := ne_of_gt (coreLogFactor_pos N)
  unfold coreCutThreshold
  field_simp

/-- The cut budget is still smaller than `N*d₀` for every positive retuning `u`. -/
lemma coreCutThreshold_budget_lt {h u : ℝ} (hh : 1 ≤ h) (hu : 0 < u)
    {N : ℕ} (hN : 0 < N) :
    coreCutThreshold h u N * coreLogFactor N * (N : ℝ) < (N : ℝ) * coreScale h := by
  rw [coreCutThreshold_budget]
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr hu.le)
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hh
  have hd := coreScale_pos hh0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod : 0 < (N : ℝ) * coreScale h := mul_pos hN' hd
  have hm := mul_le_mul_of_nonneg_left hp hprod.le
  nlinarith

lemma coreScale_div_h {h : ℝ} (hh : 0 < h) : coreScale h / h = h ^ (-1 / 200 : ℝ) := by
  calc
    coreScale h / h = h ^ (199 / 200 : ℝ) / h ^ (1 : ℝ) := by rw [Real.rpow_one]; rfl
    _ = _ := by rw [← Real.rpow_sub hh]; norm_num

lemma coreScale_div_trimScale {h : ℝ} (hh : 0 < h) :
    coreScale h / trimScale h = h ^ (-1 / 400 : ℝ) := by
  unfold coreScale trimScale
  rw [← Real.rpow_sub hh]
  norm_num

lemma trimScale_div_h {h : ℝ} (hh : 0 < h) : trimScale h / h = h ^ (-1 / 400 : ℝ) := by
  calc
    trimScale h / h = h ^ (399 / 400 : ℝ) / h ^ (1 : ℝ) := by rw [Real.rpow_one]; rfl
    _ = _ := by rw [← Real.rpow_sub hh]; norm_num

lemma coreScale_div_exceptionScale {h : ℝ} (hh : 0 < h) :
    coreScale h / exceptionScale h = h ^ (-3 / 800 : ℝ) := by
  unfold coreScale exceptionScale
  rw [← Real.rpow_sub hh]
  norm_num

lemma trimScale_le_exceptionScale {h : ℝ} (hh : 1 ≤ h) : trimScale h ≤ exceptionScale h :=
  Real.rpow_le_rpow_of_exponent_le hh (by norm_num)

/-- The audit's mass gate, with `β = 1/4` and the unchanged `η`. -/
def CoreMassGate (h : ℝ) : Prop :=
  4 * h ^ (-1 / 200 : ℝ) + 4 * h ^ (-1 / 400 : ℝ) ≤ (1 / 32 : ℝ)

lemma CoreMassGate.ratios {h : ℝ} (hm : CoreMassGate h) (hh : 0 < h) :
    4 * coreScale h / h + 4 * coreScale h / trimScale h ≤ (1 / 32 : ℝ) := by
  rw [mul_div_assoc, mul_div_assoc, coreScale_div_h hh, coreScale_div_trimScale hh]
  exact hm

lemma CoreMassGate.trim_le_half {h : ℝ} (hm : CoreMassGate h) (hh : 0 < h) :
    trimScale h ≤ h / 2 := by
  have hp : 0 ≤ h ^ (-1 / 200 : ℝ) := (Real.rpow_pos_of_pos hh _).le
  have hr : trimScale h / h ≤ 1 / 2 := by
    rw [trimScale_div_h hh]
    dsimp [CoreMassGate] at hm
    linarith
  have hmul := (div_le_iff₀ hh).mp hr
  linarith

end StarWindow
