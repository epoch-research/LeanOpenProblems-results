import Submission.StarWindowPunctureParameters

/-!
# Local reservoir arithmetic, with the repaired sixth-moment gate

The only local certificate fields are numerical inequalities. The logarithmic
premise is not used as a substitute for the separate polynomial M6 gate.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReservoir
open StarWindowPuncture StarWindowMask

/-- Worst per-successful-stage degree and absolute-gap factor. -/
def retention : ℝ := 1 - 13 * reservoirXi

lemma retention_pos : 0 < retention := by
  dsimp [retention]
  linarith [reservoirXi_bounds.2]

lemma retention_le_one : retention ≤ 1 := by
  dsimp [retention]
  linarith [reservoirXi_pos]

/-- A slightly sharper rational bound makes the 256-stage arithmetic purely
rational. Its proof still uses the exact survival probability, not decimals. -/
lemma xi_lt_one_div_360 : reservoirXi < (1 / 360 : ℝ) := by
  by_contra hn
  have hle : 1 - reservoirXi ≤ (359 / 360 : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ reservoir_survival_pos.le hle 256
  rw [reservoir_survival_pow] at hpow
  norm_num at hpow

/-- The complete accumulated loss, proved from exact rational power bounds. -/
theorem retention_pow_256 : (1 / (2 ^ 14 : ℝ)) ≤ retention ^ 256 := by
  have hr : (347 / 360 : ℝ) ≤ retention := by
    dsimp [retention]
    linarith [xi_lt_one_div_360]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 347 / 360) hr 256
  have hrat : (1 / (2 ^ 14 : ℝ)) ≤ (347 / 360 : ℝ) ^ 256 := by norm_num
  exact hrat.trans hpow

lemma retention_pow_lower (n : ℕ) (hn : n ≤ 256) :
    (1 / (2 ^ 14 : ℝ)) ≤ retention ^ n := by
  have h := pow_le_one₀ (n := 256 - n) retention_pos.le retention_le_one
  have he : retention ^ 256 = retention ^ n * retention ^ (256 - n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hm := mul_le_mul_of_nonneg_left h (pow_nonneg retention_pos.le n)
  rw [← he, mul_one] at hm
  exact retention_pow_256.trans hm

/-- Exactly the two audited gates, plus an order bound meaningful for a nonempty bulk. -/
structure Gates (N g : ℝ) : Prop where
  order_pos : 1 ≤ N
  logarithmic : (2 ^ 32 : ℝ) * Real.log (8192 * N) ≤ g
  matrix : reservoirMatrixGate N g

def scalarScale (N : ℝ) : ℝ := Real.log (8192 * N)

def stageBudget (N g : ℝ) : ℝ :=
  N * Psi N (6 * (2 ^ 14 : ℝ) / g) (reservoirXi / 4) +
    N * Real.exp (-scalarScale N)

variable {N g : ℝ}

lemma Gates.N_pos (h : Gates N g) : 0 < N := by linarith [h.order_pos]
lemma Gates.scale_pos (h : Gates N g) : 0 < scalarScale N := by
  exact Real.log_pos (by nlinarith [h.order_pos])
lemma Gates.g_pos (h : Gates N g) : 0 < g := by
  have hs := h.scale_pos
  have hg := h.logarithmic
  change (2 ^ 32 : ℝ) * scalarScale N ≤ g at hg
  norm_num at hg
  linarith

lemma Gates.scalar_gate (h : Gates N g) :
    scalarScale N / (g / (2 ^ 14 : ℝ)) ≤ reservoirXi / 256 := by
  have hg := h.g_pos
  have hs := h.scale_pos
  have hh := h.logarithmic
  change (2 ^ 32 : ℝ) * scalarScale N ≤ g at hh
  apply (div_le_iff₀ (by positivity : 0 < g / (2 ^ 14 : ℝ))).2
  have hxi := reservoirXi_bounds.1
  have hm := mul_le_mul_of_nonneg_right hxi.le hg.le
  norm_num at hh ⊢
  nlinarith

lemma Gates.scalar_budget (h : Gates N g) :
    512 * N * Real.exp (-scalarScale N) = (1 / 16 : ℝ) := by
  have hN := h.N_pos
  rw [scalarScale, Real.exp_neg, Real.exp_log (by positivity : 0 < 8192 * N)]
  field_simp
  <;> ring

lemma Gates.stageBudget_nonneg (h : Gates N g) : 0 ≤ stageBudget N g := by
  have hN := h.N_pos
  unfold stageBudget
  exact add_nonneg (mul_nonneg h.N_pos.le (Psi_nonneg h.N_pos.le)) (by positivity)

lemma Gates.all_stage_budget (h : Gates N g) : 512 * stageBudget N g < 1 / 8 := by
  have hm := h.matrix
  unfold reservoirMatrixGate at hm
  have hs := h.scalar_budget
  unfold stageBudget
  linarith

/-- Both direct half-row tests, for at most 2N current rows, fit their old allowance. -/
lemma Gates.half_rows_budget (h : Gates N g) :
    4 * N * Real.exp (-g / 16) < 1 / 8 := by
  have hN := h.N_pos
  have hs := h.scale_pos
  have hg := h.logarithmic
  change (2 ^ 32 : ℝ) * scalarScale N ≤ g at hg
  have hex : Real.exp (-g / 16) ≤ Real.exp (-scalarScale N) := by
    apply Real.exp_le_exp.mpr
    norm_num at hg
    linarith
  have hm := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 4 * N)
  have hb := h.scalar_budget
  linarith

end StarWindowReservoir
