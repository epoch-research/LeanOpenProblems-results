import Submission.StarWindowCutoff
import Submission.StarWindowReservoirNumbers
import Submission.StarWindowSweepSource

/-!
# Cutoff-to-assembly numerical adapters

All gates are received from the Cutoff owner's proved `Gates` output. The
reservoir adapter includes the NEW xi/4 polynomial matrix gate; it cannot be
constructed from the obsolete logarithmic inequality alone. The global count
still uses q*r, while Q occurs only in the complete local compensator bill.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
open StarWindowCutoff StarWindowMask
variable {D : ScaleData} (h : Gates D)
include h

/-- The exact NEW reservoir gate, passed unchanged to the actual-current
reservoir construction. No logarithmic-only local existence oracle remains. -/
theorem reservoirGates : StarWindowReservoir.Gates D.N D.g where
  order_pos := by linarith [h.order_window.1, h.h_two]
  logarithmic := h.reservoir_log
  matrix := h.reservoir_matrix

lemma reservoir_polynomial_gate :
    512 * (D.N : ℝ) * StarWindowMask.Psi D.N (6 * (2 ^ 14 : ℝ) / D.g)
      (StarWindowPuncture.reservoirXi / 4) < 1 / 16 := h.reservoir_matrix

lemma complete_palette_slots : D.Q ≤ 17 * D.N := by
  have hq := h.q_le_order
  unfold ScaleData.Q
  omega

/-- Supported HP chain count is converted before bridge draws, not selected
by conditioning the HP law on an unusually favorable count. -/
theorem hp_cap_to_kStar {k u : ℕ} {d : ℝ} (horder : u ≤ D.N) (hdegree : D.dStar ≤ d)
    (hcap : (k : ℝ) ≤ (256 / 15 : ℝ) * u / d) : k ≤ D.kStar := by
  have hd0 := h.d0_pos
  have hd : 0 < d := h.dStar_pos.trans_le hdegree
  have h1 : (256 / 15 : ℝ) * (u : ℝ) / d ≤ (256 / 15 : ℝ) * D.N / D.dStar := by
    apply div_le_div₀ (by positivity) _ h.dStar_pos hdegree
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast horder) (by norm_num)
  have h2 : (256 / 15 : ℝ) * (D.N : ℝ) / D.dStar ≤ 64 * D.N / D.d0 := by
    rw [ScaleData.dStar]
    have hn : (0 : ℝ) ≤ D.N := by positivity
    apply (div_le_div_iff₀ (by positivity : 0 < D.d0 / 2) h.d0_pos).mpr
    nlinarith [mul_nonneg hn h.d0_pos.le]
  have hceil : 64 * (D.N : ℝ) / D.d0 ≤ (D.kStar : ℝ) := Nat.le_ceil _
  exact_mod_cast hcap.trans (h1.trans (h2.trans hceil))

/-- One supported bridge bill, with the audited kStar cap already applied. -/
def bridgeBulk (D : ScaleData) : ℝ := 512 * (D.ell : ℝ) * D.kStar / D.dStar ^ 2

omit h in
lemma bridgeBulk_nonneg : 0 ≤ bridgeBulk D := by unfold bridgeBulk; positivity

/-- The whole private-plus-shared palette is charged only once. -/
theorem complete_compensator_small {n : ℕ} (hn : n ≤ D.Q) :
    320 * StarWindowCutoff.p + n * bridgeBulk D < (1 / (2 ^ 14) : ℝ) := by
  have hb : (n : ℝ) * bridgeBulk D ≤ 1 / (2 ^ 15 : ℝ) := by
    calc
      (n : ℝ) * bridgeBulk D ≤ D.Q * bridgeBulk D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) bridgeBulk_nonneg
      _ = 512 * (D.ell : ℝ) * D.Q * D.kStar / D.dStar ^ 2 := by unfold bridgeBulk; ring
      _ ≤ _ := h.bulk_compensator
  norm_num [StarWindowCutoff.p] at hb ⊢
  linarith

/-- M6 for any actual host dimension ≤N and at most Q whole colors, from the
Cutoff owner's exact 17N whole-PSD polynomial budget. -/
theorem host_polynomial_gate {dim n : ℕ} (hdim : dim ≤ D.N) (hn : n ≤ D.Q) :
    (dim : ℝ) * StarWindowMask.Psi n (2 / D.g) (1 / 16) < 1 / 16 := by
  have hn' : (n : ℝ) ≤ 17 * (D.N : ℝ) := by exact_mod_cast hn.trans (complete_palette_slots h)
  have hp := StarWindowMask.Psi_mono_A (Nat.cast_nonneg n) hn'
    (R := 2 / D.g) (tau := 1 / 16)
  have he : (dim : ℝ) * StarWindowMask.Psi n (2 / D.g) (1 / 16) ≤ D.H6 := by
    apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim : (dim : ℝ) ≤ D.N)
      (StarWindowMask.Psi_nonneg (Nat.cast_nonneg n)))
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  exact he.trans_lt h.host_matrix

omit h in
lemma reference_window_risk {gamma : ℝ} (hgamma : D.lambdaStar ≤ gamma) : 2 * D.g ≤ gamma := by
  unfold ScaleData.g ScaleData.lambdaStar at *
  linarith
end StarWindowLocal
