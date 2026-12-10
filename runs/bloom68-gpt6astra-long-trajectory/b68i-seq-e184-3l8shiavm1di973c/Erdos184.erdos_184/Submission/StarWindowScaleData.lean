import Submission.StarWindowCoreScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Coherent, retuned numerical data for the local star window

Only the original natural order and real degree scale are stored. All physical
constants, ceilings, and polynomial matrix budgets are derived, not supplied
as hypotheses. The numerical cutoff module has no graph or matrix arguments.
-/

set_option linter.unusedSectionVars false
noncomputable section

namespace StarWindowCutoff

/-- The original order window, including the simplicity lower bound. -/
def Admissible (N : ℕ) (h : ℝ) : Prop :=
  h + 1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ h ^ (1001 / 1000 : ℝ)

/-- Fixed sampling density. -/
def p : ℝ := 1 / 2 ^ 40
/-- The fixed eligible density; no uniformity as this tends to zero is claimed. -/
def beta : ℝ := 1 / 4
/-- The unchanged order-window exponent. -/
def kappa : ℝ := 1 / 1000

/-- The exact polynomial supplied by the complete matrix sixth-moment theorem. -/
def Psi (a R tau : ℝ) : ℝ := R ^ 6 * (40 * a ^ 3 + 60 * a ^ 2 + 4 * a) / tau ^ 6

/-- The exact 256-stage half-reservoir probability. -/
def reservoirXi : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 256)

/-- Coherent numerical data: the only free data are the original `N,h`. -/
structure ScaleData where
  N : ℕ
  h : ℝ

/-- Convenient constructor for the public `Gates` interface. -/
def scaleData (N : ℕ) (h : ℝ) : ScaleData := ⟨N, h⟩

namespace ScaleData

def d0 (D : ScaleData) : ℝ := StarWindow.coreScale D.h
def t (D : ScaleData) : ℝ := StarWindow.trimScale D.h
def q0 (D : ScaleData) : ℝ := StarWindow.exceptionScale D.h
def F (D : ScaleData) : ℝ := StarWindow.coreLogFactor D.N
def gamma (D : ScaleData) : ℝ := StarWindow.coreGap D.h StarWindow.plannedRetuning D.N
def dStar (D : ScaleData) : ℝ := D.d0 / 2
def lambdaStar (D : ScaleData) : ℝ := D.gamma / 2
def g (D : ScaleData) : ℝ := D.gamma / 4
def q (D : ScaleData) : ℕ := ⌈D.q0⌉₊
def Q (D : ScaleData) : ℕ := 16 * D.N + D.q
def s (D : ScaleData) : ℝ := 100 * Real.log (64 * (D.N : ℝ) * ((D.Q : ℝ) + 1))
def kStar (D : ScaleData) : ℕ := ⌈64 * (D.N : ℝ) / D.d0⌉₊
def mixArgument (D : ScaleData) : ℝ :=
  (2 ^ 16 : ℝ) * (D.N : ℝ) / D.g * Real.log (64 * (D.N : ℝ) ^ 2 / D.dStar)
def ell (D : ScaleData) : ℕ := 2 * ⌈D.mixArgument⌉₊ + 1
def Rsm (D : ScaleData) : ℝ := 1 / D.g + 8 / D.d0
def Bret (D : ScaleData) : ℝ := 16 * p * D.t + (D.t / 4) * D.s + D.s

/-- Initial puncture budget, with tolerance `p/2`. -/
def P6 (D : ScaleData) : ℝ := (D.N : ℝ) * Psi D.N (D.Rsm / 2) (p / 2)
/-- The actual private/shared dimension sums, not `Q*r*N`. -/
def C6 (D : ScaleData) : ℝ :=
  16 * (D.N : ℝ) ^ 2 * Psi D.N (4 * D.Rsm) (1 / 128) +
    (D.q : ℝ) * D.N * Psi (2 * (D.N : ℝ) ^ 2 / D.q) (4 * D.Rsm) (1 / 128)
/-- Both complementary halves and all 256 stages; tolerance is `xi/4`. -/
def R6 (D : ScaleData) : ℝ :=
  512 * (D.N : ℝ) * Psi D.N (6 * (2 ^ 14 : ℝ) / D.g) (reservoirXi / 4)
/-- The stopped whole-color experiment, with at most `17N` increments. -/
def H6 (D : ScaleData) : ℝ := (D.N : ℝ) * Psi (17 * D.N) (2 / D.g) (1 / 16)
/-- Numerical sufficient bounds, not a union over all future histories. -/
def B6 (D : ScaleData) : ℝ := D.P6 + D.C6 + D.R6 + D.H6

def scalarFailure (D : ScaleData) : ℝ :=
  (2 ^ 16 : ℝ) * D.N * ((D.Q : ℝ) + 1) * Real.exp (-D.s)
def selectedFailure (D : ScaleData) : ℝ := 2 * Real.exp (-p * D.N / 64)
def preprocessingFailure (D : ScaleData) : ℝ :=
  D.scalarFailure + D.selectedFailure + D.P6 + D.C6 + 97 / 1600

end ScaleData

/-- The eleven old gates and all new polynomial/probability gates.
This proposition is the OUTPUT of `exists_fixed_cutoff`, never its premise. -/
structure Gates (D : ScaleData) : Prop where
  h_two : 2 ≤ D.h
  order_window : Admissible D.N D.h
  d0_pos : 0 < D.d0
  t_pos : 0 < D.t
  q0_pos : 0 < D.q0
  gamma_pos : 0 < D.gamma
  dStar_pos : 0 < D.dStar
  lambdaStar_pos : 0 < D.lambdaStar
  g_pos : 0 < D.g
  s_pos : 0 < D.s
  q_pos : 0 < D.q
  kStar_pos : 0 < D.kStar
  ell_pos : 0 < D.ell
  q_le_order : D.q ≤ D.N
  gap_upper : D.gamma ≤ D.d0 / 8192
  local_gap : D.g ≤ min (D.lambdaStar / 2) (D.dStar / 2)
  mass : StarWindow.CoreMassGate D.h
  qr_bill : 2 * (D.q : ℝ) / D.h ≤ 1
  exception_bill : 8 * ((D.N : ℝ) / D.h) * D.h ^ (-3 / 800 : ℝ) ≤ 1
  selected_size : p * (D.N : ℝ) / 4 ≥ 100 * D.s
  source_diet : 2 * D.s / D.d0 + 8 * D.Bret / D.h ≤ p
  shared_palette : (D.t + D.Bret + D.s) / D.q ≤ 1 / (2 ^ 18 : ℝ)
  weighted_column : (D.N : ℝ) * D.Bret / ((D.q : ℝ) * D.h) ≤ 1 / (2 ^ 14 : ℝ)
  small_risk : D.Rsm * D.s ≤ 1 / (2 ^ 24 : ℝ)
  reservoir_log : (2 ^ 32 : ℝ) * Real.log (8192 * (D.N : ℝ)) ≤ D.g
  taboo : (D.kStar : ℝ) * ((D.ell : ℝ) + 1) ≤ D.g / (2 ^ 15 : ℝ)
  bulk_compensator : 512 * (D.ell : ℝ) * D.Q * D.kStar / D.dStar ^ 2 ≤ 1 / (2 ^ 15 : ℝ)
  matrix_budget : D.B6 < 1 / 16
  puncture_matrix : D.P6 < 1 / 16
  color_matrix : D.C6 < 1 / 16
  reservoir_matrix : D.R6 < 1 / 16
  host_matrix : D.H6 < 1 / 16
  matrix_preprocessing : D.P6 + D.C6 < 1 / 8
  scalar_probability : D.scalarFailure < 1 / 32
  selected_probability : D.selectedFailure < 1 / 32
  markov_probability : (97 / 1600 : ℝ) < 1 / 16
  preprocessing_probability : D.preprocessingFailure < 1 / 4
  positive_probability : 0 < 1 - D.preprocessingFailure

end StarWindowCutoff
