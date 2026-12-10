import Submission.HNWork.Dual
import Submission.HNWork.GaussianTower

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower

abbrev Y := X B
abbrev Y0 := X B0

def incl : B0 →+ B := (Subring.inclusion B0_le_B).toAddMonoidHom

def P : Y →+ Y0 := precomp incl
@[fun_prop] theorem continuous_P : Continuous P := continuous_precomp _

def V : Y →+ Y := precomp vAut.toAddMonoidHom
def W : Y →+ Y := precomp wAut.toAddMonoidHom
@[fun_prop] theorem continuous_V : Continuous V := continuous_precomp _
@[fun_prop] theorem continuous_W : Continuous W := continuous_precomp _

def Invariant (μ : Measure Y) := MeasurePreserving V μ μ ∧ MeasurePreserving W μ μ

def Determined (μ : Measure Y) := ∃ f : Y0 → Y, Measurable f ∧ ∀ᵐ x ∂μ, f (P x) = x

def unitI : B := ⟨Complex.I,(B_le_iff B).mp le_rfl |>.1⟩
def unitV : B := ⟨v,v_mem_B⟩

def chart (j : ℕ) (x : Y) : T × T := (x.val (unitV^j), x.val (unitI*unitV^j))
@[fun_prop] theorem continuous_chart (j : ℕ) : Continuous (chart j) :=
  (continuous_eval _).prodMk (continuous_eval _)

/-- Closed tubes of length n (including epoch zero). -/
def tube (n : ℕ) (r : ℝ) (path : ℕ → T × T) : Set Y :=
  {x | ∀ j ≤ n, dist (chart j x) (path j) ≤ r}

theorem isClosed_tube (n : ℕ) (r : ℝ) (path : ℕ → T × T) : IsClosed (tube n r path) := by
  change IsClosed {x : Y | ∀ j : ℕ, ∀ _ : j ≤ n, dist (chart j x) (path j) ≤ r}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le ((continuous_chart j).dist continuous_const) continuous_const

/-- The only exponential constant needed downstream: two marginal covers still give <5^n. -/
def Small (μ : Measure Y) := ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε →
  ∀ᶠ n : ℕ in Filter.atTop, ∃ S : Finset (ℕ → T × T), S.card ≤ 2^n ∧
    μ (⋃ s ∈ S, tube n r s)ᶜ < ε

end HNWork.GD
