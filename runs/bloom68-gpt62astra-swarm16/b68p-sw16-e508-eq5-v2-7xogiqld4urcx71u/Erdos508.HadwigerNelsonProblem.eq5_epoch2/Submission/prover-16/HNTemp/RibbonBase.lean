import Mathlib
import Submission.P2Analytic.Sample

/-! Local charts for oriented rhombi with prescribed endpoint oscillations. -/
noncomputable section
open Complex Real Filter Set
open scoped Topology ContDiff
namespace HNRibbon

def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]
@[simp] theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := by simp [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
@[simp] theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := by simp [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
@[simp] theorem cis_add (u v : ℝ) : cis (u+v) = cis u * cis v := by
  simp [cis, add_mul, Complex.exp_add]
@[simp] theorem cis_sub (u v : ℝ) : cis (u-v) = cis u * cis (-v) := by rw [sub_eq_add_neg, cis_add]
@[fun_prop] theorem smooth_cis {n : WithTop ℕ∞} : ContDiff ℝ n cis := by
  unfold cis
  change ContDiff ℝ n fun t : ℝ => Complex.exp (Complex.ofRealCLM t * I)
  fun_prop

theorem derivative_cis (t : ℝ) : HasDerivAt cis (Complex.I * cis t) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) t :=
    Complex.ofRealCLM.hasDerivAt.mul_const _
  unfold cis
  simpa [mul_comm] using h.cexp

abbrev Vars := ℝ × ℝ × ℝ

def arc (β S t : ℝ) : ℂ := cis (β + t) + cis (-β + S)

def sixty (β : ℝ) : Prop := β = Real.pi / 3 ∨ β = -(Real.pi / 3)

lemma sin_ne_of_sixty {β : ℝ} (h : sixty β) : Real.sin β ≠ 0 := by
  rcases h with rfl|rfl <;> simp [Real.sin_pi_div_three]

lemma root_sum {β : ℝ} (h : sixty β) (t : ℝ) : cis (β+t) + cis (-β+t) = cis t := by
  simp only [cis_add, ← add_mul]
  suffices cis β + cis (-β) = 1 by simp [this]
  apply Complex.ext
  · rcases h with rfl|rfl <;> simp [Real.cos_pi_div_three] <;> norm_num
  · simp

@[simp] lemma arc_zero {β : ℝ} (h : sixty β) : arc β 0 0 = 1 := by
  simpa only [arc, cis_zero] using root_sum h 0

/-- A point on some equilateral unit triangle internal to the domain. -/
def TriLocus (E : Set ℂ) : Set ℂ := {z | z ∈ E ∧ ∃ y ∈ E, ∃ W ∈ E,
  ‖y-z‖=1 ∧ ‖W-z‖=1 ∧ ‖W-y‖=1}

/-- The entire curve is uniformly approachable, on compact subintervals, by curves in B. -/
def ArcsNear (B : Set ℂ) (lo hi : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∀ u v : ℝ, lo < u → u ≤ v → v < hi → ∀ ε > (0:ℝ), ∃ z : ℝ → ℂ,
    ContinuousOn z (Icc u v) ∧ ∀ t ∈ Icc u v, z t ∈ B ∧ dist (z t) (Z t) < ε

end HNRibbon
