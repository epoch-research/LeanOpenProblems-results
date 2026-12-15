import Submission.Bound

/-! A parametrization of the unit circle with a turn of one sixth as unit. -/

open Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section
namespace HN

def turn (t : ℝ) : ℂ := Complex.exp (((t * (π/3) : ℝ) : ℂ) * Complex.I)

def rim (x : ℂ) (t : ℝ) := x + turn t

@[fun_prop] lemma continuous_turn : Continuous turn := by unfold turn; fun_prop

@[fun_prop] lemma continuous_rim (x : ℂ) : Continuous (rim x) :=
  continuous_const.add continuous_turn

@[simp] lemma turn_norm (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma turn_re (t : ℝ) : (turn t).re = Real.cos (t * (π/3)) := by
  rw [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

@[simp] lemma turn_im (t : ℝ) : (turn t).im = Real.sin (t * (π/3)) := by
  rw [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, add_mul, Complex.ofReal_add, Complex.exp_add]

lemma turn_neg (s : ℝ) : turn (-s) = conj (turn s) := by
  apply Complex.ext <;> simp

lemma turn_sub (s t : ℝ) : turn (s-t) = turn s * conj (turn t) := by
  rw [sub_eq_add_neg, turn_add, turn_neg]

lemma turn_three : turn 3 = -1 := by
  unfold turn
  rw [show 3 * (π/3) = π by ring]
  exact Complex.exp_pi_mul_I

@[simp] lemma turn_flip (t : ℝ) : turn (t+3) = -turn t := by
  rw [turn_add, turn_three, mul_neg_one]

lemma turn_periodic : Function.Periodic turn 6 := by
  intro t
  rw [show t + 6 = t + 3 + 3 by ring, turn_flip, turn_flip, neg_neg]

@[simp] lemma turn_six (t : ℝ) : turn (t+6) = turn t := turn_periodic t

lemma exists_turn {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, turn t = z := by
  refine ⟨z.arg / (π/3), ?_⟩
  unfold turn
  rw [div_mul_cancel₀ _ (by positivity : π/3 ≠ 0)]
  simpa [hz] using z.norm_mul_exp_arg_mul_I

lemma exists_rim {x y : ℂ} (h : dist y x = 1) : ∃ t, rim x t = y := by
  obtain ⟨t, ht⟩ := exists_turn (z := y - x) (by rwa [← dist_eq_norm])
  exact ⟨t, by simp [rim, ht]⟩

@[simp] lemma dist_rim (x : ℂ) (t : ℝ) : dist (rim x t) x = 1 := by
  simp [dist_eq_norm, rim]

@[simp] lemma dist_rim' (x : ℂ) (t : ℝ) : dist x (rim x t) = 1 := by
  rw [dist_comm, dist_rim]

@[simp] lemma rim_six (x : ℂ) (t : ℝ) : rim x (t+6) = rim x t := by simp [rim]

lemma dist_rim_sq (x : ℂ) (s t : ℝ) :
    dist (rim x s) (rim x t) ^ 2 = 2 - 2 * Real.cos ((s-t) * (π/3)) := by
  rw [rim, rim, dist_add_left, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    ← turn_sub, turn_re, turn_norm, turn_norm]
  ring

@[simp] lemma dist_rim_next (x : ℂ) (t : ℝ) : dist (rim x (t+1)) (rim x t) = 1 := by
  have h := dist_rim_sq x (t+1) t
  rw [add_sub_cancel_left, one_mul, Real.cos_pi_div_three] at h
  nlinarith [dist_nonneg (x := rim x (t+1)) (y := rim x t)]

lemma dist_rim_lt {x : ℂ} {s t : ℝ} (h : |s-t| < 1) : dist (rim x s) (rim x t) < 1 := by
  have k : Real.cos (π/3) < Real.cos ((s-t)*(π/3)) := by
    rw [← Real.cos_abs ((s-t)*(π/3)), abs_mul, abs_of_pos (by positivity : 0 < π/3)]
    apply Real.strictAntiOn_cos <;> (try constructor) <;> first | positivity | nlinarith [Real.pi_pos, abs_nonneg (s-t)]
  rw [Real.cos_pi_div_three] at k
  nlinarith [dist_rim_sq x s t]

lemma dist_rim_gt {x : ℂ} {s t : ℝ} (h : 1 < |s-t|) (h' : |s-t| ≤ 3) :
    1 < dist (rim x s) (rim x t) := by
  have k : Real.cos ((s-t)*(π/3)) < Real.cos (π/3) := by
    rw [← Real.cos_abs ((s-t)*(π/3)), abs_mul, abs_of_pos (by positivity : 0 < π/3)]
    apply Real.strictAntiOn_cos <;> (try constructor) <;> first | positivity | nlinarith [Real.pi_pos, abs_nonneg (s-t)]
  rw [Real.cos_pi_div_three] at k
  nlinarith [dist_rim_sq x s t, dist_nonneg (x := rim x s) (y := rim x t)]

end HN
