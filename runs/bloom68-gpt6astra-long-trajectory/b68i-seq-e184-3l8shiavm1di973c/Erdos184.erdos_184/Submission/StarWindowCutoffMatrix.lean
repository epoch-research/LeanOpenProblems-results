import Submission.StarWindowScaleBounds

/-!
# Complete numerical sixth-moment budgets

The physical coefficients, effective counts, tolerances, and dimension sums
are those in the controlling audit. Their sum is bounded by a proved fixed
constant times `(log h)^12 h^(-3209/4000)`, uniformly in every admissible N.
No matrix exponential inequality, historical union, or uniform-O premise is
used. `Psi` is the exact polynomial of the completed M6 matrix-tail theorem.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Topology
noncomputable section
namespace StarWindowCutoff
open ScaleData

/-- Polynomial substitution into the exact sixth-moment tail, including every term. -/
lemma bound_Psi {A R : ScaleData → ℝ} {a r : ℝ} {k : ℕ}
    (hA : UniformBound A a 0) (hR : UniformBound R r k) (ha : 0 ≤ a) (tau : ℝ) :
    UniformBound (fun D => Psi (A D) (R D) tau) (6 * r + 3 * a) (6 * k) := by
  have h3 : UniformBound (fun D => 40 * A D ^ 3) (3 * a) 0 := by
    convert (hA.pow 3).smul 40 using 1; ring
  have h2 : UniformBound (fun D => 60 * A D ^ 2) (3 * a) 0 := by
    exact ((hA.pow 2).smul 60).weaken (by norm_num; linarith) (by omega)
  have h1 : UniformBound (fun D => 4 * A D) (3 * a) 0 :=
    (hA.smul 4).weaken (by linarith) le_rfl
  have hp := ((hR.pow 6).mul ((h3.add h2).add h1)).div_const (tau ^ 6)
  convert hp using 1 <;> first | rfl | ring

lemma bound_shared_count :
    UniformBound (fun D => 2 * (D.N : ℝ) ^ 2 / D.q) (4013 / 4000) 0 := by
  convert ((bound_N.pow 2).smul 2).mul bound_inv_q using 1 <;> norm_num [div_eq_mul_inv]

lemma bound_effective_N : UniformBound (fun D => (D.N : ℝ)) (4013 / 4000) 0 :=
  bound_N.weaken (by norm_num) le_rfl

lemma bound_dimension_N : UniformBound (fun D => (D.N : ℝ)) (1001 / 500) 0 :=
  bound_N.weaken (by norm_num) le_rfl

lemma bound_dimension_N_sq : UniformBound (fun D => (D.N : ℝ) ^ 2) (1001 / 500) 0 := by
  convert bound_N.pow 2 using 1; norm_num

lemma bound_dimension_shared : UniformBound (fun D => (D.q : ℝ) * D.N) (1001 / 500) 0 :=
  (bound_q.mul bound_N).weaken (by norm_num) (by omega)

lemma bound_P6 : UniformBound ScaleData.P6 (-3209 / 4000) 12 := by
  have hp := bound_Psi bound_effective_N (bound_Rsm.div_const 2) (by norm_num) (p / 2)
  convert bound_dimension_N.mul hp using 1 <;> (try funext D) <;> norm_num [P6]

lemma bound_C6_private : UniformBound
    (fun D => 16 * (D.N : ℝ) ^ 2 * Psi D.N (4 * D.Rsm) (1 / 128)) (-3209 / 4000) 12 := by
  have hp := bound_Psi bound_effective_N (bound_Rsm.smul 4) (by norm_num) (1 / 128)
  convert (bound_dimension_N_sq.smul 16).mul hp using 1; norm_num

lemma bound_C6_shared : UniformBound
    (fun D => (D.q : ℝ) * D.N * Psi (2 * (D.N : ℝ) ^ 2 / D.q) (4 * D.Rsm) (1 / 128))
    (-3209 / 4000) 12 := by
  have hp := bound_Psi bound_shared_count (bound_Rsm.smul 4) (by norm_num) (1 / 128)
  convert bound_dimension_shared.mul hp using 1; norm_num

lemma bound_C6 : UniformBound ScaleData.C6 (-3209 / 4000) 12 :=
  bound_C6_private.add bound_C6_shared

lemma bound_R6 : UniformBound ScaleData.R6 (-3209 / 4000) 12 := by
  have hR : UniformBound (fun D => 6 * (2 ^ 14 : ℝ) / D.g) (-969 / 1000) 2 := by
    convert bound_inv_g.smul (6 * (2 ^ 14)) using 1; simp [div_eq_mul_inv]
  have hp := bound_Psi bound_effective_N hR (by norm_num) (reservoirXi / 4)
  convert (bound_dimension_N.smul 512).mul hp using 1 <;> (try funext D) <;> norm_num [R6]

lemma bound_H6 : UniformBound ScaleData.H6 (-3209 / 4000) 12 := by
  have hR : UniformBound (fun D => 2 / D.g) (-969 / 1000) 2 := by
    convert bound_inv_g.smul 2 using 1; simp [div_eq_mul_inv]
  have hp := bound_Psi (bound_effective_N.smul 17) hR (by norm_num) (1 / 16)
  convert bound_dimension_N.mul hp using 1 <;> (try funext D) <;> norm_num [H6]

/-- The audited common exponent and logarithmic degree, with a proved fixed constant. -/
theorem bound_B6 : UniformBound ScaleData.B6 (-3209 / 4000) 12 :=
  ((bound_P6.add bound_C6).add bound_R6).add bound_H6

/-- In particular, the local reservoir gate is not deduced from the logarithmic gate. -/
theorem eventually_matrix_budget : UniformEventually (fun D => D.B6 < 1 / 16) :=
  bound_B6.lt (by norm_num) (by norm_num)

/-- One common numerical bound discharges all separate uses without a historical union. -/
lemma matrix_budget_components (D : ScaleData) (hb : D.B6 < 1 / 16) :
    D.P6 < 1 / 16 ∧ D.C6 < 1 / 16 ∧ D.R6 < 1 / 16 ∧ D.H6 < 1 / 16 ∧
      D.P6 + D.C6 < 1 / 16 ∧ D.P6 + D.C6 < 1 / 8 := by
  have hp := D.P6_nonneg
  have hc := D.C6_nonneg
  have hr := D.R6_nonneg
  have hh := D.H6_nonneg
  unfold B6 at hb
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end StarWindowCutoff
