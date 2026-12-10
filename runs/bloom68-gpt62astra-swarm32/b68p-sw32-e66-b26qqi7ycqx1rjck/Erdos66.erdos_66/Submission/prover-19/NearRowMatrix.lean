import Submission.NearChartLimit
import Submission.CutMasks
import Submission.MaskForm
import Submission.NearScalar

/-! # One oriented matrix for each physical near row

The choice of orientation is on ambient keys: it depends on neither the target nor the
mask. The entries are real numbers, but the multiplicity cutoffs are exact natural-number
cutoffs. In particular the heavy mass does not include cells with `W = 1`, or any loops.
-/

namespace Erdos66.NearRows

open Finset Roll ChartRows

variable (c : Chart) (k n : ℕ)

open scoped Classical in
/-- Store both physical orientations on the strictly upper edge, and zero elsewhere. -/
noncomputable def matrix (u v : ↑(V c k)) : ℝ :=
  if WellOrderingRel u.val v.val then 2 * (W c k n u.val v.val : ℝ) else 0

@[simp] theorem matrix_diag (u : ↑(V c k)) : matrix c k n u u = 0 := by
  simp [matrix, irrefl_of WellOrderingRel]

theorem matrix_nonneg (u v : ↑(V c k)) : 0 ≤ matrix c k n u v := by
  unfold matrix; split <;> positivity

/-- This is the support hypothesis for both the subrow mass and the subcolumn gate. -/
theorem matrix_support (u v : ↑(V c k)) (h : matrix c k n u v ≠ 0) : W c k n u v ≠ 0 := by
  intro hz
  simp [matrix, hz] at h

theorem W_pos_of_matrix_ne (u v : ↑(V c k)) (h : matrix c k n u v ≠ 0) : 0 < W c k n u v :=
  Nat.pos_of_ne_zero (matrix_support c k n u v h)

theorem matrix_le_two_mul_W (u v : ↑(V c k)) : matrix c k n u v ≤ 2 * (W c k n u v : ℝ) := by
  unfold matrix; split <;> first | exact le_rfl | positivity

theorem matrix_le_of_W_le (u v : ↑(V c k)) {cap : ℝ} (h : (W c k n u v : ℝ) ≤ cap) :
    matrix c k n u v ≤ 2 * cap :=
  (matrix_le_two_mul_W c k n u v).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem matrix_le_of_W_le_nat (u v : ↑(V c k)) {cap : ℕ} (h : W c k n u v ≤ cap) :
    matrix c k n u v ≤ 2 * (cap : ℝ) :=
  matrix_le_of_W_le c k n u v (Nat.cast_le.mpr h)

/-- It suffices that the multiplicity signature determines the row on the stage vertices. -/
theorem matrix_congr {n' : ℕ} (h : ∀ u v : ↑(V c k), W c k n u v = W c k n' u v) :
    matrix c k n = matrix c k n' := by
  funext u v
  simp only [matrix, h u v]

private theorem two_lt_twice_cast (m : ℕ) : (2 : ℝ) < 2 * (m : ℝ) ↔ 1 < m := by
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem two_lt_matrix_iff (u v : ↑(V c k)) :
    2 < matrix c k n u v ↔ WellOrderingRel u.val v.val ∧ 1 < W c k n u v := by
  classical
  by_cases h : WellOrderingRel u.val v.val
  · simpa only [matrix, h, if_true, true_and] using two_lt_twice_cast (W c k n u v)
  · simp [matrix, h]

/-- One change of indexing for both ordinary mass and heavy mass. A zero-preserving
transformation allows the absent orientation to stay absent. -/
private theorem sum_map_matrix (F : ℝ → ℝ) (hF : F 0 = 0) (p : Key → ℝ) :
    (∑ u : ↑(V c k), ∑ v : ↑(V c k), F (matrix c k n u v) * p u * p v) =
      ∑ e ∈ upper (V c k), F (2 * (W c k n e.1 e.2 : ℝ)) * p e.1 * p e.2 := by
  classical
  let g (u v : Key) := if WellOrderingRel u v then F (2 * (W c k n u v : ℝ)) * p u * p v else 0
  have he (u v : ↑(V c k)) : F (matrix c k n u v) * p u * p v = g u v := by
    by_cases h : WellOrderingRel u.val v.val <;> simp [matrix, g, h, hF]
  calc
    _ = ∑ u : ↑(V c k), ∑ v : ↑(V c k), g u v := by simp_rw [he]
    _ = ∑ u ∈ V c k, ∑ v ∈ V c k, g u v := by
      simp_rw [sum_coe_sort]
      exact sum_coe_sort (V c k) (fun u => ∑ v ∈ V c k, g u v)
    _ = _ := by rw [upper, sum_filter, sum_product]

/-- First-index-first finite-type formula for the uncut mass. -/
theorem matrix_sum_eq_score (p : Key → ℝ) :
    (∑ u : ↑(V c k), ∑ v : ↑(V c k), matrix c k n u v * p u * p v) = score c k n p :=
  sum_map_matrix c k n id rfl p

/-- `CutMasks.form` takes the second index first. No symmetry of `matrix` is asserted or used. -/
theorem form_matrix (p : Key → ℝ) :
    CutMasks.form (matrix c k n) (p ∘ Subtype.val) = score c k n p :=
  sum_comm.trans (matrix_sum_eq_score c k n p)

theorem formRV_matrix (ω : Key → Bool) :
    Chart.formRV (V c k) (matrix c k n) ω = score c k n (Mask.bit ω) :=
  form_matrix c k n (Mask.bit ω)

/-- Each marginals-first term of `NearScalar.mean` is the corresponding term in the
finite matrix form, with the factors rotated and the two sums interchanged. -/
theorem scalar_mean_eq_form {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (p : ι → ℝ) :
    NearScalar.mean p p w = CutMasks.form w p := by
  unfold NearScalar.mean CutMasks.form
  rw [sum_comm]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; ring

/-- Exact adapter between the two conventions for the signed scalar exponent: in
`reveal` division is inside the sum; in `coef` it is outside. -/
theorem centered_form_eq_scalar {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (p : ι → ℝ)
    (m : ℕ) (t : ℝ) :
    (∑ i, p i * (Real.exp (GatedLaplace.reveal p w m t i) - 1)) - t * CutMasks.form w p =
      (∑ i, p i * (Real.exp (NearScalar.coef m t w p i) - 1)) - t * NearScalar.mean p p w := by
  simp only [GatedLaplace.reveal, NearScalar.coef, sum_div, scalar_mean_eq_form]

theorem mean_matrix (p : Key → ℝ) :
    NearScalar.mean (p ∘ Subtype.val) (p ∘ Subtype.val) (matrix c k n) = score c k n p :=
  (scalar_mean_eq_form ..).trans (form_matrix c k n p)

/-- The independent-endpoint physical row dominates the off-diagonal mean, including
when `V` is empty. The omitted terms are `W_uu * p_u²`. -/
theorem mean_matrix_le_baseline (hn : n < c.place (k+1)) (p : Key → ℝ) :
    NearScalar.mean (p ∘ Subtype.val) (p ∘ Subtype.val) (matrix c k n) ≤ baseline c k n p := by
  rw [mean_matrix, baseline_eq hn]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

/-- Heavy part of the matrix form: threshold `2` is strict and is applied to the
oriented matrix itself. The RHS is precisely the LHS of `heavyScore_le`. -/
theorem form_heavy_matrix (p : Key → ℝ) :
    CutMasks.form (fun u v => if 2 < matrix c k n u v then matrix c k n u v else 0)
      (p ∘ Subtype.val) = ∑ e ∈ (upper (V c k)).filter (fun e => 1 < W c k n e.1 e.2),
        2 * (W c k n e.1 e.2 : ℝ) * p e.1 * p e.2 := by
  classical
  let F (x : ℝ) := if 2 < x then x else 0
  refine sum_comm.trans ((sum_map_matrix c k n F (by norm_num [F]) p).trans ?_)
  simp only [sum_filter, F, two_lt_twice_cast, ite_mul, zero_mul]

/-- Same mass as the row-major double sum, filtering the inner finite subtype by
`2 < w_ij`. This formulation requires no rearrangement of the weights downstream. -/
theorem heavy_matrix_sum (p : Key → ℝ) :
    (∑ u : ↑(V c k), ∑ v ∈ univ.filter (fun v : ↑(V c k) => 2 < matrix c k n u v),
      matrix c k n u v * p u * p v) =
      ∑ e ∈ (upper (V c k)).filter (fun e => 1 < W c k n e.1 e.2),
        2 * (W c k n e.1 e.2 : ℝ) * p e.1 * p e.2 := by
  refine Eq.trans ?_ (form_heavy_matrix c k n p)
  unfold CutMasks.form
  rw [sum_comm]
  simp only [sum_filter, Function.comp_apply, ite_mul, zero_mul]

/-- The heavy mean in exactly the `NearScalar.centered_le` convention. -/
theorem mean_heavy_matrix (p : Key → ℝ) :
    NearScalar.mean (p ∘ Subtype.val) (p ∘ Subtype.val)
      (fun u v => if 2 < matrix c k n u v then matrix c k n u v else 0) =
      ∑ e ∈ (upper (V c k)).filter (fun e => 1 < W c k n e.1 e.2),
        2 * (W c k n e.1 e.2 : ℝ) * p e.1 * p e.2 :=
  (scalar_mean_eq_form ..).trans (form_heavy_matrix c k n p)

/-- Only containment of all large physical cells in the marked row is needed. -/
theorem mean_heavy_matrix_le (hn : n < c.place (k+1)) (T : Finset (ℕ × ℕ)) (hT : T ⊆ D c k n)
    (hmark : ∀ ab ∈ D c k n, ∀ u v, c.key ab.1 = some u → c.key ab.2 = some v →
      1 < W c k n u v → ab ∈ T) (p : Key → ℝ) (hp : ∀ u, 0 ≤ p u) :
    NearScalar.mean (p ∘ Subtype.val) (p ∘ Subtype.val)
      (fun u v => if 2 < matrix c k n u v then matrix c k n u v else 0) ≤
      ∑ ab ∈ T, Mask.value p (c.key ab.1) * Mask.value p (c.key ab.2) :=
  (mean_heavy_matrix c k n p).trans_le (heavyScore_le hn T hT hmark p hp)

end Erdos66.NearRows

namespace Erdos66.Roll.Chart

open Finset NearRows

variable (c : Roll.Chart) (p : Key → ℝ) (hp : ∀ u, p u ∈ Set.Icc (0 : ℝ) 1)
include hp

/-- f184's bad-event inclusion with the centered form exactly as in `maskLaw_abs_tail_le`. -/
theorem nearBad_subset_formRV {k n : ℕ} (hn : n < c.place (k+1)) (z : ℕ → ℝ) (η : ℝ)
    {b l s : ℝ} (hb : |baseline c k n p - z n| ≤ b) (hl : loops c k n ≤ l)
    (hbudget : b + l + s ≤ η * c.scale k) :
    c.nearBad z η k n ⊆ {ω | s ≤ |formRV (V c k) (matrix c k n) ω -
      CutMasks.form (matrix c k n) (p ∘ Subtype.val)|} := by
  simpa only [formRV_matrix, form_matrix] using c.nearBad_subset_score p hp hn z η hb hl hbudget

/-- The same stage union as in `Chart.exists_of_stage_bounds`; no union-bound factor is lost. -/
theorem nearBad_window_subset_formRV (k : ℕ) (z : ℕ → ℝ) (η : ℝ) {b l s : ℝ}
    (hb : ∀ n ∈ c.window k, |baseline c k n p - z n| ≤ b)
    (hl : ∀ n ∈ c.window k, loops c k n ≤ l) (hbudget : b + l + s ≤ η * c.scale k) :
    (⋃ n ∈ c.window k, c.nearBad z η k n) ⊆ ⋃ n ∈ c.window k,
      {ω | s ≤ |formRV (V c k) (matrix c k n) ω - CutMasks.form (matrix c k n) (p ∘ Subtype.val)|} := by
  simpa only [formRV_matrix, form_matrix] using c.nearBad_window_subset_score p hp k z η hb hl hbudget

end Erdos66.Roll.Chart
