import Submission.GPY.PerronZetaBound

/-!
# Half-integer cutoff estimates for Perron's formula

Half-integer cutoffs avoid the Perron endpoint altogether.  The logarithmic
singularity is bounded by the reciprocal distance to the cutoff, whose
finite sum is at most four harmonic sums.  These are elementary bounds,
independent of any prime-distribution theorem.
-/

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 7000000
namespace GPY.PerronHalf

/-- The convenient nonintegral cutoff just above `N`. -/
noncomputable def halfCutoff (N : ℕ) : ℝ := (N : ℝ) + 1 / 2

theorem halfCutoff_pos (N : ℕ) : 0 < halfCutoff N := by
  unfold halfCutoff
  positivity

theorem halfCutoff_ne_nat (N n : ℕ) : halfCutoff N ≠ (n : ℝ) := by
  unfold halfCutoff
  by_cases h : n ≤ N
  · have h' : (n : ℝ) ≤ N := by exact_mod_cast h
    linarith
  · have h' : (N + 1 : ℕ) ≤ n := by omega
    have h'' : ((N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h'
    push_cast at h''
    linarith

theorem floor_halfCutoff (N : ℕ) : ⌊halfCutoff N⌋₊ = N := by
  apply (Nat.floor_eq_iff (halfCutoff_pos N).le).2
  unfold halfCutoff
  constructor <;> linarith

/-- A symmetric lower bound for a logarithmic difference. -/
theorem abs_log_div_ge_distance (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |x - y| / (x + y) ≤ |Real.log (x / y)| := by
  by_cases hxy : y ≤ x
  · have hnum : 0 ≤ x - y := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    have heq : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp <;> ring
    rw [heq] at hlog
    rw [abs_of_nonneg hnum]
    calc
      _ ≤ (x - y) / x := div_le_div_of_nonneg_left hnum hx (by linarith)
      _ ≤ Real.log (x / y) := hlog
      _ ≤ |Real.log (x / y)| := le_abs_self _
  · have hnum : 0 ≤ y - x := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    have heq : 1 - (y / x)⁻¹ = (y - x) / y := by field_simp <;> ring
    rw [heq] at hlog
    have hlogs : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']
      ring
    rw [hlogs] at hlog
    rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
    calc
      _ = (y - x) / (x + y) := by ring
      _ ≤ (y - x) / y := div_le_div_of_nonneg_left hnum hy (by linarith)
      _ ≤ -Real.log (x / y) := hlog
      _ ≤ |Real.log (x / y)| := neg_le_abs _

/-- For an integer within twice the half-cutoff, the reciprocal logarithmic
denominator is controlled by its distance from that cutoff. -/
theorem inv_abs_log_halfCutoff_le (N n : ℕ) (hn : 0 < n)
    (hnear : (n : ℝ) ≤ 2 * halfCutoff N) :
    |Real.log (halfCutoff N / (n : ℝ))|⁻¹ ≤
      3 * halfCutoff N * |halfCutoff N - (n : ℝ)|⁻¹ := by
  let x := halfCutoff N
  let y : ℝ := n
  let d := |x - y|
  have hx : 0 < x := halfCutoff_pos N
  have hy : 0 < y := by dsimp [y]; exact_mod_cast hn
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (halfCutoff_ne_nat N n))
  have hlog := abs_log_div_ge_distance x y hx hy
  have hsmall : d / (3 * x) ≤ |Real.log (x / y)| := by
    exact (div_le_div_of_nonneg_left hd.le (by positivity : 0 < x + y) (by linarith)).trans hlog
  have hsmallpos : 0 < d / (3 * x) := by positivity
  have hi := inv_anti₀ hsmallpos hsmall
  have heq : (d / (3 * x))⁻¹ = 3 * x * d⁻¹ := by rw [inv_div]; ring
  rw [heq] at hi
  exact hi

/-- Reciprocal distances from all integers in `[1,2N+1]` to the
half-integer `N + 1/2` sum to at most four harmonic numbers. -/
theorem sum_halfCutoff_inv_distance_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 (2 * N + 1), |halfCutoff N - (n : ℝ)|⁻¹) ≤
      4 * (harmonic (N + 1) : ℝ) := by
  classical
  let g : ℕ → ℝ := fun n => |halfCutoff N - (n : ℝ)|⁻¹
  let s : Finset ℕ := Finset.range ((N + 1) + (N + 1))
  have hsub : Finset.Icc 1 (2 * N + 1) ⊆ s := by
    intro n hn
    have hh := Finset.mem_Icc.mp hn
    apply Finset.mem_range.mpr
    omega
  have hsum : (∑ n ∈ Finset.Icc 1 (2 * N + 1), g n) ≤ ∑ n ∈ s, g n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => inv_nonneg.mpr (abs_nonneg _))
  have hrev : (∑ j ∈ Finset.range (N + 1), g j) =
      ∑ j ∈ Finset.range (N + 1), g (N - j) := by
    simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect g (N + 1)).symm
  have hleft : (∑ j ∈ Finset.range (N + 1), g (N - j)) =
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1 / 2)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    dsimp [g, halfCutoff]
    rw [Nat.cast_sub hjN]
    have heq : (N : ℝ) + 1 / 2 - ((N : ℝ) - (j : ℝ)) = (j : ℝ) + 1 / 2 := by ring
    rw [heq, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1 / 2)]
  have hright : (∑ j ∈ Finset.range (N + 1), g ((N + 1) + j)) =
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1 / 2)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [g, halfCutoff]
    push_cast
    have heq : (N : ℝ) + 1 / 2 - ((N : ℝ) + 1 + (j : ℝ)) = -((j : ℝ) + 1 / 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1 / 2)]
  have hsplit : (∑ n ∈ s, g n) =
      2 * ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1 / 2)⁻¹ := by
    dsimp [s]
    rw [Finset.sum_range_add, hrev, hleft, hright]
    ring
  have hterm (j : ℕ) : ((j : ℝ) + 1 / 2)⁻¹ ≤ 2 * ((j : ℝ) + 1)⁻¹ := by
    have hpos : 0 < ((j : ℝ) + 1) / 2 := by positivity
    have hle : ((j : ℝ) + 1) / 2 ≤ (j : ℝ) + 1 / 2 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have hi := inv_anti₀ hpos hle
    calc
      _ ≤ (((j : ℝ) + 1) / 2)⁻¹ := hi
      _ = _ := by rw [inv_div]; ring
  have hharm : (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1)⁻¹) =
      (harmonic (N + 1) : ℝ) := by
    rw [harmonic]
    push_cast
    simp
  calc
    _ ≤ ∑ n ∈ s, g n := hsum
    _ = 2 * ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1 / 2)⁻¹ := hsplit
    _ ≤ 2 * ∑ j ∈ Finset.range (N + 1), (2 * ((j : ℝ) + 1)⁻¹) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => hterm j)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, hharm]; ring

#print axioms halfCutoff_ne_nat
#print axioms floor_halfCutoff
#print axioms abs_log_div_ge_distance
#print axioms inv_abs_log_halfCutoff_le
#print axioms sum_halfCutoff_inv_distance_le
end GPY.PerronHalf
