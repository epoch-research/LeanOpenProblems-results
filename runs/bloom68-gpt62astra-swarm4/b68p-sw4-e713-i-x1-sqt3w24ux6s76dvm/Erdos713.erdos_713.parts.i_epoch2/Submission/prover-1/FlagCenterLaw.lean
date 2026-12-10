import Submission.FlagRouteBase
import Submission.FlagEntropyKernel713

/-! # Finite star sampling at a stationary center

First choose `W` with weight `π W`, then independently draw all `N` coordinates
from the row `powK l W`. All laws are finite real sums. Zero stationary weights,
zero transition probabilities, an empty set of indices, and `l = 0` are allowed.
-/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- Mass of a sample at a fixed center (not conditioned on a positive-weight event). -/
noncomputable def centerCondWeight (l : ℕ) (W : C.F) {N : ℕ} (s : Fin N → C.F) : ℝ :=
  ∏ i, C.powK l W (s i)

theorem centerCondWeight_nonneg (l : ℕ) (W : C.F) {N : ℕ} (s : Fin N → C.F) :
    0 ≤ C.centerCondWeight l W s := prod_nonneg fun i _ => C.powK_nonneg l W (s i)

/-- The finite independent product law, for arbitrary coordinatewise test functions. -/
theorem centerCondWeight_factor (l : ℕ) (W : C.F) {N : ℕ} (f : Fin N → C.F → ℝ) :
    (∑ s : Fin N → C.F, C.centerCondWeight l W s * ∏ i, f i (s i)) =
      ∏ i, ∑ x, C.powK l W x * f i x := by
  simp only [centerCondWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i x => C.powK l W x * f i x).symm

@[simp] theorem centerCondWeight_sum (l N : ℕ) (W : C.F) :
    ∑ s : Fin N → C.F, C.centerCondWeight l W s = 1 := by
  simpa only [prod_const_one, mul_one, powK_row_sum] using
    C.centerCondWeight_factor l W (fun (_ : Fin N) _ => 1)

/-- Every coordinate at a fixed center has the designated transition row. -/
theorem centerCondWeight_one (l : ℕ) (W : C.F) {N : ℕ} (i : Fin N) (f : C.F → ℝ) :
    (∑ s : Fin N → C.F, C.centerCondWeight l W s * f (s i)) = ∑ x, C.powK l W x * f x := by
  let g (k : Fin N) (x : C.F) : ℝ := if k = i then f x else 1
  have row (k : Fin N) : (∑ x, C.powK l W x * g k x) =
      if k = i then ∑ x, C.powK l W x * f x else 1 := by
    by_cases h : k = i
    · simp only [g, if_pos h]
    · simp only [g, if_neg h, mul_one, powK_row_sum]
  have H := C.centerCondWeight_factor l W g
  simp_rw [row] at H
  simpa only [g, Fintype.prod_ite_eq'] using H

/-- Distinct coordinates are independent at every fixed center. -/
theorem centerCondWeight_two (l : ℕ) (W : C.F) {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (f g : C.F → ℝ) :
    (∑ s : Fin N → C.F, C.centerCondWeight l W s * (f (s i) * g (s j))) =
      (∑ x, C.powK l W x * f x) * ∑ z, C.powK l W z * g z := by
  let a (k : Fin N) (x : C.F) : ℝ := if k = i then f x else 1
  let b (k : Fin N) (x : C.F) : ℝ := if k = j then g x else 1
  have row (k : Fin N) : (∑ x, C.powK l W x * (a k x * b k x)) =
      (if k = i then ∑ x, C.powK l W x * f x else 1) *
      (if k = j then ∑ z, C.powK l W z * g z else 1) := by
    by_cases hi : k = i
    · have hj : k ≠ j := fun h => hij (hi.symm.trans h)
      simp only [a, b, if_pos hi, if_neg hj, mul_one]
    by_cases hj : k = j
    · simp only [a, b, if_neg hi, if_pos hj, one_mul]
    · simp only [a, b, if_neg hi, if_neg hj, mul_one, powK_row_sum]
  have H := C.centerCondWeight_factor l W (fun k x => a k x * b k x)
  simp_rw [row] at H
  simpa only [Finset.prod_mul_distrib, a, b, Fintype.prod_ite_eq'] using H

/-- Stationary mixture of the independent row samples. -/
noncomputable def centerWeight (l : ℕ) {N : ℕ} (s : Fin N → C.F) : ℝ :=
  ∑ W, C.pi W * C.centerCondWeight l W s

theorem centerWeight_nonneg (l : ℕ) {N : ℕ} (s : Fin N → C.F) : 0 ≤ C.centerWeight l s :=
  sum_nonneg fun W _ => mul_nonneg (C.pi_nonneg W) (C.centerCondWeight_nonneg l W s)

@[simp] theorem centerWeight_sum (l N : ℕ) : ∑ s : Fin N → C.F, C.centerWeight l s = 1 := by
  calc
    _ = ∑ W, C.pi W * ∑ s : Fin N → C.F, C.centerCondWeight l W s := by
      simp only [centerWeight, Finset.mul_sum]; exact sum_comm
    _ = _ := by simp only [centerCondWeight_sum, mul_one, C.pi_sum]

/-- Expectation under the stationary star law. -/
noncomputable def centerLaw (l N : ℕ) (f : (Fin N → C.F) → ℝ) : ℝ :=
  ∑ s, C.centerWeight l s * f s

/-- Probability of a sample property under the stationary star law. -/
noncomputable def centerProb (l N : ℕ) (E : (Fin N → C.F) → Prop) : ℝ :=
  C.centerLaw l N (fun s => if E s then 1 else 0)

theorem centerLaw_eq_cond (l N : ℕ) (f : (Fin N → C.F) → ℝ) :
    C.centerLaw l N f = ∑ W, C.pi W * ∑ s, C.centerCondWeight l W s * f s := by
  simp only [centerLaw, centerWeight, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm

@[simp] theorem centerLaw_const (l N : ℕ) (a : ℝ) : C.centerLaw l N (fun _ => a) = a := by
  rw [centerLaw, ← Finset.sum_mul, centerWeight_sum, one_mul]

theorem centerLaw_mono (l N : ℕ) {f g : (Fin N → C.F) → ℝ} (h : ∀ s, f s ≤ g s) :
    C.centerLaw l N f ≤ C.centerLaw l N g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.centerWeight_nonneg l s)

theorem centerLaw_add (l N : ℕ) (f g : (Fin N → C.F) → ℝ) :
    C.centerLaw l N (fun s => f s + g s) = C.centerLaw l N f + C.centerLaw l N g := by
  simp only [centerLaw, mul_add, sum_add_distrib]

theorem centerLaw_mul_const (l N : ℕ) (f : (Fin N → C.F) → ℝ) (a : ℝ) :
    C.centerLaw l N (fun s => f s * a) = C.centerLaw l N f * a := by
  simp only [centerLaw, Finset.sum_mul, mul_assoc]

theorem centerLaw_sum {I : Type*} [Fintype I] (l N : ℕ) (f : I → (Fin N → C.F) → ℝ) :
    C.centerLaw l N (fun s => ∑ i, f i s) = ∑ i, C.centerLaw l N (f i) := by
  simp only [centerLaw, Finset.mul_sum]; exact sum_comm

/-- The unconditional point mass at a pair of distinct sample positions. Detailed
balance at `l` reverses the first arm of the star; convolution joins the two arms. -/
theorem centerProb_pair_eq (l : ℕ) {N : ℕ} (i j : Fin N) (hij : i ≠ j) (x z : C.F) :
    C.centerProb l N (fun s => s i = x ∧ s j = z) = C.pi x * C.powK (l+l) x z := by
  calc
    _ = ∑ W, C.pi W * (C.powK l W x * C.powK l W z) := by
      rw [centerProb, centerLaw_eq_cond]
      apply sum_congr rfl; intro W _; congr 1
      have H := C.centerCondWeight_two l W i j hij (fun y => if y = x then 1 else 0)
        (fun y => if y = z then 1 else 0)
      have indicator (s : Fin N → C.F) :
          (if s i = x then (1:ℝ) else 0) * (if s j = z then 1 else 0) =
            if s i = x ∧ s j = z then 1 else 0 := by
        by_cases h : s i = x <;> by_cases h' : s j = z <;> simp [h,h']
      simp_rw [indicator] at H
      simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using H
    _ = _ := by
      rw [C.powK_add l l, Finset.mul_sum]
      apply sum_congr rfl; intro W _
      rw [← mul_assoc, C.powK_balance l W x, mul_assoc]

/-- The exact two-coordinate integration rule, including unsupported endpoints. -/
theorem centerLaw_pair (l : ℕ) {N : ℕ} (i j : Fin N) (hij : i ≠ j) (f : C.F → C.F → ℝ) :
    C.centerLaw l N (fun s => f (s i) (s j)) =
      ∑ x, ∑ z, (C.pi x * C.powK (l+l) x z) * f x z := by
  let D (q : C.F × C.F) (s : Fin N → C.F) : ℝ := if s i = q.1 ∧ s j = q.2 then 1 else 0
  have partition (s : Fin N → C.F) : (∑ q : C.F × C.F, D q s * f q.1 q.2) = f (s i) (s j) := by
    simp [D, Fintype.sum_prod_type, ite_and, ite_mul]
  calc
    _ = C.centerLaw l N (fun s => ∑ q : C.F × C.F, D q s * f q.1 q.2) :=
      congrArg (C.centerLaw l N) (funext fun s => (partition s).symm)
    _ = ∑ q : C.F × C.F, C.centerLaw l N (D q) * f q.1 q.2 := by
      rw [C.centerLaw_sum]; simp only [C.centerLaw_mul_const]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
      congr 1
      rw [← C.centerProb_pair_eq l i j hij x z, centerProb]
      apply congrArg (C.centerLaw l N); funext s
      by_cases h : s i = x ∧ s j = z <;> simp [D,h]

end FlagWalk.Complex
