import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Submission.ThreeAPPhysical
import Submission.WitnessSifting

/-!
# Binary-Cube $2^s$-AP Identity & 1-Lipschitz Discrete Ramp Slicing

This module provides two foundational ingredients for the general-$k$ (`k = 2 ^ s`) density-increment
pipeline:

1. **`cubeProd_dyadic_eq_prod_range` & `ucubeSum_dyadic_eq_zero_of_zmodAPFree`**:
   Evaluated along the dyadic step tuple `h_i = 2^i • r` (`i : Fin s`), the $s$-dimensional Boolean
   cube product `cubeProd s f x h` equals the $2^s$-term arithmetic progression product
   `∏ j ∈ Finset.range (2 ^ s), f (x + j • r)` identically on any additive abelian group `G`.
   Consequently, if `A ⊆ ZMod p` satisfies `ZModAPFree (2 ^ s) A`, then `ucubeSum s (normInd A)`
   vanishes on every non-zero dyadic line `(r, 2r, …, 2^(s-1) r)` (`r ≠ 0`).
2. **`sum_unitRamp_eq` & `exists_unitRamp_density_increment`**:
   Measure-theory-free discrete level-set slicing via 1-Lipschitz `[0, 1]`-valued ramps
   `unitRamp m u = min 1 (max 0 (u - m))`, proving `∑ m ∈ range K, unitRamp m u = u` for all
   `0 ≤ u ≤ K` and extracting a single 1-Lipschitz container `x ↦ unitRamp m (w x)` preserving
   any density-increment threshold `C`.
-/

namespace Erdos3

section DyadicCubeAP

variable {G : Type*} [AddCommGroup G]

/-- Along the dyadic step tuple `i ↦ (2 ^ i.val) • r`, the $s$-dimensional Boolean cube product
`cubeProd s f x` coincides identically with the $2^s$-term progression product
`∏ j ∈ Finset.range (2 ^ s), f (x + j • r)`. -/
theorem cubeProd_dyadic_eq_prod_range (s : ℕ) (f : G → ℝ) (x r : G) :
    cubeProd s f x (fun i : Fin s ↦ (2 ^ i.val) • r) =
      ∏ j ∈ Finset.range (2 ^ s), f (x + j • r) := by
  classical
  induction s generalizing x with
  | zero =>
    unfold cubeProd
    simp
  | succ s ih =>
    unfold cubeProd
    rw [← (Fin.snocEquiv (fun _ : Fin (s + 1) ↦ Bool)).prod_comp]
    rw [Fintype.prod_prod_type]
    have hsplit_sum : ∀ (b : Bool) (ω' : Fin s → Bool),
        (∑ i : Fin (s + 1),
            if (Fin.snocEquiv (fun _ : Fin (s + 1) ↦ Bool) (b, ω')) i
            then (2 ^ i.val) • r else 0) =
          (if b then (2 ^ s) • r else 0) +
            ∑ i : Fin s, if ω' i then (2 ^ i.val) • r else 0 := by
      intro b ω'
      rw [Fin.sum_univ_castSucc]
      dsimp [Fin.snocEquiv]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      abel
    simp_rw [hsplit_sum]
    rw [Fintype.prod_bool]
    have htrue :
        (∏ ω' : Fin s → Bool,
            f (x + ((if true = true then (2 ^ s) • r else 0) +
              ∑ i : Fin s, if ω' i then (2 ^ i.val) • r else 0))) =
          ∏ j ∈ Finset.range (2 ^ s), f (x + (2 ^ s + j) • r) := by
      simp only [ite_true]
      have hassoc : ∀ ω' : Fin s → Bool,
          x + ((2 ^ s) • r + ∑ i : Fin s, if ω' i then (2 ^ i.val) • r else 0) =
            (x + (2 ^ s) • r) + ∑ i : Fin s, if ω' i then (2 ^ i.val) • r else 0 :=
        fun _ ↦ (add_assoc _ _ _).symm
      simp_rw [hassoc]
      change cubeProd s f (x + (2 ^ s) • r) (fun i : Fin s ↦ (2 ^ i.val) • r) = _
      rw [ih (x + (2 ^ s) • r)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [add_nsmul, add_assoc]
    have hfalse :
        (∏ ω' : Fin s → Bool,
            f (x + ((if false = true then (2 ^ s) • r else 0) +
              ∑ i : Fin s, if ω' i then (2 ^ i.val) • r else 0))) =
          ∏ j ∈ Finset.range (2 ^ s), f (x + j • r) := by
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih x
    rw [htrue, hfalse, mul_comm, ← Finset.prod_range_add, ← two_mul, pow_succ']

/-- On `ZMod p`, if `A` contains no non-trivial $2^s$-term arithmetic progression, then
`ucubeSum s (normInd A)` vanishes at `(r, 2r, …, 2^(s-1) r)` for every `r ≠ 0`. -/
theorem ucubeSum_dyadic_eq_zero_of_zmodAPFree {p s : ℕ} [NeZero p]
    {A : Finset (ZMod p)} (hfree : ZModAPFree (2 ^ s) A)
    {r : ZMod p} (hr : r ≠ 0) :
    ucubeSum s (normInd A) (fun i : Fin s ↦ ((2 ^ i.val : ℕ) : ZMod p) * r) = 0 := by
  classical
  unfold ucubeSum
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hsmul : (fun i : Fin s ↦ ((2 ^ i.val : ℕ) : ZMod p) * r) =
      fun i : Fin s ↦ (2 ^ i.val) • r := by
    funext i
    rw [nsmul_eq_mul]
  rw [hsmul, cubeProd_dyadic_eq_prod_range]
  by_contra hprod_ne
  have hall : ∀ j : ℕ, j < 2 ^ s → x + (j : ZMod p) * r ∈ A := by
    intro j hj
    have hfactor_ne : normInd A (x + j • r) ≠ 0 := by
      intro hz
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_range.mpr hj) hz)
    unfold normInd at hfactor_ne
    rw [nsmul_eq_mul] at hfactor_ne
    by_cases hmem : x + (j : ZMod p) * r ∈ A
    · exact hmem
    · simp [hmem] at hfactor_ne
  exact hfree ⟨x, r, hr, hall⟩

end DyadicCubeAP

section DiscreteRamp

/-- Unit 1-Lipschitz ramp at integer threshold `m`: `min 1 (max 0 (u - m))`. -/
def unitRamp (m : ℕ) (u : ℝ) : ℝ :=
  min 1 (max 0 (u - (m : ℝ)))

theorem unitRamp_nonneg (m : ℕ) (u : ℝ) : 0 ≤ unitRamp m u := by
  unfold unitRamp
  exact le_min (by norm_num) (le_max_left 0 _)

theorem unitRamp_le_one (m : ℕ) (u : ℝ) : unitRamp m u ≤ 1 :=
  min_le_left 1 _

theorem abs_unitRamp_sub_le (m : ℕ) (u v : ℝ) :
    |unitRamp m u - unitRamp m v| ≤ |u - v| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right ha, max_eq_right hb]
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb]
  unfold unitRamp
  calc
    |min 1 (max 0 (u - (m : ℝ))) - min 1 (max 0 (v - (m : ℝ)))|
        ≤ |max 0 (u - (m : ℝ)) - max 0 (v - (m : ℝ))| := hmin _ _
    _ ≤ |(u - (m : ℝ)) - (v - (m : ℝ))| := hmax _ _
    _ = |u - v| := by ring_nf

/-- **Exact Discrete Ramp Partition Identity**:
For every integer `K : ℕ` and every `u ∈ [0, K]`, the `K` unit ramps `unitRamp m u` (`m < K`) sum
identically to `u`. -/
theorem sum_unitRamp_eq (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (huK : u ≤ (K : ℝ)) :
    ∑ m ∈ Finset.range K, unitRamp m u = u := by
  induction K with
  | zero =>
    simp at huK ⊢
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast at huK
    rcases le_or_gt u (K : ℝ) with hle | hgt
    · rw [ih hle]
      have hlast : unitRamp K u = 0 := by
        unfold unitRamp
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      linarith
    · have hall_one : ∀ m ∈ Finset.range K, unitRamp m u = 1 := by
        intro m hm
        have hm_lt : (m : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hm)
        unfold unitRamp
        have h1 : 1 ≤ u - (m : ℝ) := by linarith
        exact min_eq_left (le_trans h1 (le_max_right 0 _))
      rw [Finset.sum_congr rfl hall_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : unitRamp K u = u - (K : ℝ) := by
        unfold unitRamp
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      linarith

/-- **1-Lipschitz Container Extraction Lemma**:
If a `[0, K]`-valued weight `w : ι → ℝ` on a finite set `s` satisfies
`C * ∑ x ∈ s, w x < ∑ x ∈ s, μ x * w x`, then some integer threshold `m < K` produces a `[0, 1]`-valued
1-Lipschitz ramp container `x ↦ unitRamp m (w x)` satisfying
`C * ∑ x ∈ s, unitRamp m (w x) < ∑ x ∈ s, μ x * unitRamp m (w x)`. -/
theorem exists_unitRamp_density_increment {ι : Type*} (s : Finset ι)
    (μ w : ι → ℝ) (K : ℕ) (C : ℝ)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hwK : ∀ x ∈ s, w x ≤ (K : ℝ))
    (hinc : C * (∑ x ∈ s, w x) < ∑ x ∈ s, μ x * w x) :
    ∃ m < K,
      C * (∑ x ∈ s, unitRamp m (w x)) < ∑ x ∈ s, μ x * unitRamp m (w x) := by
  by_contra hnone
  simp only [not_exists, not_and, not_lt] at hnone
  have hsum_le :
      ∑ m ∈ Finset.range K, (∑ x ∈ s, μ x * unitRamp m (w x)) ≤
        ∑ m ∈ Finset.range K, C * (∑ x ∈ s, unitRamp m (w x)) :=
    Finset.sum_le_sum fun m hm ↦ hnone m (Finset.mem_range.mp hm)
  have hlhs :
      ∑ m ∈ Finset.range K, (∑ x ∈ s, μ x * unitRamp m (w x)) =
        ∑ x ∈ s, μ x * w x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.mul_sum, sum_unitRamp_eq K (hw0 x hx) (hwK x hx)]
  have hrhs :
      ∑ m ∈ Finset.range K, C * (∑ x ∈ s, unitRamp m (w x)) =
        C * ∑ x ∈ s, w x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact sum_unitRamp_eq K (hw0 x hx) (hwK x hx)
  rw [hlhs, hrhs] at hsum_le
  linarith

end DiscreteRamp

end Erdos3
