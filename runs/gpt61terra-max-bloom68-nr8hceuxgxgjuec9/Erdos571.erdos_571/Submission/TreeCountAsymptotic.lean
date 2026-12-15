import Submission.TreeCountPeel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-form extremal upper bound

The integer nth-root peeling estimate implies the standard exponent
`1 + (r-1)/b` for a `b`-edge tree with `r` roots.  The estimates below use an
explicit, non-optimized constant and impose no balance condition.
-/

open Finset Filter Asymptotics
open scoped Classical

namespace E571TreeCount

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A polynomial form of the finite-family upper bound for positive `n`. -/
theorem overlapExtremalNumber_pow_le (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p n : ℕ) (hn : 0 < n) :
    (overlapExtremalNumber T R (p+1) n)^T.edgeFinset.card ≤
      (Fintype.card W + 2)^T.edgeFinset.card * (p+1) *
        n^(T.edgeFinset.card + (R.card-1)) := by
  classical
  let b := T.edgeFinset.card
  let e := R.card-1
  let s := Nat.nthRoot b (p * n^e)
  let t := Nat.nthRoot b ((p+1) * n^e)
  have hsle : s ≤ t := by
    apply (Nat.le_nthRoot_iff hb).mpr
    exact (Nat.pow_nthRoot_le (.inl hb)).trans
      (Nat.mul_le_mul_right (n^e) (Nat.le_succ p))
  have htpos : 1 ≤ t := by
    apply (Nat.le_nthRoot_iff hb).mpr
    have hn_pow : 1 ≤ n^e := Nat.one_le_pow e n hn
    have hp : 1 ≤ p+1 := by omega
    simpa using Nat.mul_le_mul hp hn_pow
  have htbound : t^b ≤ (p+1) * n^e := Nat.pow_nthRoot_le (.inl hb)
  have hthreshold : Fintype.card W + (s+1) ≤ (Fintype.card W+2)*t := by
    have hw := Nat.mul_le_mul_left (Fintype.card W) htpos
    nlinarith
  have he : overlapExtremalNumber T R (p+1) n ≤ (Fintype.card W+2)*t*n := by
    have hh := overlapExtremalNumber_le_nthRoot T htree hb R p n
    exact hh.trans (Nat.mul_le_mul_right n hthreshold)
  calc
    (overlapExtremalNumber T R (p+1) n)^b ≤ ((Fintype.card W+2)*t*n)^b :=
      Nat.pow_le_pow_left he b
    _ = (Fintype.card W+2)^b * t^b * n^b := by rw [mul_pow, mul_pow]
    _ ≤ (Fintype.card W+2)^b * ((p+1)*n^e) * n^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htbound)
    _ = (Fintype.card W+2)^b * (p+1) * n^(b+e) := by rw [pow_add]; ring

/-- A real-power version of the family extremal estimate with an explicit
constant. Here `b > 0` is the only restriction on the tree. -/
theorem overlapExtremalNumber_le_rpow (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p n : ℕ) (hn : 0 < n) :
    (overlapExtremalNumber T R (p+1) n : ℝ) ≤
      ((Fintype.card W+2)*(p+1) : ℕ) *
        (n : ℝ) ^ (((T.edgeFinset.card + (R.card-1) : ℕ) : ℝ) / T.edgeFinset.card) := by
  let b := T.edgeFinset.card
  let e := R.card-1
  let C : ℕ := (Fintype.card W+2)*(p+1)
  let α : ℝ := ((b+e : ℕ) : ℝ) / b
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hpow : ((n : ℝ)^α)^b = (n : ℝ)^(b+e) := by
    rw [← Real.rpow_mul_natCast hnR α b]
    have ha : α * (b : ℝ) = ((b+e : ℕ) : ℝ) := by
      dsimp [α]
      field_simp
    rw [ha, Real.rpow_natCast]
  have hpoly : (overlapExtremalNumber T R (p+1) n : ℝ)^b ≤
      (Fintype.card W+2 : ℝ)^b * (p+1 : ℝ) * (n : ℝ)^(b+e) := by
    exact_mod_cast overlapExtremalNumber_pow_le T htree hb R p n hn
  have hp : (p+1 : ℝ) ≤ (p+1 : ℝ)^b := by
    have h : p+1 ≤ (p+1)^b := Nat.le_self_pow hb _
    exact_mod_cast h
  have hconst : (Fintype.card W+2 : ℝ)^b * (p+1 : ℝ) ≤ (C : ℝ)^b := by
    dsimp [C]
    push_cast
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hbig : (overlapExtremalNumber T R (p+1) n : ℝ)^b ≤
      ((C : ℝ) * (n : ℝ)^α)^b := by
    calc
      _ ≤ (Fintype.card W+2 : ℝ)^b * (p+1 : ℝ) * (n : ℝ)^(b+e) := hpoly
      _ ≤ (C : ℝ)^b * (n : ℝ)^(b+e) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = ((C : ℝ) * (n : ℝ)^α)^b := by rw [mul_pow, hpow]
  have hc : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (C : ℝ) * (n : ℝ)^α :=
    mul_nonneg hc (Real.rpow_nonneg hnR _)
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) ht hb).mp hbig

/-- The usual asymptotic `O(n^(1+(r-1)/b))` upper bound for the actual finite
family of `p+1` overlap unions. -/
theorem overlapExtremalNumber_isBigO (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p : ℕ) :
    (fun n : ℕ => (overlapExtremalNumber T R (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^
        (((T.edgeFinset.card + (R.card-1) : ℕ) : ℝ) / T.edgeFinset.card)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨((Fintype.card W+2)*(p+1) : ℕ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have h := overlapExtremalNumber_le_rpow T htree hb R p n (by omega)
  have hp : 0 ≤ (n : ℝ) ^
      (((T.edgeFinset.card + (R.card-1) : ℕ) : ℝ) / T.edgeFinset.card) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : (0 : ℝ) ≤ (overlapExtremalNumber T R (p+1) n : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hp] using h

end E571TreeCount

#print axioms E571TreeCount.overlapExtremalNumber_pow_le
#print axioms E571TreeCount.overlapExtremalNumber_le_rpow
#print axioms E571TreeCount.overlapExtremalNumber_isBigO
