import Submission.GPY.SingularBoxes
import Submission.GPY.DivisorExpansion

/-!
# Elementary unweighted counts in residue classes

Unlike the prime-weighted moment, the unweighted GPY moment needs no
Bombieri–Vinogradov theorem: each residue class has the expected density
with an error at most two on a dyadic interval.  We establish that bound and
then sum it over the roots of a tuple polynomial.
-/

open Finset
open scoped BigOperators

namespace GPY.ResidueCounts

open GPY.SingularBoxes GPY.DivisorExpansion

/-- The exact residue count differs from `t/q` by at most 1. -/
theorem residueCount_error_le_one (t q a : ℕ) (hq : 0 < q) :
    |(residueCount t q a : ℝ) - (t : ℝ) / (q : ℝ)| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ (t % q : ℕ) := Nat.cast_nonneg _
  have hrq : ((t % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt t hq
  have hfrac : 0 ≤ ((t % q : ℕ) : ℝ) / (q : ℝ) ∧
      ((t % q : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
    exact ⟨div_nonneg hr0 hqR.le, (div_le_one hqR).2 hrq.le⟩
  have hdecomp : (q : ℝ) * ((t / q : ℕ) : ℝ) + ((t % q : ℕ) : ℝ) = t := by
    exact_mod_cast Nat.div_add_mod t q
  rw [residueCount_eq t hq a, Nat.cast_add]
  split_ifs <;> norm_num at * <;> apply abs_le.mpr <;> constructor <;> field_simp at * <;> nlinarith

/-- Indicator sums agree with the exact residue count. -/
theorem residueCount_eq_sum (t q a : ℕ) :
    (residueCount t q a : ℝ) =
      ∑ n ∈ Finset.range t, if n ≡ a [MOD q] then (1 : ℝ) else 0 := by
  classical
  rw [residueCount, Nat.count_eq_card_filter_range, Finset.card_filter]
  push_cast
  rfl

/-- The dyadic residue count is the difference of two prefix counts. -/
theorem dyadic_card_eq_prefix_sub (X q a : ℕ) (ha : a < q) :
    (((Finset.Ioc X (2 * X)).filter (fun n => n % q = a)).card : ℝ) =
      (residueCount (2 * X + 1) q a : ℝ) - (residueCount (X + 1) q a : ℝ) := by
  classical
  let f : ℕ → ℝ := fun n => if n ≡ a [MOD q] then 1 else 0
  have hprefix (t : ℕ) : (residueCount t q a : ℝ) = ∑ n ∈ Finset.Ico 0 t, f n := by
    rw [residueCount_eq_sum, Nat.Ico_zero_eq_range]
  have hdyadic : (((Finset.Ioc X (2 * X)).filter (fun n => n % q = a)).card : ℝ) =
      ∑ n ∈ Finset.Ioc X (2 * X), f n := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    simp [f, Nat.ModEq, Nat.mod_eq_of_lt ha]
  have hsplit := Finset.sum_Ico_consecutive f (show 0 ≤ X + 1 by omega)
    (show X + 1 ≤ 2 * X + 1 by omega)
  have hI : Finset.Ico (X + 1) (2 * X + 1) = Finset.Ioc X (2 * X) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hI] at hsplit
  rw [hdyadic, hprefix, hprefix]
  linarith

/-- A dyadic interval has the expected `X/q` elements in a residue class, up
to an absolute error at most 2. -/
theorem dyadic_residue_error_le_two (X q a : ℕ) (hq : 0 < q) (ha : a < q) :
    |(((Finset.Ioc X (2 * X)).filter (fun n => n % q = a)).card : ℝ) -
      (X : ℝ) / (q : ℝ)| ≤ 2 := by
  have h1 := residueCount_error_le_one (X + 1) q a hq
  have h2 := residueCount_error_le_one (2 * X + 1) q a hq
  have htri := abs_sub ((residueCount (2 * X + 1) q a : ℝ) - ((2 * X + 1 : ℕ) : ℝ) / q)
    ((residueCount (X + 1) q a : ℝ) - ((X + 1 : ℕ) : ℝ) / q)
  rw [dyadic_card_eq_prefix_sub X q a ha]
  have heq : (residueCount (2 * X + 1) q a : ℝ) - (residueCount (X + 1) q a : ℝ) -
      (X : ℝ) / (q : ℝ) =
      ((residueCount (2 * X + 1) q a : ℝ) - ((2 * X + 1 : ℕ) : ℝ) / q) -
        ((residueCount (X + 1) q a : ℝ) - ((X + 1 : ℕ) : ℝ) / q) := by
    push_cast
    ring
  rw [heq]
  linarith

/-- Counting tuple-product roots in a dyadic interval has local main term
`X * ρ(q)/q` and absolute error at most `2ρ(q)`. -/
theorem dyadic_tuple_root_error (X q : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        if q ∣ Detector.tupleProduct S n then (1 : ℝ) else 0) -
      ((roots q S).card : ℝ) * ((X : ℝ) / (q : ℝ))| ≤
      2 * ((roots q S).card : ℝ) := by
  classical
  rw [split_by_root_residues hq]
  have heach (a : ℕ) (ha : a ∈ roots q S) :
      |(∑ n ∈ Finset.Ioc X (2 * X), if n % q = a then (1 : ℝ) else 0) -
        (X : ℝ) / (q : ℝ)| ≤ 2 := by
    have halt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hc := dyadic_residue_error_le_two X q a hq halt
    have hcount : (((Finset.Ioc X (2 * X)).filter (fun n => n % q = a)).card : ℝ) =
        ∑ n ∈ Finset.Ioc X (2 * X), if n % q = a then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hcount] at hc
    exact hc
  have hmain : ((roots q S).card : ℝ) * ((X : ℝ) / (q : ℝ)) =
      ∑ _a ∈ roots q S, (X : ℝ) / (q : ℝ) := by simp
  rw [hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ roots q S,
        |(∑ n ∈ Finset.Ioc X (2 * X), if n % q = a then (1 : ℝ) else 0) -
          (X : ℝ) / (q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ roots q S, (2 : ℝ) := Finset.sum_le_sum heach
    _ = _ := by simp [mul_comm]

#print axioms residueCount_error_le_one
#print axioms residueCount_eq_sum
#print axioms dyadic_card_eq_prefix_sub
#print axioms dyadic_residue_error_le_two
#print axioms dyadic_tuple_root_error

end GPY.ResidueCounts
