import Submission.Pointwise104
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Periodic

/-!
# Rebasing signed orbit sums and counting marked times

A function on `ℤ` whose increments agree with an observable along a permutation orbit
is determined up to its initial value. Rebasing such a function gives the signed cocycle
law, without an ordering assumption on the two times. For an indicator observable the
increase on `[a, b)` counts marked **times**, even if orbit points repeat. None of these
identities needs a measurable space.
-/

namespace Work5.Pointwise104

variable {α G : Type*} [AddCommGroup G]

section Cocycle

variable (e : Equiv.Perm α) (φ : α → G) (x : α)

/-- The signed primitive is normalized at time zero. -/
@[simp] theorem signedBirkhoffSum_zero : signedBirkhoffSum e φ 0 x = 0 :=
  birkhoffSum_zero e φ x

/-- A rank with the given one-step increments differs from the signed orbit sum by its
initial value, for positive and negative times alike. -/
theorem sub_eq_signedBirkhoffSum_of_succ_sub (X : ℤ → G)
    (hX : ∀ j : ℤ, X (j + 1) - X j = φ ((e ^ j) x)) (k : ℤ) :
    X k - X 0 = signedBirkhoffSum e φ k x := by
  have hp : Function.Periodic (fun j ↦ X j - signedBirkhoffSum e φ j x) 1 := fun j ↦
    sub_eq_sub_iff_sub_eq_sub.mpr ((hX j).trans (signedBirkhoffSum_succ_sub e φ x j).symm)
  apply sub_eq_iff_comm.mpr
  simpa using hp.int_mul_eq k

/-- Rebasing the signed sum at time `m` gives the signed sum along the orbit of `(e ^ m) x`.
Neither the shift `m` nor the duration `k` is required to be nonnegative. -/
theorem signedBirkhoffSum_add_sub (k m : ℤ) :
    signedBirkhoffSum e φ (k + m) x - signedBirkhoffSum e φ m x =
      signedBirkhoffSum e φ k ((e ^ m) x) := by
  have h (j : ℤ) : signedBirkhoffSum e φ (j + 1 + m) x - signedBirkhoffSum e φ (j + m) x =
      φ ((e ^ j) ((e ^ m) x)) := by
    rw [add_right_comm j 1 m, signedBirkhoffSum_succ_sub, zpow_add, Equiv.Perm.mul_apply]
  simpa only [zero_add] using sub_eq_signedBirkhoffSum_of_succ_sub e φ ((e ^ m) x)
    (fun j ↦ signedBirkhoffSum e φ (j + m) x) h k

/-- The additive cocycle law, in the same order as `birkhoffSum_add`. -/
theorem signedBirkhoffSum_add (m n : ℤ) :
    signedBirkhoffSum e φ (m + n) x =
      signedBirkhoffSum e φ m x + signedBirkhoffSum e φ n ((e ^ m) x) := by
  rw [add_comm m n]
  exact sub_eq_iff_eq_add'.mp (signedBirkhoffSum_add_sub e φ x n m)

end Cocycle

/-- Signed orbit sums commute with additive maps of the observable's codomain. -/
theorem map_signedBirkhoffSum {F H : Type*} [AddCommGroup H] [FunLike F G H]
    [AddMonoidHomClass F G H] (f : F) (e : Equiv.Perm α) (φ : α → G) (k : ℤ) (x : α) :
    f (signedBirkhoffSum e φ k x) = signedBirkhoffSum e (f ∘ φ) k x := by
  cases k <;> simp only [signedBirkhoffSum, map_neg, map_birkhoffSum]

/-- An integer-valued signed sum can be cast termwise, in particular to `ℝ`. -/
theorem intCast_signedBirkhoffSum {R : Type*} [AddCommGroupWithOne R]
    (e : Equiv.Perm α) (φ : α → ℤ) (k : ℤ) (x : α) :
    ((signedBirkhoffSum e φ k x : ℤ) : R) = signedBirkhoffSum e (fun y ↦ (φ y : R)) k x :=
  map_signedBirkhoffSum (Int.castAddHom R) e φ k x

section Marks

variable (e : Equiv.Perm α) (S : Set α) (x : α)

/-- An integer mark clock gives exactly the real signed sum of the same indicator. -/
theorem intCast_signedBirkhoffSum_indicator (k : ℤ) :
    ((signedBirkhoffSum e (S.indicator (1 : α → ℤ)) k x : ℤ) : ℝ) =
      signedBirkhoffSum e (S.indicator (1 : α → ℝ)) k x := by
  rw [intCast_signedBirkhoffSum]
  congr 1
  funext y
  by_cases hy : y ∈ S <;> simp [hy]

variable {R : Type*} [AddCommGroupWithOne R]

open scoped Classical in
/-- The change in the signed sum of `1_S` is the number of marked times in `[a, b)`,
cast into the target (for example `ℝ` or `ℤ`). The set `S` is arbitrary. -/
theorem signedBirkhoffSum_indicator_sub_eq_card_filter (a b : ℤ) (hab : a ≤ b) :
    signedBirkhoffSum e (S.indicator (1 : α → R)) b x -
        signedBirkhoffSum e (S.indicator (1 : α → R)) a x =
      (((Finset.Ico a b).filter (fun j ↦ (e ^ j) x ∈ S)).card : R) := by
  rw [signedBirkhoffSum_sub e _ x a b hab]
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

open scoped Classical in
/-- For a rank with increments `1_S`, the difference of its actual values counts visits,
regardless of the value chosen for `X 0`. -/
theorem sub_eq_card_filter_of_indicator_succ_sub (X : ℤ → R)
    (hX : ∀ j : ℤ, X (j + 1) - X j = S.indicator (1 : α → R) ((e ^ j) x))
    (a b : ℤ) (hab : a ≤ b) :
    X b - X a = (((Finset.Ico a b).filter (fun j ↦ (e ^ j) x ∈ S)).card : R) := by
  have h := sub_eq_signedBirkhoffSum_of_succ_sub e _ x X hX
  rw [← sub_sub_sub_cancel_right (X b) (X a) (X 0), h b, h a]
  exact signedBirkhoffSum_indicator_sub_eq_card_filter e S x a b hab

end Marks

end Work5.Pointwise104
