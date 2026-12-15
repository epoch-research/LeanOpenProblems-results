import Submission.FirstExpansion

/-! # Separating the row weight on the first off-diagonal -/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

variable (V : Rows) (L : SplitLabel)

structure Separation where
  T : Finset ℕ
  b : ℕ → Outer → ℝ
  g : ℕ → Pair → ℝ
  eq : ∀ u ∈ V.distinct L, ∀ z ∈ V.pairs L, ∀ m ∈ V.M, rowMatch m u.2 u.1 z →
    V.W m = ∑ t ∈ T, b t u * g t z

/-- The special case with no smooth cutoff. -/
def Separation.plain (h : ∀ m ∈ V.M, V.W m = 1) : Separation V L where
  T := {0}
  b _ _ := 1
  g _ _ := 1
  eq _ _ _ _ m hm _ := by simpa using h m hm

/-- A discrete derivative, with zero extension on the left. -/
def diff (a : ℕ → ℝ) (t : ℕ) := a t - if t = 0 then 0 else a (t-1)

lemma diff_sum (a : ℕ → ℝ) (Y y : ℕ) (hy : y ≤ Y) :
    a y = ∑ t ∈ range (Y+1), diff a t * (if t ≤ y then 1 else 0) := by
  have he : (range (Y+1)).filter (· ≤ y) = range (y+1) := by
    ext n
    simp only [mem_filter,mem_range]
    omega
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]
  clear he hy
  induction y with
  | zero => simp [diff]
  | succ y ih =>
    rw [sum_range_succ,← ih,diff,if_neg (by omega : y+1 ≠ 0)]
    simp

/-- Replace a row cutoff by lower cutoffs on the second value `y`.
The functions `a u` may interpolate between the integral samples, giving
increments on the scale of `y` even for consecutive indices. -/
def Separation.byParts (Y : ℕ) (a : Outer → ℕ → ℝ)
    (hY : ∀ y ∈ V.Y, y.toNat ≤ Y)
    (ha : ∀ u ∈ V.distinct L, ∀ z ∈ V.pairs L, ∀ m ∈ V.M, rowMatch m u.2 u.1 z →
      V.W m = a u z.2.toNat) : Separation V L where
  T := range (Y+1)
  b t u := diff (a u) t
  g t z := if t ≤ z.2.toNat then 1 else 0
  eq u hu z hz m hm h := (ha u hu z hz m hm h).trans
    (diff_sum _ _ _ (hY _ (mem_product.mp hz).2))

variable {V L} (A : Separation V L)

def Separation.coef (t : ℕ) (u : Outer) := V.coeff L u * A.b t u

def Separation.values (t : ℕ) (z : Pair) := V.val L z * A.g t z

lemma Separation.cross_sum :
    (∑ u ∈ V.distinct L, V.cross L u) =
      ∑ t ∈ A.T, offSum V.M (V.distinct L) (V.pairs L) (A.coef t) (A.values t) := by
  unfold offSum Rows.cross
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  by_cases h : rowMatch m u.2 u.1 z
  · rw [if_pos h,A.eq u hu z hz m hm h,sum_mul,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [if_pos h,coef,values]
    ring
  · simp [h]

structure Stage (V : Rows) (L : SplitLabel) where
  sep : Separation V L
  frame : Frame (V.pairs L)
  valid : Valid frame V.M (V.distinct L)

variable (S : Stage V L)

def Stage.cost := |V.diagonal L| + ∑ t ∈ S.sep.T,
  S.frame.cost (V.distinct L) (S.sep.coef t) (S.sep.values t)

/-- One term in the asymmetric first variance. -/
theorem Stage.estimate :
    |∑ p ∈ V.domain, V.W p.1 * V.left L p * V.right p| ≤ S.cost := by
  rw [V.expansion L, S.sep.cross_sum]
  exact (abs_add_le ..).trans (add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => off_bound _ S.valid _ _)))

end
end Erdos1057.Dispersion
