import Submission.SecondBound

/-! # First dispersion and its diagonal

Each row `(m,q)` contains the column `n` only if `m*n ≡ 1 (mod q)`.
The left kernel is supplied in factored form, with a label `r` to
absorb; the right kernel need not split.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

structure Rows where
  M : Finset ℤ
  Q : Finset ℤ
  N : Finset ℤ
  Y : Finset ℤ
  β : ℤ → ℝ
  J : ℤ → ℝ
  W : ℤ → ℝ

structure SplitLabel where
  R : Finset ℤ
  X : Finset ℤ
  γ : ℤ → ℝ
  I : ℤ → ℝ

variable (V : Rows) (L : SplitLabel)

def Rows.domain := V.M ×ˢ V.Q

def Rows.right (p : Pair) : ℝ :=
  ∑ n ∈ V.N, ∑ y ∈ V.Y, if p.1 * n = p.2 * y + 1 then V.β n * V.J y else 0

def Rows.left (p : Pair) : ℝ :=
  ∑ n ∈ V.N, ∑ r ∈ L.R, ∑ x ∈ L.X,
    if p.1 * n = p.2 * (r*x) + 1 then V.β n * L.γ r * L.I x else 0

def Rows.columns := ((V.N ×ˢ V.N) ×ˢ L.R) ×ˢ V.Q

def Rows.pairs := L.X ×ˢ V.Y

def Rows.coeff (u : Outer) : ℝ := V.β u.1.1.1 * V.β u.1.1.2 * L.γ u.1.2

def Rows.val (z : Pair) : ℝ := L.I z.1 * V.J z.2

def Rows.cross (u : Outer) : ℝ :=
  ∑ z ∈ V.pairs L, ∑ m ∈ V.M,
    if rowMatch m u.2 u.1 z then V.W m * V.coeff L u * V.val L z else 0

def Rows.distinct := (V.columns L).filter fun u => u.1.1.1 ≠ u.1.1.2

def Rows.diagonal := ∑ u ∈ V.columns L with u.1.1.1 = u.1.1.2, V.cross L u

lemma Rows.product (m q : ℤ) :
    V.W m * V.left L (m,q) * V.right (m,q) =
    ∑ d ∈ V.N, ∑ c ∈ V.N, ∑ r ∈ L.R, ∑ x ∈ L.X, ∑ y ∈ V.Y,
      if rowMatch m q ((d,c),r) (x,y) then
        V.W m * V.coeff L (((d,c),r),q) * V.val L (x,y) else 0 := by
  unfold left right
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [mul_sum, sum_mul]
  -- Move the y-sum inside the label and x-sums.
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : m*d = q*(r*x)+1 <;> by_cases k : m*c = q*y+1 <;>
    simp [h,k,rowMatch,coeff,val] 
  ring

/-- The diagonal is taken before any splitting of the row cutoff or grouping
by the second key. -/
theorem Rows.expansion :
    (∑ p ∈ V.domain, V.W p.1 * V.left L p * V.right p) =
      V.diagonal L + ∑ u ∈ V.distinct L, V.cross L u := by
  unfold Rows.domain diagonal distinct
  simp only [ne_eq]
  rw [sum_filter_add_sum_filter_not]
  unfold columns
  rw [sum_product_right,sum_product_right]
  refine sum_congr rfl fun q _ => ?_
  simp only [Rows.product,sum_product,cross,pairs]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

end
end Erdos1057.Dispersion
