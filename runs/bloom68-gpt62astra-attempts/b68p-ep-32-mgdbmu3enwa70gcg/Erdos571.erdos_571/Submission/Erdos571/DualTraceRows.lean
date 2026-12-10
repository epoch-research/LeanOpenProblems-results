import Submission.Erdos571.DualTraceWalk

/-! Row and quadratic-form bounds for the sum of squares of the marked
adjacency matrices. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] [Fintype M] (H : Host V M)

omit [Fintype V] [Fintype M] in
lemma markM_isSymm (c : M) : (markM H c).IsSymm := by
  apply Matrix.IsSymm.ext; intro x y
  simp only [markM, H.G.adj_comm y x, H.symm y x]

omit [Fintype V] [Fintype M] in
lemma markM_nonneg (c : M) (x y : V) : 0 ≤ markM H c x y := by
  simp only [markM]; split <;> norm_num

/-- The matrix `S` in (1). -/
def markSquare : Matrix V V ℝ := ∑ c, (markM H c)^2

lemma markSquare_isSymm : (markSquare H).IsSymm := by
  change (∑ c, (markM H c)^2)ᵀ = _
  rw [Matrix.transpose_sum]
  exact sum_congr rfl fun c _ ↦ ((markM_isSymm H c).pow 2).eq

lemma markSquare_apply (x y : V) :
    markSquare H x y = ∑ c, ∑ z, markM H c x z * markM H c z y := by
  simp only [markSquare, Matrix.sum_apply, sq, Matrix.mul_apply]

lemma markSquare_nonneg (x y : V) : 0 ≤ markSquare H x y := by
  rw [markSquare_apply]; exact sum_nonneg fun c _ ↦ sum_nonneg fun z _ ↦
    mul_nonneg (markM_nonneg H c x z) (markM_nonneg H c z y)

variable {b B : ℕ} {D : ℝ}

omit [Fintype M] in
private lemma mark_row_le (h : Bounded H b B) (c : M) (x : V) :
    ∑ y, markM H c x y ≤ (B:ℝ) := by
  simp only [markM, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h.2 x c

private lemma mark_edge_sum_le (h : Bounded H b B) (x y : V) :
    ∑ c, markM H c x y ≤ if H.G.Adj x y then (b:ℝ) else 0 := by
  by_cases he : H.G.Adj x y
  · simp only [markM, he, true_and, if_true, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_univ_mem]
    exact_mod_cast h.1 x y he
  · simp [markM, he]

/-- The edge-list and marked-star bounds contribute one factor each. -/
theorem markSquare_row_le (h : Bounded H b B) (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) (x : V) :
    ∑ y, markSquare H x y ≤ (b:ℝ)*B*D := by
  calc
    _ = ∑ c, ∑ z, markM H c x z * ∑ y, markM H c z y := by
      simp only [markSquare_apply, mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro c _; rw [sum_comm]
    _ ≤ ∑ c, ∑ z, markM H c x z * B := by
      exact sum_le_sum fun c _ ↦ sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (mark_row_le H h c z) (markM_nonneg H c x z)
    _ = (∑ z, ∑ c, markM H c x z) * B := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ (∑ z, if H.G.Adj x z then (b:ℝ) else 0) * B :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun z _ ↦ mark_edge_sum_le H h x z) (by positivity)
    _ = (b:ℝ)*B*(H.G.degree x) := by
      rw [← sum_filter, ← H.G.neighborFinset_eq_filter]; simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD x) (by positivity)

/-- The symmetric row-sum (Schur) bound on a real quadratic form. -/
lemma quadratic_le_of_row_le {S : Matrix V V ℝ} (hs : S.IsSymm) (hn : ∀ x y, 0 ≤ S x y)
    {C : ℝ} (hr : ∀ x, ∑ y, S x y ≤ C) (v : V → ℝ) :
    ∑ x, ∑ y, v x * S x y * v y ≤ C * ∑ x, v x^2 := by
  have hxy (x y : V) : 2*(v x * S x y * v y) ≤ S x y * v x^2 + S x y * v y^2 := by
    nlinarith only [mul_nonneg (hn x y) (sq_nonneg (v x - v y))]
  have hsum := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) fun y _ ↦ hxy x y
  simp only [← mul_sum, sum_add_distrib] at hsum
  have hflip : (∑ x, ∑ y, S x y * v y^2) = ∑ x, ∑ y, S x y * v x^2 := by
    rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hs.apply x y]
  have hrow : (∑ x, ∑ y, S x y * v x^2) ≤ C * ∑ x, v x^2 := by
    rw [mul_sum]; apply sum_le_sum; intro x _; rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  linarith only [hsum, hflip, hrow]

/-- The second inequality of (1), including the zero-th moment. -/
theorem trace_markSquare_le (h : Bounded H b B) (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) (s : ℕ) :
    (markSquare H * (adjM H)^(2*s)).trace ≤ (b:ℝ)*B*D * W H s := by
  let P := (adjM H)^s
  have hP : P.IsSymm := (adjM_isSymm H).pow s
  calc
    _ = (P * markSquare H * P).trace := by rw [two_mul, pow_add, ← mul_assoc, Matrix.trace_mul_cycle]
    _ = ∑ z, ∑ x, ∑ y, P z x * markSquare H x y * P z y := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul]
      apply sum_congr rfl; intro z _; rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hP.apply z y]
    _ ≤ ∑ z, (b:ℝ)*B*D * ∑ x, P z x ^ 2 := sum_le_sum fun z _ ↦
      quadratic_le_of_row_le (markSquare_isSymm H) (markSquare_nonneg H) (markSquare_row_le H h hD) (P z)
    _ = _ := by rw [← mul_sum, ← adjM_sum_sq H]

end
end E571Work.Dual
