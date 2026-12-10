import FormalConjecturesUtil

/-!
# A bound on a row of signed positive kernels

If the sum of positive semidefinite kernels has nonpositive off-diagonal entries,
no one of its summands can have a large total of squared negative entries in any
one row.  This follows by testing positivity against a weighted row and a point mass.
-/
namespace E126

private def rowPair (A : Finset ℕ) (K : ℕ → ℕ → ℝ) (v w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, v i * K i j * w j

private theorem rowPair_add_left (A : Finset ℕ) (K : ℕ → ℕ → ℝ) (u v w : ℕ → ℝ) :
    rowPair A K (fun i ↦ u i + v i) w = rowPair A K u w + rowPair A K v w := by
  simp only [rowPair, add_mul, Finset.sum_add_distrib]

private theorem rowPair_add_right (A : Finset ℕ) (K : ℕ → ℕ → ℝ) (u v w : ℕ → ℝ) :
    rowPair A K u (fun i ↦ v i + w i) = rowPair A K u v + rowPair A K u w := by
  simp only [rowPair, mul_add, Finset.sum_add_distrib]

private theorem rowPair_of_sum (A S : Finset ℕ) (K : ℕ → ℕ → ℕ → ℝ) (u v : ℕ → ℝ) :
    rowPair A (fun a b ↦ ∑ p ∈ S, K p a b) u v = ∑ p ∈ S, rowPair A (K p) u v := by
  simp only [rowPair, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := S) (t := A)]
  apply Finset.sum_congr rfl; intro a ha
  exact Finset.sum_comm

private theorem rowPair_upper {A : Finset ℕ} {K : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {H : ℝ}
    (hw : ∀ a ∈ A, 0 ≤ w a) (hdiag : ∀ a ∈ A, K a a ≤ H)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → K a b ≤ 0) :
    rowPair A K w w ≤ H * ∑ a ∈ A, (w a)^2 := by
  rw [rowPair, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  calc
    (∑ b ∈ A, w a * K a b * w b) ≤ ∑ b ∈ A, if b = a then H * w a ^ 2 else 0 := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      by_cases hab : b = a
      · subst b
        simp only [if_pos rfl]
        rw [show w a * K a a * w a = K a a * (w a)^2 by ring]
        exact mul_le_mul_of_nonneg_right (hdiag a ha) (sq_nonneg _)
      · simp only [if_neg hab]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hw a ha) (hoff a ha b hb (Ne.symm hab))) (hw b hb)
    _ = _ := by simp [ha]

/-- For any prime-coordinate kernel, the squared negative parts in each column have sum
at most `s * H^2`. Only kernel positivity and the sign of the total off-diagonal are needed. -/
theorem signed_col_bound (A S : Finset ℕ) (K : ℕ → ℕ → ℕ → ℝ) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ p ∈ S, ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ A, ∑ j ∈ A, v i * K p i j * v j)
    (hsymm : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, K p i j = K p j i)
    (hdiag : ∀ p ∈ S, ∀ i ∈ A, K p i i ≤ H)
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (∑ p ∈ S, K p i j) ≤ 0)
    {p b : ℕ} (hp : p ∈ S) (hb : b ∈ A) :
    (∑ a ∈ A, (max 0 (-K p a b)) ^ 2) ≤ S.card * H^2 := by
  classical
  let y := fun a ↦ max 0 (-K p a b)
  let Y := ∑ a ∈ A, (y a)^2
  let t : ℝ := S.card * H
  let v : ℕ → ℝ := fun i ↦ if i = b then t else 0
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨p,hp⟩
  have ht : 0 < t := mul_pos hS hH
  have hdiag' : ∀ i ∈ A, (∑ p ∈ S, K p i i) ≤ t := by
    intro i hi
    exact (Finset.sum_le_sum fun q hq ↦ hdiag q hq i hi).trans_eq (by simp [t])
  have hyy : rowPair A (K p) y y ≤ t * Y := by
    calc
      _ ≤ ∑ q ∈ S, rowPair A (K q) y y :=
        Finset.single_le_sum (f := fun q ↦ rowPair A (K q) y y) (fun q hq ↦ hpos q hq y) hp
      _ = rowPair A (fun i j ↦ ∑ q ∈ S, K q i j) y y := (rowPair_of_sum _ _ _ _ _).symm
      _ ≤ _ := rowPair_upper (fun i _ ↦ le_max_left 0 _) hdiag' hoff
  have hy : ∀ a, y a * K p a b = -(y a)^2 := by
    intro a
    rcases le_total 0 (-K p a b) with h|h
    · simp only [y,max_eq_right h]; ring
    · simp [y,max_eq_left h]
  have hvy : rowPair A (K p) v y = -t * Y := by
    simp only [rowPair, v, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', hb, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hsymm p hp b hb a ha]
    nlinarith [hy a]
  have hyv : rowPair A (K p) y v = -t * Y := by
    simp only [rowPair, v, mul_ite, mul_zero, Finset.sum_ite_eq', hb, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hy a]; ring
  have hvv : rowPair A (K p) v v = t^2 * K p b b := by
    simp [rowPair, v, mul_ite, ite_mul, hb]; ring
  have hquad := hpos p hp (fun i ↦ v i + y i)
  change 0 ≤ rowPair A (K p) (fun i ↦ v i + y i) (fun i ↦ v i + y i) at hquad
  rw [rowPair_add_left, rowPair_add_right, rowPair_add_right, hvv, hvy, hyv] at hquad
  have hyy' : Y ≤ t * H := by
    apply (le_of_mul_le_mul_left (a := t) _ ht)
    nlinarith [mul_le_mul_of_nonneg_left (hdiag p hp b hb) (sq_nonneg t)]
  calc
    _ = Y := rfl
    _ ≤ t * H := hyy'
    _ = _ := by dsimp [t]; ring

/-- If a nonnegative height is bounded by twice the sum of negative parts, its row
has uniformly bounded total squared height. -/
theorem signed_height_row_bound (A S : Finset ℕ) (K : ℕ → ℕ → ℕ → ℝ) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ p ∈ S, ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ A, ∑ j ∈ A, v i * K p i j * v j)
    (hsymm : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, K p i j = K p j i)
    (hdiag : ∀ p ∈ S, ∀ i ∈ A, K p i i ≤ H)
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (∑ p ∈ S, K p i j) ≤ 0)
    {b : ℕ} (hb : b ∈ A) (h : ℕ → ℝ) (hh : ∀ a ∈ A, 0 ≤ h a)
    (hbnd : ∀ a ∈ A, h a / 2 ≤ ∑ p ∈ S, max 0 (-K p a b)) :
    (∑ a ∈ A, (h a)^2) ≤ 4 * (S.card : ℝ)^3 * H^2 := by
  classical
  let s : ℝ := S.card
  let y := fun p a ↦ max 0 (-K p a b)
  have ptwise : ∀ a ∈ A, (h a)^2 ≤ (4*s) * ∑ p ∈ S, (y p a)^2 := by
    intro a ha
    have hy : h a ≤ 2 * ∑ p ∈ S, y p a := by linarith [hbnd a ha]
    have hc : (∑ p ∈ S, y p a)^2 ≤ s * ∑ p ∈ S, (y p a)^2 :=
      sq_sum_le_card_mul_sum_sq
    nlinarith [pow_le_pow_left₀ (hh a ha) hy 2]
  calc
    _ ≤ ∑ a ∈ A, (4*s) * ∑ p ∈ S, (y p a)^2 := Finset.sum_le_sum ptwise
    _ = (4*s) * ∑ p ∈ S, ∑ a ∈ A, (y p a)^2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (4*s) * ∑ _p ∈ S, s * H^2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
        signed_col_bound A S K hH hpos hsymm hdiag hoff hp hb) (by dsimp [s]; positivity)
    _ = _ := by simp [s]; ring

/-- Markov's inequality for the squared row; expressed with the filter used by the
height-triangle endpoint covering lemma. -/
theorem far_count_sq (A : Finset ℕ) (h : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ((A.filter (fun a ↦ L < h a)).card : ℝ) * L^2 ≤ ∑ a ∈ A, (h a)^2 := by
  classical
  let C := A.filter (fun a ↦ L < h a)
  calc
    _ = ∑ a ∈ C, L^2 := by simp [C]
    _ ≤ ∑ a ∈ C, (h a)^2 := Finset.sum_le_sum fun a ha ↦
      pow_le_pow_left₀ hL (Finset.mem_filter.mp ha).2.le 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ ↦ sq_nonneg _)

end E126
