import FormalConjecturesUtil

/-!
# Real matrix capacity

An elementary capacity bound for a finite family of real positive semidefinite
matrices whose sum has nonpositive off-diagonal entries and bounded diagonal.
No arithmetic assumptions on the indexing types are needed.
-/

namespace Erdos126Aux

open scoped BigOperators
open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The real quadratic form associated to a matrix. -/
def matrixQuadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Positive semidefiniteness makes the associated real quadratic form nonnegative. -/
lemma matrixQuadratic_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : ι → ℝ) :
    0 ≤ matrixQuadratic A x := by
  simpa [matrixQuadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
    hA.dotProduct_mulVec_nonneg x

/-- The quadratic form is additive over a finite family of matrices. -/
lemma matrixQuadratic_sum (A : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixQuadratic (∑ p, A p) x = ∑ p, matrixQuadratic (A p) x := by
  simp only [matrixQuadratic, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ p, ∑ j, x i * A p i j * x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- The absolute-value trick bounds the quadratic form by twice the diagonal bound. -/
lemma matrixQuadratic_le_twice_diag_bound {A : Matrix ι ι ℝ} {W : ℝ}
    (hA : A.PosSemidef)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hdiag : ∀ i, A i i ≤ W) (x : ι → ℝ) :
    matrixQuadratic A x ≤ 2 * W * ∑ i, (x i) ^ 2 := by
  classical
  have habs := matrixQuadratic_nonneg hA (fun i => |x i|)
  have hboth : matrixQuadratic A x + matrixQuadratic A (fun i => |x i|) ≤
      2 * W * ∑ i, (x i) ^ 2 := by
    calc
      matrixQuadratic A x + matrixQuadratic A (fun i => |x i|) =
          ∑ i, ∑ j, A i j * (x i * x j + |x i| * |x j|) := by
        simp only [matrixQuadratic, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ i, 2 * W * (x i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        calc
          (∑ j, A i j * (x i * x j + |x i| * |x j|)) ≤
              ∑ j, if j = i then 2 * W * (x i) ^ 2 else 0 := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hij : i = j
            · subst j
              rw [if_pos rfl]
              simp only [← sq, sq_abs]
              nlinarith [mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i))]
            · rw [if_neg (Ne.symm hij)]
              apply mul_nonpos_of_nonpos_of_nonneg (hoff i j hij)
              have h := neg_abs_le (x i * x j)
              rw [abs_mul] at h
              linarith
          _ = 2 * W * (x i) ^ 2 := by simp
      _ = 2 * W * ∑ i, (x i) ^ 2 := by rw [Finset.mul_sum]
  linarith

/-- Cauchy--Schwarz for one coordinate of a positive semidefinite matrix. -/
lemma matrixQuadratic_coordinate_sq_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (i : ι) (x : ι → ℝ) :
    (∑ j, A i j * x j) ^ 2 ≤ A i i * matrixQuadratic A x := by
  classical
  let : SeminormedAddCommGroup (ι → ℝ) := A.toSeminormedAddCommGroup hA
  let : InnerProductSpace ℝ (ι → ℝ) := A.toInnerProductSpace hA
  have h := real_inner_mul_inner_self_le (Pi.single i (1 : ℝ)) x
  change ((A *ᵥ x) ⬝ᵥ star (Pi.single i (1 : ℝ))) *
      ((A *ᵥ x) ⬝ᵥ star (Pi.single i (1 : ℝ))) ≤
      ((A *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ star (Pi.single i (1 : ℝ))) *
      ((A *ᵥ x) ⬝ᵥ star x) at h
  simp only [star_trivial, dotProduct_single_one, mulVec_single_one, col_apply] at h
  simpa [matrixQuadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    sq, mul_assoc, mul_left_comm, mul_comm] using h

/-- A uniform quadratic-form bound controls the squared norm of each row. -/
lemma posSemidef_row_sq_le {A : Matrix ι ι ℝ} {B : ℝ}
    (hA : A.PosSemidef) (hB : 0 ≤ B)
    (hbound : ∀ x : ι → ℝ, matrixQuadratic A x ≤ B * ∑ j, (x j) ^ 2)
    (i : ι) :
    ∑ j, (A i j) ^ 2 ≤ B * A i i := by
  let r : ℝ := ∑ j, (A i j) ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  have hdiag : 0 ≤ A i i := hA.diag_nonneg
  have hcs : r ^ 2 ≤ A i i * matrixQuadratic A (A i) := by
    simpa only [r, sq] using matrixQuadratic_coordinate_sq_le hA i (A i)
  have hq : matrixQuadratic A (A i) ≤ B * r := hbound (A i)
  have hprod := mul_le_mul_of_nonneg_left hq hdiag
  change r ≤ B * A i i
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · rw [← hr0]
    exact mul_nonneg hB hdiag
  · apply (mul_le_mul_iff_right₀ hrpos).mp
    nlinarith [hcs, hprod]

/-- Strong row capacity: the total squared row mass is at most `2 W` times
its diagonal entry in the sum matrix. Symmetry is included in `PosSemidef`. -/
theorem matrix_row_capacity_le (Kp : κ → Matrix ι ι ℝ) {W : ℝ}
    (hPSD : ∀ p, (Kp p).PosSemidef) (hW : 0 ≤ W)
    (hoff : ∀ i j, i ≠ j → (∑ p, Kp p) i j ≤ 0)
    (hdiag : ∀ i, (∑ p, Kp p) i i ≤ W) (i : ι) :
    ∑ p, ∑ j, (Kp p i j) ^ 2 ≤ 2 * W * (∑ p, Kp p) i i := by
  classical
  have hsum : (∑ p, Kp p).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun p _ => hPSD p)
  have hbound (p : κ) (x : ι → ℝ) :
      matrixQuadratic (Kp p) x ≤ (2 * W) * ∑ j, (x j) ^ 2 := by
    calc
      matrixQuadratic (Kp p) x ≤ matrixQuadratic (∑ q, Kp q) x := by
        rw [matrixQuadratic_sum]
        exact Finset.single_le_sum (fun q _ => matrixQuadratic_nonneg (hPSD q) x)
          (Finset.mem_univ p)
      _ ≤ (2 * W) * ∑ j, (x j) ^ 2 :=
        matrixQuadratic_le_twice_diag_bound hsum hoff hdiag x
  calc
    (∑ p, ∑ j, (Kp p i j) ^ 2) ≤ ∑ p, (2 * W) * Kp p i i := by
      apply Finset.sum_le_sum
      intro p _
      exact posSemidef_row_sq_le (hPSD p) (by positivity) (hbound p) i
    _ = 2 * W * (∑ p, Kp p) i i := by
      simp only [Matrix.sum_apply, Finset.mul_sum]

/-- Uniform real matrix capacity bound. -/
theorem matrix_row_capacity (Kp : κ → Matrix ι ι ℝ) {W : ℝ}
    (hPSD : ∀ p, (Kp p).PosSemidef) (hW : 0 ≤ W)
    (hoff : ∀ i j, i ≠ j → (∑ p, Kp p) i j ≤ 0)
    (hdiag : ∀ i, (∑ p, Kp p) i i ≤ W) (i : ι) :
    ∑ p, ∑ j, (Kp p i j) ^ 2 ≤ 2 * W ^ 2 := by
  calc
    (∑ p, ∑ j, (Kp p i j) ^ 2) ≤ 2 * W * (∑ p, Kp p) i i :=
      matrix_row_capacity_le Kp hPSD hW hoff hdiag i
    _ ≤ 2 * W * W := mul_le_mul_of_nonneg_left (hdiag i) (by positivity)
    _ = 2 * W ^ 2 := by ring

/-- Taking the negative part cannot increase the square of a real number. -/
lemma negPart_sq_le_sq (a : ℝ) : (max (-a) 0) ^ 2 ≤ a ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right (by linarith : -a ≤ 0)]
    simpa using sq_nonneg a
  · rw [max_eq_left (by linarith : 0 ≤ -a), neg_sq]

/-- Scalar Cauchy--Schwarz reduction, independent of any matrix assumptions.
A nonnegative row bounded by twice a sum of negative parts has square mass
bounded by four times the number of summands times their total square mass. -/
lemma sum_sq_le_four_card_mul_sum_sq (a : κ → ι → ℝ) (r : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j)
    (hle : ∀ j, r j ≤ 2 * ∑ p, max (-a p j) 0) :
    ∑ j, (r j) ^ 2 ≤ 4 * (Fintype.card κ : ℝ) * ∑ p, ∑ j, (a p j) ^ 2 := by
  have hpoint (j : ι) :
      (r j) ^ 2 ≤ 4 * (Fintype.card κ : ℝ) * ∑ p, (a p j) ^ 2 := by
    have hcs : (∑ p, max (-a p j) 0) ^ 2 ≤
        (Fintype.card κ : ℝ) * ∑ p, (max (-a p j) 0) ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun p : κ => max (-a p j) 0))
    have hneg : (∑ p, (max (-a p j) 0) ^ 2) ≤ ∑ p, (a p j) ^ 2 :=
      Finset.sum_le_sum fun p _ => negPart_sq_le_sq (a p j)
    calc
      (r j) ^ 2 ≤ (2 * ∑ p, max (-a p j) 0) ^ 2 :=
        pow_le_pow_left₀ (hr j) (hle j) 2
      _ = 4 * (∑ p, max (-a p j) 0) ^ 2 := by ring
      _ ≤ 4 * ((Fintype.card κ : ℝ) * ∑ p, (max (-a p j) 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 4 * (Fintype.card κ : ℝ) * ∑ p, (max (-a p j) 0) ^ 2 := by ring
      _ ≤ 4 * (Fintype.card κ : ℝ) * ∑ p, (a p j) ^ 2 :=
        mul_le_mul_of_nonneg_left hneg (by positivity)
  calc
    (∑ j, (r j) ^ 2) ≤ ∑ j, 4 * (Fintype.card κ : ℝ) * ∑ p, (a p j) ^ 2 :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = 4 * (Fintype.card κ : ℝ) * ∑ j, ∑ p, (a p j) ^ 2 := by
      rw [Finset.mul_sum]
    _ = 4 * (Fintype.card κ : ℝ) * ∑ p, ∑ j, (a p j) ^ 2 := by
      rw [Finset.sum_comm]

/-- Capacity for a nonnegative comparison matrix bounded by the negative parts
of a PSD family. The comparison is assumed for every entry, including the diagonal;
thus no separate zero-diagonal assumption is required. -/
theorem matrix_row_capacity_of_le_negPart
    (Kp : κ → Matrix ι ι ℝ) (R : Matrix ι ι ℝ) {W : ℝ}
    (hPSD : ∀ p, (Kp p).PosSemidef) (hW : 0 ≤ W)
    (hoff : ∀ i j, i ≠ j → (∑ p, Kp p) i j ≤ 0)
    (hdiag : ∀ i, (∑ p, Kp p) i i ≤ W)
    (hR : ∀ i j, 0 ≤ R i j)
    (hRle : ∀ i j, R i j ≤ 2 * ∑ p, max (-Kp p i j) 0) (i : ι) :
    ∑ j, (R i j) ^ 2 ≤ 8 * (Fintype.card κ : ℝ) * W ^ 2 := by
  calc
    (∑ j, (R i j) ^ 2) ≤
        4 * (Fintype.card κ : ℝ) * ∑ p, ∑ j, (Kp p i j) ^ 2 :=
      sum_sq_le_four_card_mul_sum_sq (fun p j => Kp p i j) (R i) (hR i) (hRle i)
    _ ≤ 4 * (Fintype.card κ : ℝ) * (2 * W ^ 2) :=
      mul_le_mul_of_nonneg_left (matrix_row_capacity Kp hPSD hW hoff hdiag i)
        (by positivity)
    _ = 8 * (Fintype.card κ : ℝ) * W ^ 2 := by ring

end Erdos126Aux
