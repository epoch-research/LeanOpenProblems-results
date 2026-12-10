import Mathlib

/-!
# A normalized Cauchy determinant

The determinant of the matrix `2 * x i / (x i + x j)` is the product of
`((x i - x j) / (x i + x j)) ^ 2` over `i < j`.  The proof uses the Schur
complement with first pivot `1`, and works for every finite size, including
size zero.  No distinctness assumption is needed for the identity.
-/

namespace Erdos126Cauchy

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

private def headEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by
    rintro (u | i)
    · cases u
      rfl
    · rfl
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem det_succ_pivot_one {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hA : A 0 0 = 1) :
    A.det = Matrix.det (fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ) := by
  let B : Matrix Unit (Fin n) K := fun _ j => A 0 j.succ
  let C : Matrix (Fin n) Unit K := fun i _ => A i.succ 0
  let D : Matrix (Fin n) (Fin n) K := fun i j => A i.succ j.succ
  have hblock : A.submatrix (headEquiv n) (headEquiv n) =
      Matrix.fromBlocks 1 B C D := by
    ext i j
    rcases i with u | i <;> rcases j with v | j
    · cases u
      cases v
      simpa [headEquiv] using hA
    · rfl
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self (headEquiv n) A, hblock,
    Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [B, C, D, Matrix.sub_apply, Matrix.mul_apply]

private theorem det_mul_rows_columns {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix.det (fun i j => v j * (v i * A i j)) = (∏ i, v i) ^ 2 * A.det := by
  calc
    _ = (∏ i, v i) * Matrix.det (fun i j => v i * A i j) :=
      Matrix.det_mul_row v (fun i j => v i * A i j)
    _ = (∏ i, v i) * ((∏ i, v i) * A.det) :=
      congrArg (fun t => (∏ i, v i) * t) (Matrix.det_mul_column v A)
    _ = _ := by ring

private theorem prod_lt_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ i, ∏ j with i < j, f i j) =
      (∏ j : Fin n, f 0 j.succ) *
        (∏ i : Fin n, ∏ j with i < j, f i.succ j.succ) := by
  simp [Finset.prod_filter, Fin.prod_univ_succ]

section Field

variable {K : Type*} [Field K]

/-- The Schur-complement recurrence for the normalized Cauchy matrix. -/
theorem det_normalized_succ {n : ℕ} (x : Fin (n + 1) → K)
    (hsum : ∀ i j, x i + x j ≠ 0) :
    Matrix.det (fun i j => 2 * x i / (x i + x j)) =
      (∏ j : Fin n, ((x 0 - x j.succ) / (x 0 + x j.succ)) ^ 2) *
        Matrix.det (fun i j : Fin n => 2 * x i.succ / (x i.succ + x j.succ)) := by
  let v : Fin n → K := fun i => (x 0 - x i.succ) / (x 0 + x i.succ)
  have hpivot : 2 * x 0 / (x 0 + x 0) = 1 := by
    simpa only [two_mul] using div_self (hsum 0 0)
  calc
    Matrix.det (fun i j => 2 * x i / (x i + x j)) =
        Matrix.det (fun i j : Fin n => v j *
          (v i * (2 * x i.succ / (x i.succ + x j.succ)))) := by
      rw [det_succ_pivot_one _ hpivot]
      congr 1
      funext i j
      dsimp [v]
      field_simp [hsum]
      ring
    _ = (∏ j : Fin n, ((x 0 - x j.succ) / (x 0 + x j.succ)) ^ 2) *
        Matrix.det (fun i j : Fin n => 2 * x i.succ / (x i.succ + x j.succ)) := by
      calc
        _ = (∏ i, v i) ^ 2 * Matrix.det (fun i j : Fin n =>
              2 * x i.succ / (x i.succ + x j.succ)) := det_mul_rows_columns v _
        _ = _ := by rw [Finset.prod_pow]

/-- The normalized Cauchy determinant identity.  Repeated entries are allowed:
in that case both sides vanish. -/
theorem det_normalized {n : ℕ} (x : Fin n → K)
    (hsum : ∀ i j, x i + x j ≠ 0) :
    Matrix.det (fun i j => 2 * x i / (x i + x j)) =
      ∏ i, ∏ j with i < j, ((x i - x j) / (x i + x j)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_normalized_succ x hsum, prod_lt_succ]
    congr 1
    exact ih (fun i => x i.succ) (fun i j => hsum i.succ j.succ)

/-- Scaling every entry of the normalized Cauchy matrix scales its determinant
by `Q ^ n`.  This equality does not require any nonzero-denominator hypothesis. -/
theorem det_scaled_normalized_eq {n : ℕ} (x : Fin n → K) (Q : K) :
    Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) =
      Q ^ n * Matrix.det (fun i j => 2 * x i / (x i + x j)) := by
  calc
    _ = (Q • (Matrix.of fun i j => 2 * x i / (x i + x j))).det := by congr 1
    _ = _ := by rw [Matrix.det_smul, Fintype.card_fin]; rfl

/-- The normalized Cauchy determinant identity with a common scalar `Q`. -/
theorem det_scaled_normalized {n : ℕ} (x : Fin n → K) (Q : K)
    (hsum : ∀ i j, x i + x j ≠ 0) :
    Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) =
      Q ^ n * ∏ i, ∏ j with i < j, ((x i - x j) / (x i + x j)) ^ 2 := by
  rw [det_scaled_normalized_eq, det_normalized x hsum]

end Field

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The normalized Cauchy determinant formula for positive parameters. -/
theorem det_normalized_of_pos {n : ℕ} (x : Fin n → K) (hpos : ∀ i, 0 < x i) :
    Matrix.det (fun i j => 2 * x i / (x i + x j)) =
      ∏ i, ∏ j with i < j, ((x i - x j) / (x i + x j)) ^ 2 :=
  det_normalized x (fun i j => ne_of_gt (add_pos (hpos i) (hpos j)))

private theorem ratio_sq_lt_one {a b : K} (ha : 0 < a) (hb : 0 < b) :
    ((a - b) / (a + b)) ^ 2 < 1 := by
  rw [div_pow, div_lt_one (sq_pos_of_pos (add_pos ha hb))]
  nlinarith [mul_pos ha hb]

private theorem prod_le_factor {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K)
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1) {i : ι} (hi : i ∈ s) :
    ∏ j ∈ s, f j ≤ f i := by
  simpa only [Finset.prod_singleton] using
    Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr hi) h0
      (fun j hj _ => h1 j hj)

/-- Positivity of the parameters makes the normalized Cauchy determinant nonnegative. -/
theorem det_normalized_nonneg {n : ℕ} (x : Fin n → K) (hpos : ∀ i, 0 < x i) :
    0 ≤ Matrix.det (fun i j => 2 * x i / (x i + x j)) := by
  rw [det_normalized_of_pos x hpos]
  exact Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))

/-- The normalized Cauchy determinant is positive for distinct positive parameters. -/
theorem det_normalized_pos {n : ℕ} (x : Fin n → K) (hpos : ∀ i, 0 < x i)
    (hinj : Function.Injective x) :
    0 < Matrix.det (fun i j => 2 * x i / (x i + x j)) := by
  rw [det_normalized_of_pos x hpos]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  exact sq_pos_of_ne_zero (div_ne_zero
    (sub_ne_zero.mpr (hinj.ne (ne_of_lt hij)))
    (ne_of_gt (add_pos (hpos i) (hpos j))))

/-- The normalized Cauchy determinant is at most one, including in sizes zero and one. -/
theorem det_normalized_le_one {n : ℕ} (x : Fin n → K) (hpos : ∀ i, 0 < x i) :
    Matrix.det (fun i j => 2 * x i / (x i + x j)) ≤ 1 := by
  rw [det_normalized_of_pos x hpos]
  apply Finset.prod_le_one
  · intro i _
    exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  · intro i _
    exact Finset.prod_le_one (fun _ _ => sq_nonneg _)
      (fun j _ => (ratio_sq_lt_one (hpos i) (hpos j)).le)

/-- In size at least two, the normalized Cauchy determinant is strictly less than one.
Distinctness is not necessary for this upper bound. -/
theorem det_normalized_lt_one {n : ℕ} (x : Fin n → K) (hpos : ∀ i, 0 < x i)
    (hn : 2 ≤ n) :
    Matrix.det (fun i j => 2 * x i / (x i + x j)) < 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hlt : i₀ < i₁ := by simp [i₀, i₁]
  let r : Fin n → Fin n → K := fun i j => ((x i - x j) / (x i + x j)) ^ 2
  let P : Fin n → K := fun i => ∏ j with i < j, r i j
  have hr0 : ∀ i j, 0 ≤ r i j := fun _ _ => sq_nonneg _
  have hr1 : ∀ i j, r i j < 1 := fun i j => ratio_sq_lt_one (hpos i) (hpos j)
  have hP0 : ∀ i, 0 ≤ P i := fun i => Finset.prod_nonneg (fun j _ => hr0 i j)
  have hP1 : ∀ i, P i ≤ 1 := fun i =>
    Finset.prod_le_one (fun j _ => hr0 i j) (fun j _ => (hr1 i j).le)
  calc
    Matrix.det (fun i j => 2 * x i / (x i + x j)) = ∏ i, P i :=
      det_normalized_of_pos x hpos
    _ ≤ P i₀ := prod_le_factor Finset.univ P (fun i _ => hP0 i)
      (fun i _ => hP1 i) (Finset.mem_univ i₀)
    _ ≤ r i₀ i₁ := prod_le_factor _ (r i₀) (fun j _ => hr0 i₀ j)
      (fun j _ => (hr1 i₀ j).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hlt⟩)
    _ < 1 := hr1 i₀ i₁

/-- The scalar version of the formula for positive parameters. -/
theorem det_scaled_normalized_of_pos {n : ℕ} (x : Fin n → K) (Q : K)
    (hpos : ∀ i, 0 < x i) :
    Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) =
      Q ^ n * ∏ i, ∏ j with i < j, ((x i - x j) / (x i + x j)) ^ 2 :=
  det_scaled_normalized x Q (fun i j => ne_of_gt (add_pos (hpos i) (hpos j)))

/-- Positive common scaling preserves strict positivity of the determinant. -/
theorem det_scaled_normalized_pos {n : ℕ} (x : Fin n → K) (Q : K)
    (hpos : ∀ i, 0 < x i) (hinj : Function.Injective x) (hQ : 0 < Q) :
    0 < Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) := by
  rw [det_scaled_normalized_eq]
  exact mul_pos (pow_pos hQ n) (det_normalized_pos x hpos hinj)

/-- For size at least two and positive `Q`, the scaled determinant is strictly below `Q ^ n`. -/
theorem det_scaled_normalized_lt_pow {n : ℕ} (x : Fin n → K) (Q : K)
    (hpos : ∀ i, 0 < x i) (hn : 2 ≤ n) (hQ : 0 < Q) :
    Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) < Q ^ n := by
  rw [det_scaled_normalized_eq]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (det_normalized_lt_one x hpos hn) (pow_pos hQ n)

/-- The two strict bounds used after clearing the denominators of a Cauchy matrix. -/
theorem det_scaled_normalized_bounds {n : ℕ} (x : Fin n → K) (Q : K)
    (hpos : ∀ i, 0 < x i) (hinj : Function.Injective x) (hn : 2 ≤ n) (hQ : 0 < Q) :
    0 < Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) ∧
      Matrix.det (fun i j => Q * (2 * x i / (x i + x j))) < Q ^ n :=
  ⟨det_scaled_normalized_pos x Q hpos hinj hQ,
    det_scaled_normalized_lt_pow x Q hpos hn hQ⟩

end OrderedField

end Erdos126Cauchy

