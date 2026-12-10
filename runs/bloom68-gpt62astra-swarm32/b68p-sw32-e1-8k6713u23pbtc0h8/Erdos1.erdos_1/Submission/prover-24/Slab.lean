import FormalConjecturesUtil

/-!
# Combining protected blocks

A protected block has the property that any nonzero input with ternary output has
large output sum in absolute value. Taking a direct sum of blocks of increasingly
large protection preserves protection while multiplying the relative determinants.
-/

namespace ErdosOne

open Matrix
open scoped BigOperators Matrix

/-- A lower bound on the total charge of every nontrivial ternary output. -/
def GapBlock {I : Type*} [Fintype I] (M : Matrix I I ℤ) (q : ℕ) : Prop :=
  ∀ z : I → ℤ, (∀ i, |(M *ᵥ z) i| ≤ 1) → z = 0 ∨ (q : ℤ) ≤ |∑ i, (M *ᵥ z) i|

/-- Changing the indexing of a block preserves its gap. -/
theorem GapBlock.submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    {M : Matrix I I ℤ} {q : ℕ} (hM : GapBlock M q) (e : J ≃ I) :
    GapBlock (M.submatrix e e) q := by
  classical
  intro z hz
  simp only [Matrix.submatrix_mulVec_equiv, Function.comp_apply] at hz ⊢
  rcases hM (z ∘ e.symm) (fun i => by simpa using hz (e.symm i)) with h | h
  · left
    funext j
    simpa using congrFun h (e j)
  · right
    simpa only [e.sum_comp (M *ᵥ (z ∘ e.symm))] using h

/-- A new protected block cannot cancel the sum contributed by earlier blocks if its
protection exceeds their number of rows by the desired gap. -/
theorem GapBlock.fromBlocks {I J : Type*} [Fintype I] [Fintype J]
    {M : Matrix I I ℤ} {B : Matrix J J ℤ} {q : ℕ}
    (hM : GapBlock M q) (hB : GapBlock B (Fintype.card I + q)) :
    GapBlock (Matrix.fromBlocks M 0 0 B) q := by
  classical
  intro z hz
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hmul : Matrix.fromBlocks M 0 0 B *ᵥ z = Sum.elim (M *ᵥ x) (B *ᵥ y) := by
    simp [Matrix.fromBlocks_mulVec, x, y]
  have hx : ∀ i, |(M *ᵥ x) i| ≤ 1 := fun i => by simpa [hmul] using hz (.inl i)
  have hy : ∀ i, |(B *ᵥ y) i| ≤ 1 := fun i => by simpa [hmul] using hz (.inr i)
  have hsum : (∑ i, ((Matrix.fromBlocks M 0 0 B) *ᵥ z) i) =
      (∑ i, (M *ᵥ x) i) + ∑ i, (B *ᵥ y) i := by simp [hmul, Fintype.sum_sum_type]
  rw [hsum]
  rcases hB y hy with hy0 | hbig
  · rw [hy0, Matrix.mulVec_zero]
    simpa only [Pi.zero_apply, Finset.sum_const_zero, add_zero] using
      (hM x hx).imp_left (fun hx0 => by
        funext i
        cases i with
        | inl j => exact congrFun hx0 j
        | inr j => exact congrFun hy0 j)
  · right
    have hsmall : |∑ i, (M *ᵥ x) i| ≤ (Fintype.card I : ℤ) := by
      calc
        _ ≤ ∑ i, |(M *ᵥ x) i| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _ : I, (1 : ℤ) := Finset.sum_le_sum fun i _ => hx i
        _ = (Fintype.card I : ℤ) := by simp
    have htri := abs_sub_abs_le_abs_sub (∑ i, (B *ᵥ y) i) (-(∑ i, (M *ᵥ x) i))
    rw [abs_neg, sub_neg_eq_add, add_comm (∑ i, (B *ᵥ y) i)] at htri
    push_cast at hbig
    linarith

private theorem blocks_pow
    (H : ∀ h : ℕ, ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), 0 < M.det ∧
      (M.det : ℚ) ≤ (7 / 8 : ℚ) * 2 ^ n ∧ GapBlock M h)
    (k : ℕ) : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), 0 < M.det ∧
      (M.det : ℚ) ≤ (7 / 8 : ℚ) ^ k * 2 ^ n ∧ GapBlock M 2 := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro z hz
      exact Or.inl (Subsingleton.elim _ _)
  | succ k ih =>
    rcases ih with ⟨n, A, hA, hAb, hAg⟩
    rcases H (n + 2) with ⟨m, B, hB, hBb, hBg⟩
    let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
    let M := (Matrix.fromBlocks A 0 0 B).submatrix e e
    have hd : M.det = A.det * B.det := by
      change ((Matrix.fromBlocks A 0 0 B).submatrix e e).det = _
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    refine ⟨n + m, M, ?_, ?_, ?_⟩
    · rw [hd]
      positivity
    · rw [hd, Int.cast_mul]
      calc
        _ ≤ ((7 / 8 : ℚ) ^ k * 2 ^ n) * ((7 / 8 : ℚ) * 2 ^ m) := by
          gcongr
        _ = _ := by rw [pow_succ, pow_add]; ring
    · exact (hAg.fromBlocks (by simpa using hBg)).submatrix_equiv e

/-- A family of protected blocks with determinant saving `7/8` and unbounded charge
protection gives square integer matrices of arbitrarily small relative determinant,
whose ternary outputs in the balanced slab are all trivial. -/
theorem slab_assembly
    (H : ∀ h : ℕ, ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), 0 < M.det ∧
      (M.det : ℚ) ≤ (7 / 8 : ℚ) * 2 ^ n ∧
      ∀ z : Fin n → ℤ, (∀ i, |(M *ᵥ z) i| ≤ 1) →
        z = 0 ∨ (h : ℤ) ≤ |∑ i, (M *ᵥ z) i|)
    (C : ℝ) (hC : 0 < C) :
    ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ), 0 < M.det ∧
      (M.det : ℝ) < C * (2 : ℝ) ^ d ∧
      ∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ z) i| < 2) → |∑ i, (M *ᵥ z) i| < 2 → z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (7 / 8 : ℝ) ^ k < C := exists_pow_lt_of_lt_one hC (by norm_num)
  obtain ⟨d, M, hMd, hMb, hMg⟩ := blocks_pow H k
  refine ⟨d, M, hMd, ?_, ?_⟩
  · have h' : (M.det : ℝ) ≤ (7 / 8 : ℝ) ^ k * 2 ^ d := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hMb
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at hcast
      exact hcast
    exact lt_of_le_of_lt h' (mul_lt_mul_of_pos_right hk (by positivity))
  · intro z hz hsum
    rcases hMg z (fun i => by have := hz i; omega) with h | h
    · exact h
    · norm_num at h
      omega

end ErdosOne
