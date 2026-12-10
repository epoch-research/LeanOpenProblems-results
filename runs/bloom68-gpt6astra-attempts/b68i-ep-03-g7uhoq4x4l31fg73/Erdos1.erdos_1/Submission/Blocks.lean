import Submission.TreeMatrix
import Submission.Walk
import Submission.Approximation

/-!
# Products of separated-height blocks

Tree blocks have normalized determinant less than three quarters. Their
nonzero ternary rows have a single prescribed height. Successively choosing
that height larger than all preceding heights prevents cancellation in the
balancing coordinate, while the normalized determinants multiply.
-/

open Matrix
open scoped BigOperators

namespace DSSCounterexample

private def HeightControl {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℤ) (R : ℤ) : Prop :=
  ∀ v : ι → ℤ, Ternary (vecMul v M) →
    |∑ i, vecMul v M i| ≤ R ∧ (|∑ i, vecMul v M i| ≤ 1 → v = 0)

private theorem control_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℤ) (R : ℤ) (e : κ ≃ ι) (hc : HeightControl M R) :
    HeightControl (M.submatrix e e) R := by
  intro v hv
  have he : vecMul v (M.submatrix e e) = (vecMul (v ∘ e.symm) M) ∘ e :=
    Matrix.submatrix_vecMul_equiv M v e e
  have hv' : Ternary (vecMul (v ∘ e.symm) M) := by
    intro i
    simpa only [he, Function.comp_apply, Equiv.apply_symm_apply] using hv (e.symm i)
  have hs : (∑ i, vecMul v (M.submatrix e e) i) = ∑ i, vecMul (v ∘ e.symm) M i := by
    rw [he]
    exact e.sum_comp _
  obtain ⟨hb, hz⟩ := hc _ hv'
  refine ⟨hs ▸ hb, ?_⟩
  intro h
  have hzero := hz (hs ▸ h)
  ext i
  simpa using congrFun hzero (e i)

private theorem control_blocks {d e : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (N : Matrix (Fin e) (Fin e) ℤ)
    (R : ℤ) (hR : 0 ≤ R) (hc : HeightControl M R)
    (hn : ∀ v : Fin e → ℤ, Ternary (vecMul v N) →
      v = 0 ∨ (∑ i, vecMul v N i) = R + 4 ∨
        (∑ i, vecMul v N i) = -(R + 4)) :
    HeightControl (Matrix.fromBlocks M 0 0 N) (R + (R + 4)) := by
  intro v hv
  have he : vecMul v (Matrix.fromBlocks M 0 0 N) =
      Sum.elim (vecMul (v ∘ Sum.inl) M) (vecMul (v ∘ Sum.inr) N) := by
    simp [Matrix.vecMul_fromBlocks]
  have hp : Ternary (vecMul (v ∘ Sum.inl) M) := by
    intro i
    simpa [he] using hv (Sum.inl i)
  have hq : Ternary (vecMul (v ∘ Sum.inr) N) := by
    intro i
    simpa [he] using hv (Sum.inr i)
  have hs : (∑ i, vecMul v (Matrix.fromBlocks M 0 0 N) i) =
      (∑ i, vecMul (v ∘ Sum.inl) M i) + (∑ i, vecMul (v ∘ Sum.inr) N i) := by
    simp [he, Fintype.sum_sum_type]
  obtain ⟨hb, hz⟩ := hc _ hp
  have hh := hn _ hq
  have hqb : |∑ i, vecMul (v ∘ Sum.inr) N i| ≤ R + 4 := by
    rcases hh with hzero | hplus | hminus
    · simp [hzero]; omega
    · rw [hplus, abs_of_nonneg (by omega)]
    · rw [hminus, abs_neg, abs_of_nonneg (by omega)]
  constructor
  · rw [hs]
    exact (abs_add_le _ _).trans (add_le_add hb hqb)
  · intro hsmall
    rw [hs] at hsmall
    rcases hh with hzero | hplus | hminus
    · have hleft : v ∘ Sum.inl = 0 := hz (by simpa [hzero] using hsmall)
      ext i
      cases i with
      | inl i => exact congrFun hleft i
      | inr i => exact congrFun hzero i
    · rw [hplus] at hsmall
      have hb' := abs_le.mp hb
      have hs' := abs_le.mp hsmall
      omega
    · rw [hminus] at hsmall
      have hb' := abs_le.mp hb
      have hs' := abs_le.mp hsmall
      omega

private theorem matrices (k : ℕ) :
    ∃ d : ℕ, ∃ R : ℤ, ∃ M : Matrix (Fin d) (Fin d) ℤ,
      k ≤ d ∧ 0 ≤ R ∧ M.det ≠ 0 ∧
      |(M.det : ℝ)| ≤ (3 / 4 : ℝ) ^ k * (2 : ℝ) ^ d ∧ HeightControl M R := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 0, 0, by omega, by omega, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro v hv
      refine ⟨by simp, fun _ => ?_⟩
      ext i
      exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨d, R, M, hkd, hR, hdet, hbound, hc⟩ := ih
    obtain ⟨t, ht, hmass⟩ := exists_good_tree (R + 4 - 1) (by omega)
    obtain ⟨e, he, N, hNdet, hNbound, hN⟩ := tree_matrix t (R + 4) ht
    have hmass' : (1 / 2 : ℝ) < (t.mass : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr hmass
    have hNb : |(N.det : ℝ)| ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ e := by
      rw [hNbound]
      have hp : 0 < (2 : ℝ) ^ e := by positivity
      nlinarith
    let B : Matrix (Fin d ⊕ Fin e) (Fin d ⊕ Fin e) ℤ := Matrix.fromBlocks M 0 0 N
    let f : Fin (d + e) ≃ Fin d ⊕ Fin e := finSumFinEquiv.symm
    let P : Matrix (Fin (d + e)) (Fin (d + e)) ℤ := B.submatrix f f
    have hPdet : P.det = M.det * N.det := by
      rw [show P.det = B.det from Matrix.det_submatrix_equiv_self f B]
      exact Matrix.det_fromBlocks_zero₂₁ M 0 N
    refine ⟨d + e, R + (R + 4), P, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hPdet]
      exact mul_ne_zero hdet hNdet
    · rw [hPdet, Int.cast_mul, abs_mul]
      calc
        |(M.det : ℝ)| * |(N.det : ℝ)| ≤
            ((3 / 4 : ℝ) ^ k * (2 : ℝ) ^ d) * ((3 / 4 : ℝ) * (2 : ℝ) ^ e) :=
          mul_le_mul hbound hNb (abs_nonneg _) (by positivity)
        _ = (3 / 4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (d + e) := by
          rw [pow_succ, pow_add]
          ring
    · exact control_reindex B _ f (control_blocks M N R hR hc hN)

private theorem controlled_augment {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (R : ℤ) (hc : HeightControl M R) : NoSmallRow (augment M) := by
  intro v hv
  have ht : Ternary (vecMul v M) := by
    intro i
    simpa [Matrix.vecMul, dotProduct, augment] using hv i.succ
  have hh : vecMul v (augment M) 0 = -(∑ j, vecMul v M j) := by
    simp only [Matrix.vecMul, dotProduct, augment, Fin.cons_zero, mul_neg,
      Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  exact (hc v ht).2 (by simpa [hh] using hv 0)

/-- Balanced integral row lattices can have arbitrarily small normalized determinant. -/
theorem small_matrix (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ ∃ M : Matrix (Fin d) (Fin d) ℤ,
      M.det ≠ 0 ∧ NoSmallRow (augment M) ∧ |(M.det : ℝ)| / (2 : ℝ) ^ (d+1) < δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨d, R, M, hkd, hR, hdet, hbound, hc⟩ := matrices (k+1)
  refine ⟨d, by omega, M, hdet, controlled_augment M R hc, ?_⟩
  apply (div_lt_iff₀ (by positivity)).mpr
  have hp : (3 / 4 : ℝ) ^ (k+1) < δ := by
    rw [pow_succ]
    have hn : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    nlinarith
  have hm := mul_lt_mul_of_pos_right hp (show (0 : ℝ) < 2 ^ d by positivity)
  rw [pow_succ]
  have hh := mul_pos hδ (show (0 : ℝ) < 2 ^ d by positivity)
  nlinarith

/-- Counterexamples to every proposed positive uniform exponential constant. -/
theorem counterexamples (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∃ A : Finset ℕ, SumDistinct A N ∧ N ≠ 0 ∧
      (N : ℝ) < C * (2 : ℝ) ^ A.card := by
  obtain ⟨d, hd, M, hdet, hav, hb⟩ := small_matrix (C / 2) (by positivity)
  obtain ⟨N, A, hA, hN, hlt⟩ := approximate_matrix d hd M hdet hav (C/2) (by positivity)
  refine ⟨N, A, hA, hN, hlt.trans ?_⟩
  apply mul_lt_mul_of_pos_right _ (by positivity)
  linarith

end DSSCounterexample
