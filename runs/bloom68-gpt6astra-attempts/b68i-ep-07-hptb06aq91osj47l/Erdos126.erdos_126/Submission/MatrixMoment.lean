import Submission.Basic

/-! A second-moment bound for configurations, via the sum of their PSD kernels. -/

open scoped BigOperators Matrix

namespace Erdos126Proof.Configuration

variable {I P : Type*} [Fintype I] [Fintype P]

/-- For a real Hermitian matrix, the trace of its square is its squared
Frobenius norm. -/
private lemma trace_square_eq_sum_sq (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsym : A j i = A i j := by simpa using hA.apply i j
  rw [hsym, sq]

/-- The all-ones quadratic form controls the sum of the negative
 off-diagonal entries. We combine this with the entrywise square bounds. -/
private lemma psd_trace_square_le_of_entries (A : Matrix I I ℝ)
    (hA : A.PosSemidef) (D T : ℝ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hdiag : ∀ i, A i i ≤ T)
    (hoff : ∀ i j, i ≠ j → -D ≤ A i j ∧ A i j ≤ 0) :
    (A * A).trace ≤ (Fintype.card I : ℝ) * (T ^ 2 + D * T) := by
  classical
  have hentry : ∀ i j, A i j ^ 2 + D * A i j ≤
      if i = j then T ^ 2 + D * T else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hnonneg : 0 ≤ A i i := hA.diag_nonneg
      have hsquare : A i i ^ 2 ≤ T ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hdiag i)) (add_nonneg hT hnonneg)]
      exact add_le_add hsquare (mul_le_mul_of_nonneg_left (hdiag i) hD)
    · rw [if_neg hij]
      obtain ⟨hlower, hupper⟩ := hoff i j hij
      have := mul_nonpos_of_nonpos_of_nonneg hupper
        (show 0 ≤ A i j + D by linarith)
      nlinarith
  have hsum : (∑ i, ∑ j, A i j ^ 2) + D * (∑ i, ∑ j, A i j) ≤
      (Fintype.card I : ℝ) * (T ^ 2 + D * T) := by
    calc
      _ = ∑ i, ∑ j, (A i j ^ 2 + D * A i j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (if i = j then T ^ 2 + D * T else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp [mul_add]
  have hones : 0 ≤ ∑ i, ∑ j, A i j := by
    simpa [dotProduct, Matrix.mulVec] using
      hA.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  rw [trace_square_eq_sum_sq A hA.isHermitian]
  exact (le_add_of_nonneg_right (mul_nonneg hD hones)).trans hsum

private lemma negative_valuation_le_distance (C : Configuration I P) (p : P) (i j : I) :
    max (-C.valuation p i j) 0 ≤ C.distance i j := by
  rw [C.distance_eq_sum]
  exact Finset.single_le_sum (fun q _ => le_max_right (-C.valuation q i j) 0)
    (Finset.mem_univ p)

/-- Cauchy--Schwarz for the negative valuation parts, followed by the
Frobenius norm identity for each local kernel. -/
private lemma moment_le_card_mul_sum_trace (C : Configuration I P) :
    C.moment ≤ (Fintype.card P : ℝ) *
      ∑ p, (C.kernel p * C.kernel p).trace := by
  classical
  have hentry : ∀ i j, C.distance i j ^ 2 ≤
      (Fintype.card P : ℝ) * ∑ p, C.kernel p i j ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [C.distance_self, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [C.distance_eq_sum]
      calc
        _ ≤ (Fintype.card P : ℝ) * ∑ p, (max (-C.valuation p i j) 0) ^ 2 := by
          simpa using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : P => (1 : ℝ))
              (fun p => max (-C.valuation p i j) 0)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.sum_le_sum
          intro p _
          by_cases hneg : C.valuation p i j < 0
          · rw [C.kernel_of_neg p i j hij hneg,
              max_eq_left (by linarith : 0 ≤ -C.valuation p i j), neg_sq]
          · rw [max_eq_right (by linarith : -C.valuation p i j ≤ 0)]
            simpa using sq_nonneg (C.kernel p i j)
  calc
    C.moment ≤ ∑ i, ∑ j, (Fintype.card P : ℝ) * ∑ p, C.kernel p i j ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (Fintype.card P : ℝ) * (∑ i, ∑ j, ∑ p, C.kernel p i j ^ 2) := by
      simp only [Finset.mul_sum]
    _ = (Fintype.card P : ℝ) * ∑ p, (C.kernel p * C.kernel p).trace := by
      congr 1
      simp_rw [trace_square_eq_sum_sq _ (C.kernel_psd _).isHermitian]
      calc
        _ = ∑ i, ∑ p, ∑ j, C.kernel p i j ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm

/-- Nonnegative cross traces show that adding PSD kernels increases the
sum of their squared Frobenius norms. -/
private lemma sum_trace_square_le_trace_sum_square
    (A : P → Matrix I I ℝ) (hA : ∀ p, (A p).PosSemidef) :
    (∑ p, (A p * A p).trace) ≤ ((∑ p, A p) * (∑ p, A p)).trace := by
  classical
  calc
    _ ≤ ∑ p, ∑ q, (A p * A q).trace := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.single_le_sum
        (fun q _ => psd_trace_mul_nonneg (A p) (A q) (hA p) (hA q))
        (Finset.mem_univ p)
    _ = _ := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_comm

/-- The second distance moment is controlled by the number of local
kernels and a uniform distance bound. No nonemptiness assumptions are needed. -/
theorem moment_bound (C : Configuration I P) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ i j, C.distance i j ≤ D) :
    C.moment ≤ (Fintype.card I : ℝ) * (Fintype.card P : ℝ) ^ 2 *
      ((Fintype.card P : ℝ) + 1) * D ^ 2 := by
  classical
  let r : ℝ := Fintype.card P
  let K : Matrix I I ℝ := ∑ p, C.kernel p
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hKpsd : K.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun p _ => C.kernel_psd p)
  have hdiag : ∀ i, K i i ≤ r * D := by
    intro i
    calc
      K i i = ∑ p, C.kernel p i i := by simp only [K, Matrix.sum_apply]
      _ ≤ ∑ _p : P, D := by
        apply Finset.sum_le_sum
        intro p _
        exact C.kernel_diag_le p D hD
          (fun j k _ => (negative_valuation_le_distance C p j k).trans (hbound j k)) i
      _ = r * D := by simp [r]
  have hoff : ∀ i j, i ≠ j → -D ≤ K i j ∧ K i j ≤ 0 := by
    intro i j hij
    have hlower : -C.distance i j ≤ K i j := by
      rw [C.distance_eq_sum, ← Finset.sum_neg_distrib]
      simp only [K, Matrix.sum_apply]
      apply Finset.sum_le_sum
      intro p _
      by_cases hneg : C.valuation p i j < 0
      · rw [C.kernel_of_neg p i j hij hneg,
          max_eq_left (by linarith : 0 ≤ -C.valuation p i j), neg_neg]
      · exact (neg_nonpos.mpr (le_max_right _ _)).trans
          (C.kernel_of_nonneg p i j hij (le_of_not_gt hneg)).1
    have hupper : K i j ≤ ∑ p, C.valuation p i j := by
      simp only [K, Matrix.sum_apply]
      apply Finset.sum_le_sum
      intro p _
      by_cases hneg : C.valuation p i j < 0
      · exact le_of_eq (C.kernel_of_neg p i j hij hneg)
      · exact (C.kernel_of_nonneg p i j hij (le_of_not_gt hneg)).2
    exact ⟨(neg_le_neg (hbound i j)).trans hlower,
      (hupper.trans_lt (C.valuation_sum_neg i j hij)).le⟩
  have htrace : (K * K).trace ≤
      (Fintype.card I : ℝ) * ((r * D) ^ 2 + D * (r * D)) :=
    psd_trace_square_le_of_entries K hKpsd D (r * D) hD (mul_nonneg hr hD) hdiag hoff
  calc
    C.moment ≤ r * ∑ p, (C.kernel p * C.kernel p).trace :=
      moment_le_card_mul_sum_trace C
    _ ≤ r * (K * K).trace :=
      mul_le_mul_of_nonneg_left
        (sum_trace_square_le_trace_sum_square C.kernel C.kernel_psd) hr
    _ ≤ r * ((Fintype.card I : ℝ) * ((r * D) ^ 2 + D * (r * D))) :=
      mul_le_mul_of_nonneg_left htrace hr
    _ = _ := by dsimp [r]; ring

end Erdos126Proof.Configuration
