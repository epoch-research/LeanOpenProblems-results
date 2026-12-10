import Submission.E97ConfigDef

/-! # Weights separating signed sums in a finite paired-bit configuration -/

namespace E97

/-- Choose distinct weights so that the signed sums distinguish all sign functions. -/
theorem exists_weights (J : Type) [Fintype J] [DecidableEq J] :
    ∃ s : J → ℝ, (∀ j, 0 < s j ∧ s j < 1) ∧ Function.Injective s ∧
      (∀ A B : Finset (J × Bool), sgn A ≠ sgn B →
        (∑ j, (sgn A j : ℝ) * Real.sqrt ((1 - s j ^ 2) / 2)) ≠
        (∑ j, (sgn B j : ℝ) * Real.sqrt ((1 - s j ^ 2) / 2))) := by
  classical
  -- Encode each sign function by a polynomial, using distinct positive exponents.
  let n (j : J) : ℕ := (Fintype.equivFin J j).val + 1
  have hn : Function.Injective n := fun i j h =>
    (Fintype.equivFin J).injective (Fin.ext (Nat.succ.inj h))
  let P (A : Finset (J × Bool)) : Polynomial ℝ :=
    ∑ j, Polynomial.monomial (n j) (sgn A j : ℝ)
  have hcoeff (A : Finset (J × Bool)) (j : J) : (P A).coeff (n j) = (sgn A j : ℝ) := by
    simp [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn.eq_iff]
  -- A point outside the finite union of root sets separates the different polynomials.
  let bad : Finset ℝ := Finset.univ.biUnion fun A : Finset (J × Bool) =>
    Finset.univ.biUnion fun B : Finset (J × Bool) => (P A - P B).roots.toFinset
  obtain ⟨t, ht, htbad⟩ :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).exists_notMem_finset bad
  have ht1 : t < 1 := by linarith [ht.2]
  let w (j : J) : ℝ := t ^ n j
  have hwpos (j : J) : 0 < w j := pow_pos ht.1 _
  have hwlt (j : J) : w j < 1 / 2 :=
    (pow_le_of_le_one ht.1.le ht1.le (Nat.succ_ne_zero _)).trans_lt ht.2
  have hrad (j : J) : 0 < 1 - 2 * w j ^ 2 := by
    nlinarith [mul_self_lt_mul_self (hwpos j).le (hwlt j)]
  let s (j : J) : ℝ := Real.sqrt (1 - 2 * w j ^ 2)
  have hs_sq (j : J) : s j ^ 2 = 1 - 2 * w j ^ 2 := Real.sq_sqrt (hrad j).le
  have hread (j : J) : Real.sqrt ((1 - s j ^ 2) / 2) = w j := by
    rw [hs_sq, show (1 - (1 - 2 * w j ^ 2)) / 2 = w j ^ 2 by ring, Real.sqrt_sq (hwpos j).le]
  refine ⟨s, fun j => ⟨Real.sqrt_pos.mpr (hrad j), ?_⟩, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
    nlinarith [sq_pos_of_pos (hwpos j)]
  · intro i j hij
    apply hn
    apply (pow_right_strictAnti₀ ht.1 ht1).injective
    change w i = w j
    rw [← hread i, ← hread j, hij]
  · intro A B hsign heq
    have hp : P A ≠ P B := by
      intro h
      apply hsign
      funext j
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n j)) h
      change (P A).coeff (n j) = (P B).coeff (n j) at hc
      simp only [hcoeff] at hc
      exact_mod_cast hc
    have heval : (P A).eval t = (P B).eval t := by
      simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, hread, w] using heq
    have hroot : t ∈ (P A - P B).roots := (Polynomial.mem_roots (sub_ne_zero.mpr hp)).mpr (by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero] using heval)
    apply htbad
    simp only [bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact ⟨A, B, hroot⟩

end E97
