import Submission.WordSeries

/-! # Squarefree coefficients of the word series -/

namespace ES548
open Finset MvPowerSeries
noncomputable section
variable {V : Type*}

/-- The exponent with one copy of each letter of `s`. -/
private def setExp (s : Finset V) : V →₀ ℕ := Finsupp.indicator s fun _ _ => 1

private theorem setExp_apply [DecidableEq V] (s : Finset V) (x : V) :
    setExp s x = if x ∈ s then 1 else 0 := by simp [setExp]

private theorem setExp_eq_zero (s : Finset V) : setExp s = 0 ↔ s = ∅ := by
  classical
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    simpa [setExp_apply, hx] using DFunLike.congr_fun h x
  · rintro rfl
    ext x
    simp [setExp_apply]

private theorem setExp_sub_single [DecidableEq V] (s : Finset V) (x : V) :
    setExp s - Finsupp.single x 1 = setExp (s.erase x) := by
  ext y
  by_cases hy : y = x
  · subst y
    by_cases hx : x ∈ s <;> simp [Finsupp.tsub_apply, setExp_apply, hx]
  · simp [Finsupp.tsub_apply, setExp_apply, hy]

private theorem coeff_mul_name [DecidableEq V] (s : Finset V) (P : Series V) (x : V) :
    coeff (setExp s) (P * name x) = if x ∈ s then coeff (setExp (s.erase x)) P else 0 := by
  by_cases hx : x ∈ s <;> simp [name, X_def, coeff_mul_monomial, Finsupp.single_le_iff,
    setExp_apply, setExp_sub_single, hx]

variable [Fintype V]

/-- If all choices of last letter give the same coefficient `n`, the last-letter
sum in the recurrence contributes `s.card * n`. -/
private theorem coeff_recurrence [DecidableEq V] {P B : Series V}
    (h : P = B + P * (∑ x : V, name x)) (s : Finset V) (n : ℕ)
    (he : ∀ x ∈ s, coeff (setExp (s.erase x)) P = n) :
    coeff (setExp s) P = coeff (setExp s) B + s.card * n := by
  calc
    _ = coeff (setExp s) (B + P * (∑ x : V, name x)) := congrArg _ h
    _ = coeff (setExp s) B + ∑ x ∈ s, coeff (setExp (s.erase x)) P := by
      simp only [map_add, mul_sum, map_sum, coeff_mul_name, sum_ite_mem_eq]
    _ = coeff (setExp s) B + ∑ _x ∈ s, n := congrArg (coeff (setExp s) B + ·) (sum_congr rfl he)
    _ = _ := by simp

private theorem allWords_rec : allWords V = 1 + allWords V * (∑ x : V, name x) := words_rec univ

private theorem coeff_setExp_all (s : Finset V) :
    coeff (setExp s) (allWords V) = s.card.factorial := by
  classical
  induction s using eraseInduction with | _ s ih
  rw [coeff_recurrence allWords_rec s (s.card - 1).factorial (fun x hx => by
    rw [ih x hx, card_erase_of_mem hx])]
  simp only [coeff_one, setExp_eq_zero]
  rcases eq_empty_or_nonempty s with rfl | hs
  · simp
  · simp [hs.ne_empty, Nat.mul_factorial_pred hs.card_ne_zero]

private theorem coeff_setExp_all_sq (s : Finset V) :
    coeff (setExp s) ((allWords V) ^ 2) = (s.card + 1).factorial := by
  classical
  have h : (allWords V) ^ 2 = allWords V + (allWords V) ^ 2 * (∑ x : V, name x) := by
    simpa only [pow_two, mul_add, mul_one, ← mul_assoc] using
      congrArg (allWords V * ·) allWords_rec
  induction s using eraseInduction with | _ s ih
  rw [coeff_recurrence h s s.card.factorial (fun x hx => by rw [ih x hx, card_erase_add_one hx]),
    coeff_setExp_all, Nat.factorial_succ, add_mul, one_mul, add_comm]

private theorem topCoeff_eq (P : Series V) : topCoeff V P = coeff (setExp univ) P := by
  classical
  change coeff (Finsupp.equivFunOnFinite.symm (fun _ : V => 1)) P = _
  apply congrArg (fun d => coeff d P)
  ext x
  simp [setExp_apply]

/-- Fixing one name leaves a word on the remaining letters. -/
theorem top_all_one (x : V) :
    topCoeff V (allWords V * name x) = (Fintype.card V - 1).factorial := by
  classical
  simp [topCoeff_eq, coeff_mul_name, coeff_setExp_all]

/-- Fixing two distinct names leaves an ordered pair of words on the remaining letters. -/
theorem top_all_two {x y : V} (hxy : x ≠ y) :
    topCoeff V ((allWords V) ^ 2 * (name x * name y)) = (Fintype.card V - 1).factorial := by
  classical
  have hx : x ∈ (univ : Finset V).erase y := mem_erase.mpr ⟨hxy, mem_univ x⟩
  rw [topCoeff_eq, ← mul_assoc, coeff_mul_name, if_pos (mem_univ y), coeff_mul_name, if_pos hx,
    coeff_setExp_all_sq, card_erase_add_one hx, card_erase_of_mem (mem_univ y), card_univ]

end
end ES548
