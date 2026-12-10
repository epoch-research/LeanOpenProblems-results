import Submission.LatticeDefs

/-! Determinant and column sums of the odd cyclic block. -/

namespace Erdos1.Construction

open Matrix

private theorem cyc_entry {s : ℕ} (i j : Fin s) :
    cyc s i j = (if i = j then 1 else 0) + (if i = finRotate s j then 1 / 2 else 0) := by
  simp only [cyc, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq, mul_ite, mul_one, mul_zero]

/-- Once one column chooses the shifted row, injectivity forces the next column
on the cycle to choose its shifted row as well. -/
private theorem uniform_choice {α : Type*} [Finite α] {ρ σ : Equiv.Perm α}
    (hcycle : ρ.IsCycle) (hmove : ∀ i, ρ i ≠ i)
    (hchoose : ∀ i, σ i = i ∨ σ i = ρ i) : σ = 1 ∨ σ = ρ := by
  classical
  by_cases h : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext h)
  · right
    obtain ⟨a, ha⟩ := not_forall.mp h
    apply Equiv.ext
    intro b
    obtain ⟨k, rfl⟩ := hcycle.exists_pow_eq (hmove a) (hmove b)
    induction k with
    | zero => simpa using (hchoose a).resolve_left ha
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply (hchoose _).resolve_left
      intro hf
      exact (hmove _) (σ.injective (hf.trans ih.symm))

private theorem cyc_det_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    (cyc s).det = 1 + ((Equiv.Perm.sign (finRotate s) : ℤ) : ℚ) * (1 / 2 : ℚ) ^ s := by
  classical
  let ρ := finRotate s
  have hc : ρ.IsCycle := isCycle_finRotate_of_le hs
  have hmove (i : Fin s) : ρ i ≠ i := Equiv.Perm.mem_support.mp (by
    simp only [ρ, support_finRotate_of_le hs, Finset.mem_univ])
  have hdiag (i : Fin s) : cyc s i i = 1 := by
    rw [cyc_entry, if_pos rfl, if_neg (hmove i).symm, add_zero]
  have hshift (i : Fin s) : cyc s (ρ i) i = 1 / 2 := by
    rw [cyc_entry, if_neg (hmove i), if_pos rfl, zero_add]
  let term (σ : Equiv.Perm (Fin s)) : ℚ :=
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, cyc s (σ i) i
  calc
    (cyc s).det = ∑ σ, term σ := Matrix.det_apply' _
    _ = ∑ σ ∈ {1, ρ}, term σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hσ
      have hbad : ¬ ∀ i, σ i = i ∨ σ i = ρ i := by
        intro h
        apply hσ
        simpa only [Finset.mem_insert, Finset.mem_singleton] using uniform_choice hc hmove h
      obtain ⟨i, hi⟩ := not_forall.mp hbad
      obtain ⟨h₁, hρ⟩ := not_or.mp hi
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [cyc_entry, if_neg h₁, if_neg hρ, add_zero]
    _ = _ := by
      rw [Finset.sum_pair hc.ne_one.symm]
      simp only [term, Equiv.Perm.one_apply, hdiag, hshift]
      simp [ρ]

/-- In odd dimension the identity and the full rotation both have positive sign. -/
theorem cyc_det (r : ℕ) : (cyc (2 * r + 1)).det = 1 + (1 / 2 : ℚ) ^ (2 * r + 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · change (cyc 1).det = 1 + (1 / 2 : ℚ) ^ 1
    rw [Matrix.det_fin_one]
    norm_num [cyc_entry]
  · have hs : Equiv.Perm.sign (finRotate (2 * r + 1)) = 1 := by
      rw [sign_finRotate, Nat.add_sub_cancel, pow_mul]
      norm_num
    rw [cyc_det_of_two_le (by omega), hs]
    simp

/-- Each column receives weight one from the identity and one half from the shift. -/
theorem cyc_colSum (r : ℕ) : ColSum (cyc (2 * r + 1)) (3 / 2) := by
  intro j
  norm_num [cyc_entry, Finset.sum_add_distrib]

end Erdos1.Construction
