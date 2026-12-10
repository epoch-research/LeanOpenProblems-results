import Submission.Framework

namespace Guarded

private lemma cycleMat_entry (k : ℕ) (i j : Fin (2*k+3)) :
    cycleMat k i j = (if i = j then 1 else 0) + (if j = finRotate _ i then 1/2 else 0) := by
  simp [cycleMat, Matrix.one_apply, mul_ite]

/-- Once a permutation uses a successor edge, injectivity forces it to use the next
successor edge as well. Iterating around the cycle then determines the whole permutation. -/
private lemma id_or_rotate {n : ℕ} (σ : Equiv.Perm (Fin (n+2)))
    (h : ∀ i, σ i = i ∨ σ i = finRotate _ i) : σ = 1 ∨ σ = finRotate _ := by
  by_cases hfix : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext hfix)
  right
  obtain ⟨x, hx⟩ := not_forall.mp hfix
  have step (i : Fin (n+2)) (hi : σ i ≠ i) : σ (finRotate _ i) ≠ finRotate _ i := by
    rw [← (h i).resolve_left hi]
    exact σ.injective.ne hi
  apply Equiv.ext
  intro y
  apply (h y).resolve_left
  obtain ⟨m, rfl⟩ := isCycle_finRotate.exists_pow_eq (x := x) (y := y) (by simp) (by simp)
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact step _ ih

theorem cycle_det (k : ℕ) : (cycleMat k).det = 1 + (1/2 : ℚ) ^ (2*k+3) := by
  classical
  let ρ := finRotate (2*k+3)
  let term (σ : Equiv.Perm (Fin (2*k+3))) : ℚ :=
    Equiv.Perm.sign σ • ∏ i, cycleMat k i (σ i)
  have hmove (i : Fin (2*k+3)) : ρ i ≠ i := by simp [ρ]
  have hne : 1 ≠ ρ := (isCycle_finRotate_of_le (n := 2*k+3) (by omega)).ne_one.symm
  have hsign : Equiv.Perm.sign ρ = 1 := by
    change Equiv.Perm.sign (finRotate (2*k+3)) = 1
    rw [sign_finRotate, show 2*k+3-1 = 2*(k+1) by omega, pow_mul]
    simp
  have hdiag (i : Fin (2*k+3)) : cycleMat k i i = 1 := by
    rw [cycleMat_entry, if_pos rfl, if_neg (hmove i).symm, add_zero]
  have hshift (i : Fin (2*k+3)) : cycleMat k i (ρ i) = 1/2 := by
    rw [cycleMat_entry, if_neg (hmove i).symm, if_pos rfl, zero_add]
  calc
    (cycleMat k).det = ∑ σ, term σ := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp only [Matrix.transpose_apply, term]
    _ = ∑ σ ∈ {1, ρ}, term σ := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro σ _ hout
      have hbad : ¬ ∀ i, σ i = i ∨ σ i = ρ i := by
        intro h
        apply hout
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact id_or_rotate (n := 2*k+1) σ h
      obtain ⟨i, hi⟩ := not_forall.mp hbad
      obtain ⟨hd, hs⟩ := not_or.mp hi
      have hz : (∏ j, cycleMat k j (σ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [cycleMat_entry, if_neg (Ne.symm hd), if_neg hs, add_zero])
      simp [term, hz]
    _ = _ := by
      rw [Finset.sum_pair hne]
      simp [term, hdiag, hshift, hsign]

theorem cycle_colsum (k : ℕ) (j : Fin (2*k+3)) : ∑ i, cycleMat k i j = 3/2 := by
  simp_rw [cycleMat_entry, ← (finRotate (2*k+3)).symm_apply_eq]
  rw [Finset.sum_add_distrib]
  norm_num

end Guarded
