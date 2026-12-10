import Submission.Core

/-! Determinant of the cyclic scalar correction in the gateway construction. -/

namespace Erdos1Construction

open Equiv Matrix
open scoped BigOperators

private theorem one_or_cycle_of_two_choices {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i = i ∨ σ i = finRotate n i) :
    σ = 1 ∨ σ = finRotate n := by
  classical
  by_cases hσ : σ = 1
  · exact Or.inl hσ
  right
  have hfix (i : Fin n) : finRotate n i ≠ i := Perm.mem_support.mp (by
    rw [support_finRotate_of_le hn]; exact Finset.mem_univ _)
  have he : ∃ i, σ i ≠ i := by
    by_contra! h'
    exact hσ (Equiv.ext h')
  obtain ⟨j, hj⟩ := he
  have hnext (i : Fin n) (hi : σ i ≠ i) : σ (finRotate n i) ≠ finRotate n i := by
    intro h'
    exact hfix i (σ.injective (h'.trans ((h i).resolve_left hi).symm))
  have hpow (l : ℕ) : σ (((finRotate n)^l) j) ≠ ((finRotate n)^l) j := by
    induction l with
    | zero => simpa using hj
    | succ l ih => simpa only [pow_succ', Perm.mul_apply] using hnext _ ih
  apply Equiv.ext
  intro k
  obtain ⟨l, -, hl⟩ := ((isCycle_finRotate_of_le hn).sameCycle (hfix j) (hfix k)).exists_pow_eq'
  exact (h k).resolve_left (hl ▸ hpow l)

/-- Only the identity and the full cycle contribute to this determinant. -/
theorem det_cycle {p : ℕ} (hp : 0 < p) (t : ℚ) :
    Matrix.det (fun i j : Cycle p => (if i = j then 1 else 0) + (if j = nxt i then t else 0)) =
      1 + t ^ (2*p+1) := by
  classical
  let M : Matrix (Cycle p) (Cycle p) ℚ := fun i j =>
    (if i = j then 1 else 0) + (if j = nxt i then t else 0)
  let ρ : Equiv.Perm (Cycle p) := finRotate (2*p+1)
  have hn : 2 ≤ 2*p+1 := by omega
  have hrot (i : Cycle p) : ρ i = nxt i := finRotate_apply _
  have hfix (i : Cycle p) : ρ i ≠ i := Perm.mem_support.mp (by
    dsimp [ρ]; rw [support_finRotate_of_le hn]; exact Finset.mem_univ _)
  have hs : Perm.sign ρ = 1 := by
    simp only [ρ, sign_finRotate, Nat.add_sub_cancel]
    rw [pow_mul, neg_one_sq, one_pow]
  have hr : (1 : Equiv.Perm (Cycle p)) ≠ ρ := by
    intro h
    exact hfix 0 (Equiv.congr_fun h.symm 0)
  change M.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  calc
    (∑ σ : Equiv.Perm (Cycle p), Perm.sign σ • ∏ i, M i (σ i)) =
        ∑ σ ∈ ({1, ρ} : Finset (Equiv.Perm (Cycle p))), Perm.sign σ • ∏ i, M i (σ i) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro σ _ hσ
          have he : ∃ i, σ i ≠ i ∧ σ i ≠ ρ i := by
            by_contra! hc
            have hf : ∀ i, σ i = i ∨ σ i = ρ i := fun i => or_iff_not_imp_left.mpr (hc i)
            simpa [Finset.mem_insert, Finset.mem_singleton] using
              hσ (by simpa using one_or_cycle_of_two_choices hn σ hf)
          obtain ⟨i,hi,hi'⟩ := he
          have hz : M i (σ i) = 0 := by simp [M, Ne.symm hi, ← hrot, hi']
          rw [Finset.prod_eq_zero (f := fun j => M j (σ j)) (Finset.mem_univ _) hz, smul_zero]
    _ = 1 + t ^ (2*p+1) := by
        rw [Finset.sum_pair hr, hs, Perm.sign_one, one_smul, one_smul]
        simp [M, ← hrot, fun i => Ne.symm (hfix i), Cycle]

end Erdos1Construction
