import FormalConjecturesUtil

/-! # Determinant of the odd cyclic coordinate splitter -/

namespace ErdosSplit
open Matrix Equiv Finset

/-- A permutation with entries on the diagonal and inverse-cycle diagonal of
one full cycle is either the identity or the inverse cycle. -/
private lemma only_two {I : Type*} [Fintype I] [DecidableEq I] (s p : Perm I)
    (hc : s.IsCycle) (hf : ∀ i, s i ≠ i) (h : ∀ i, p i = i ∨ s (p i) = i) :
    p = 1 ∨ p = s⁻¹ := by
  by_cases hp : ∃ i, p i = i
  · obtain ⟨i,hi⟩ := hp
    left
    have hnext {x : I} (hx : p x = x) : p (s x) = s x := by
      rcases h (s x) with he | he
      · exact he
      · exact (hf x (p.injective ((s.injective he).trans hx.symm))).elim
    have hall (n : ℕ) : p ((s^n) i) = (s^n) i := by
      induction n with
      | zero => simpa using hi
      | succ n ih => simpa [pow_succ', Perm.mul_apply] using hnext ih
    ext j
    obtain ⟨n, hn⟩ := (hc.sameCycle (hf i) (hf j)).exists_nat_pow_eq
    simpa only [hn, Perm.one_apply] using hall n
  · right
    ext i
    exact s.symm_apply_eq.mpr (or_iff_not_imp_left.mp (h i) (fun he => hp ⟨i,he⟩)).symm |>.symm

/-- The cycle has just the diagonal and whole-cycle contributions in the
Leibniz expansion. For an odd cycle both have positive sign. -/
theorem det_cycle {r : ℕ} : (1 + (1/2 : ℚ) • (finRotate (2*r+1)).permMatrix ℚ).det =
    1 + (1/2 : ℚ)^(2*r+1) := by
  classical
  by_cases hr : r = 0
  · subst r; simp
  let s := finRotate (2*r+1)
  let M : Matrix (Fin (2*r+1)) (Fin (2*r+1)) ℚ := 1 + (1/2 : ℚ) • s.permMatrix ℚ
  change M.det = _
  have hsz : 2 ≤ 2*r+1 := by omega
  have hf (i) : s i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [show s.support = univ from support_finRotate_of_le hsz]; simp
  have hentry (i j) : M i j = (if i=j then (1:ℚ) else 0) + (if s i=j then (1/2:ℚ) else 0) := by
    simp [M, Matrix.one_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, mul_ite]
  have hi : s⁻¹ ≠ (1:Perm (Fin (2*r+1))) := by
    intro h
    have : s = 1 := inv_eq_one.mp h
    exact hf 0 (by rw [this]; rfl)
  let f (p : Perm (Fin (2*r+1))) : ℚ := ((Perm.sign p : ℤ) : ℚ) * ∏ i, M (p i) i
  have hvan (p : Perm (Fin (2*r+1))) (hp : p ∉ ({1, s⁻¹} : Finset _)) : f p = 0 := by
    have : ¬∀ i, p i=i ∨ s (p i) = i := by
      intro hh
      exact hp (by simpa using only_two s p (isCycle_finRotate_of_le hsz) hf hh)
    push Not at this
    obtain ⟨i, h₁, h₂⟩ := this
    have hz : M (p i) i = 0 := by simp [hentry, h₁, h₂]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) hz)
  have h_one : f 1 = 1 := by simp [f, hentry, hf]
  have h_rot : f s⁻¹ = (1/2 : ℚ)^(2*r+1) := by
    have hs : Perm.sign s = 1 := by simp [s, pow_mul]
    have hni (i) : s.symm i ≠ i := by
      intro he; exact hf i ((s.symm_apply_eq.mp he).symm)
    simp [f, hentry, hni, hs]
  rw [Matrix.det_apply']
  change (∑ p, f p) = _
  rw [← Finset.sum_subset (Finset.subset_univ ({1,s⁻¹}: Finset _)) (fun p _ hp => hvan p hp),
      Finset.sum_pair hi.symm, h_one, h_rot]

end ErdosSplit
