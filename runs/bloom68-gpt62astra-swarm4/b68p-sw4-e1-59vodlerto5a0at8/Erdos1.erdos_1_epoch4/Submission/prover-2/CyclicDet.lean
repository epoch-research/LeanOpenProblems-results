import FormalConjecturesUtil

/-! # Determinant of the identity plus a weighted cyclic rotation -/

namespace Erdos1Port

private theorem cycleDet_perm_choice {ι : Type*} [Finite ι] {r σ : Equiv.Perm ι}
    (hc : r.IsCycle) (hr : ∀ i, r i ≠ i) (hσ : ∀ i, σ i = i ∨ σ i = r i) :
    σ = 1 ∨ σ = r := by
  classical
  by_cases h : σ = 1
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext h)
  change σ i ≠ i at hi
  have step (x : ι) (hx : σ x ≠ x) : σ (r x) ≠ r x := by
    intro he
    exact hr x (σ.injective (he.trans ((hσ x).resolve_left hx).symm))
  apply Equiv.ext
  intro y
  obtain ⟨k, rfl⟩ := hc.exists_pow_eq (hr i) (hr y)
  apply (hσ _).resolve_left
  induction k with
  | zero => simpa using hi
  | succ k ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using step _ ih

theorem cycleDet {g : ℕ} [NeZero g] (hg : Odd g) (a : ℚ) :
    (Matrix.of (fun i j : Fin g => (if i = j then (1 : ℚ) else 0) +
      (if finRotate g i = j then a else 0))).det = 1 + a ^ g := by
  classical
  by_cases h1 : g = 1
  · subst g
    simp
  have h2 : 2 ≤ g := by have := NeZero.ne g; omega
  let r := finRotate g
  have hc : r.IsCycle := isCycle_finRotate_of_le h2
  have hr (i : Fin g) : r i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [show r.support = Finset.univ from support_finRotate_of_le h2]
    exact Finset.mem_univ i
  have hrs : Equiv.Perm.sign r = 1 := by
    change Equiv.Perm.sign (finRotate g) = _
    rw [sign_finRotate]
    exact (hg.tsub_odd odd_one).neg_one_pow
  let M := Matrix.of (fun i j : Fin g => (if i = j then (1 : ℚ) else 0) +
    (if r i = j then a else 0))
  let t := fun σ : Equiv.Perm (Fin g) => ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, M i (σ i)
  change M.det = _
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  change ∑ σ, t σ = _
  have hz (σ : Equiv.Perm (Fin g)) (hn : σ ∉ ({1, r} : Finset _)) : t σ = 0 := by
    have hbad : ¬ ∀ i, σ i = i ∨ σ i = r i := by
      intro h
      exact hn (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
        cycleDet_perm_choice hc hr h)
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    have hi₁ : i ≠ σ i := fun e => hi (.inl e.symm)
    have hi₂ : r i ≠ σ i := fun e => hi (.inr e.symm)
    have hp : (∏ j, M j (σ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi₁, hi₂])
    simp [t, hp]
  rw [← Finset.sum_subset (Finset.subset_univ {1, r}) (fun σ _ h => hz σ h),
    Finset.sum_pair hc.ne_one.symm]
  simp [t, M, hr, fun i => (hr i).symm, hrs]

end Erdos1Port
