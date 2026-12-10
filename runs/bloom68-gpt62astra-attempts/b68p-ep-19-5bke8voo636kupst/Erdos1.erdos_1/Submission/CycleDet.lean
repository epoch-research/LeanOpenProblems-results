import Submission.Core

/-! # Determinant of the odd cycle matrix -/

namespace E1

open scoped BigOperators

/-- A permutation using only fixed points and steps of a single cycle must either fix
all points or follow the entire cycle. -/
private theorem eq_one_or_cycle {α : Type*} [Finite α] (σ ρ : Equiv.Perm α)
    (hc : ρ.IsCycle) (h : ∀ i, σ i = i ∨ σ i = ρ i) : σ = 1 ∨ σ = ρ := by
  classical
  by_cases hfix : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext hfix)
  obtain ⟨x, hx⟩ := not_forall.mp hfix
  have hρx : ρ x ≠ x := fun he => hx (((h x).resolve_left hx).trans he)
  -- Once a step is taken, injectivity prevents the next point from being fixed.
  have hm (m : ℕ) : σ ((ρ ^ m) x) ≠ (ρ ^ m) x := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← (h _).resolve_left ih]
      exact σ.injective.ne ih
  right
  apply Equiv.ext
  intro j
  by_cases hj : ρ j = j
  · simpa only [hj, or_self] using h j
  obtain ⟨m, rfl⟩ := hc.exists_pow_eq hρx hj
  exact (h _).resolve_left (hm m)

/-- The diagonal and the full rotation contribute with the same sign in odd dimension. -/
theorem cycle_det (k : ℕ) : (cycleQ k).det = 1 + (1 / 2 : ℚ) ^ (2 * k + 1) := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [cycleQ, Matrix.add_apply, finRotate_one]
  have hn : 2 ≤ 2 * k + 1 := by omega
  let ρ := finRotate (2 * k + 1)
  have hc : ρ.IsCycle := isCycle_finRotate_of_le hn
  have hne (i : Fin (2 * k + 1)) : ρ i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    simp only [ρ, support_finRotate_of_le hn, Finset.mem_univ]
  have hsign : Equiv.Perm.sign ρ = 1 := by simp [ρ]
  have entry (i j : Fin (2 * k + 1)) : cycleQ k i j =
      (if i = j then 1 else 0) + (if ρ j = i then 1 / 2 else 0) := rfl
  let term (σ : Equiv.Perm (Fin (2 * k + 1))) := Equiv.Perm.sign σ • ∏ i, cycleQ k (σ i) i
  calc
    (cycleQ k).det = ∑ σ, term σ := Matrix.det_apply _
    _ = ∑ σ ∈ ({1, ρ} : Finset _), term σ := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro σ _ hσ
      have bad : ¬ ∀ i, σ i = i ∨ σ i = ρ i := by
        intro h
        exact hσ (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
          eq_one_or_cycle σ ρ hc h)
      obtain ⟨i, hi⟩ := not_forall.mp bad
      obtain ⟨h₁, h₂⟩ := not_or.mp hi
      have hz : cycleQ k (σ i) i = 0 := by simp [entry, h₁, Ne.symm h₂]
      have hprod : ∏ i, cycleQ k (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp [term, hprod]
    _ = _ := by
      rw [Finset.sum_pair hc.ne_one.symm]
      simp [term, entry, hne, hsign]

end E1
