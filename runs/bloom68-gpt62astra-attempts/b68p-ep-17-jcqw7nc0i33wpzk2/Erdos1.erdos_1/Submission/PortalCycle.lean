import Mathlib

/-! The two nonvanishing Leibniz terms of a weighted odd cycle. -/

namespace E1.Portal

open Matrix Equiv
open scoped BigOperators

/-- A permutation choosing, at each vertex of a full cycle, either to stay put
or to advance must make the same choice all the way around. -/
private theorem stay_or_advance {κ : Type*} [Fintype κ] (ρ σ : Perm κ)
    (hc : ρ.IsCycle) (hn : ∀ i, ρ i ≠ i) (h : ∀ i, σ i = i ∨ σ i = ρ i) :
    σ = 1 ∨ σ = ρ := by
  classical
  by_cases hs : σ = 1
  · exact Or.inl hs
  right
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! he
    exact hs (Equiv.ext he)
  have advance (x : κ) (hx : σ x = ρ x) : σ (ρ x) = ρ (ρ x) := by
    refine (h _).resolve_left (fun hfix => hn x (σ.injective (hfix.trans hx.symm)))
  have iter (k : ℕ) : σ ((ρ ^ k) i) = ρ ((ρ ^ k) i) := by
    induction k with
    | zero => exact (h i).resolve_left hi
    | succ k ih => simpa only [pow_succ', Perm.mul_apply] using advance _ ih
  ext x
  obtain ⟨k, rfl⟩ := hc.exists_pow_eq (hn i) (hn x)
  exact iter k

/-- The cycle sends block `j` to `finRotate d j` (the readout therefore
uses the inverse permutation). Its sign is positive for odd `d`. -/
theorem det_cycle {d : ℕ} (hd : 2 ≤ d) (he : Even (d-1)) (t : ℝ) :
    (1 + t • (of fun i j : Fin d => if i = finRotate d j then (1 : ℝ) else 0)).det =
      1 + t ^ d := by
  classical
  let ρ := finRotate d
  let M := 1 + t • (of fun i j : Fin d => if i = ρ j then (1 : ℝ) else 0)
  have hn (i : Fin d) : ρ i ≠ i := by
    apply Perm.mem_support.mp
    simp [ρ, support_finRotate_of_le hd]
  have hc : ρ.IsCycle := isCycle_finRotate_of_le hd
  have sign : Perm.sign ρ = 1 := (sign_finRotate d).trans he.neg_one_pow
  have entry (i j : Fin d) : M i j =
      (if i = j then 1 else 0) + t * (if i = ρ j then 1 else 0) := by
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  let term := fun σ : Perm (Fin d) => Perm.sign σ • ∏ i, M (σ i) i
  change M.det = _
  rw [det_apply]
  change ∑ σ, term σ = _
  calc
    _ = ∑ σ ∈ ({1, ρ} : Finset _), term σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hout
      have bad : ∃ i, σ i ≠ i ∧ σ i ≠ ρ i := by
        by_contra! hall
        have hor := stay_or_advance ρ σ hc hn (fun i => or_iff_not_imp_left.mpr (hall i))
        exact hout (by simpa using hor)
      obtain ⟨i, h₁, h₂⟩ := bad
      have hz : ∏ j, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [entry, h₁, h₂])
      simp [term, hz]
    _ = term 1 + term ρ := Finset.sum_pair hc.ne_one.symm
    _ = _ := by
      have stay (i : Fin d) : M i i = 1 := by simp [entry, (hn i).symm]
      have move (i : Fin d) : M (ρ i) i = t := by simp [entry, hn i]
      simp [term, stay, move, sign]

/-- Period needed for sign propagation around the cycle. -/
theorem cycle_period {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    (((finRotate d).symm : Fin d → Fin d)^[d]) i = i := by
  have ho : orderOf (finRotate d) = d := by
    rw [(isCycle_finRotate_of_le hd).orderOf, support_finRotate_of_le hd]; simp
  have hp : finRotate d ^ d = 1 := by simpa only [ho] using pow_orderOf_eq_one (finRotate d)
  rw [← Perm.coe_pow, ← Perm.inv_def, inv_pow, hp, inv_one, Perm.one_apply]

end E1.Portal
