import FormalConjecturesUtil

/-! Cyclic blocks used in the counterexample. -/

open scoped BigOperators Matrix Topology
open Filter

namespace CyclicPack

/-- The linear operator sending `z i` to `z i + z (i+1)/2`, cyclically. -/
def cycleMat (k : ℕ) : Matrix (Fin (2*k + 1)) (Fin (2*k + 1)) ℚ :=
  fun i j ↦ (if i = j then 1 else 0) + (if finRotate (2*k + 1) i = j then 1/2 else 0)

theorem cycleMat_mulVec (k : ℕ) (z : Fin (2*k+1) → ℚ) (i : Fin (2*k+1)) :
    ((cycleMat k) *ᵥ z) i = z i + z (finRotate (2*k+1) i) / 2 := by
  classical
  simp [Matrix.mulVec, dotProduct, cycleMat, add_mul, Finset.sum_add_distrib, ite_mul,
    div_eq_mul_inv]
  ring

theorem sum_cycleMat_mulVec (k : ℕ) (z : Fin (2*k+1) → ℚ) :
    ∑ i, ((cycleMat k) *ᵥ z) i = (3/2 : ℚ) * ∑ i, z i := by
  simp_rw [cycleMat_mulVec]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Equiv.sum_comp]
  ring

private theorem perm_eq_one_or_rot {d : ℕ} (hd : 2 ≤ d) (σ : Equiv.Perm (Fin d))
    (h : ∀ i, σ i = i ∨ σ i = finRotate d i) : σ = 1 ∨ σ = finRotate d := by
  classical
  by_cases hf : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext hf)
  right
  obtain ⟨x, hx⟩ := not_forall.mp hf
  have hnf (i : Fin d) : finRotate d i ≠ i := Equiv.Perm.mem_support.mp (by
    rw [support_finRotate_of_le hd]; exact Finset.mem_univ _)
  have hnext (i : Fin d) (hmove : σ i ≠ i) : σ (finRotate d i) ≠ finRotate d i := by
    intro hfix
    exact hnf i (σ.injective (hfix.trans ((h i).resolve_left hmove).symm))
  have hpow (p : ℕ) : σ ((finRotate d ^ p) x) ≠ (finRotate d ^ p) x := by
    induction p with
    | zero => simpa using hx
    | succ p ih => simpa [pow_succ', Equiv.Perm.mul_apply] using hnext _ ih
  apply Equiv.ext; intro i
  obtain ⟨p, rfl⟩ := ((isCycle_finRotate_of_le hd).sameCycle (hnf x) (hnf i)).exists_nat_pow_eq
  exact (h _).resolve_left (hpow p)

theorem det_cycleMat (k : ℕ) : (cycleMat k).det = 1+(1/2 : ℚ)^(2*k+1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cycleMat, Matrix.det_unique]
  let d := 2*k+1
  have hd : 2 ≤ d := by dsimp [d]; omega
  let r := finRotate d
  have hnf (i : Fin d) : r i ≠ i := Equiv.Perm.mem_support.mp (by
    dsimp [r]; rw [support_finRotate_of_le hd]; exact Finset.mem_univ _)
  have hn : (1 : Equiv.Perm (Fin d)) ≠ r := by
    intro he
    let i : Fin d := ⟨0, by omega⟩
    exact hnf i (by simp [← he])
  let f (σ : Equiv.Perm (Fin d)) : ℚ := Equiv.Perm.sign σ • ∏ i, cycleMat k i (σ i)
  have hzero (σ : Equiv.Perm (Fin d)) (hσ : σ ∉ ({1, r} : Finset _)) : f σ = 0 := by
    have Hex : ∃ i, σ i ≠ i ∧ σ i ≠ r i := by
      by_contra! H
      have H' (i) : σ i = i ∨ σ i = r i := or_iff_not_imp_left.mpr (H i)
      rcases perm_eq_one_or_rot hd σ H' with hs | hs <;> exact hσ (by simp [hs, r])
    obtain ⟨i, h1, h2⟩ := Hex
    have hprod : (∏ j, cycleMat k j (σ j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      change (if i = σ i then 1 else 0) + (if r i = σ i then (1/2:ℚ) else 0) = 0
      rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), zero_add])
    simp [f, hprod]
  have hone : f 1 = 1 := by
    have hdiag (i : Fin d) : cycleMat k i i = 1 := by
      change (if i=i then (1:ℚ) else 0)+(if r i=i then 1/2 else 0) = 1
      simp [hnf i]
    simp [f, hdiag]
  have hsign : Equiv.Perm.sign r = 1 := by
    change Equiv.Perm.sign (finRotate d) = 1
    rw [sign_finRotate]
    simp only [d, Nat.add_sub_cancel]
    rw [pow_mul]; norm_num
  have hr : f r = (1/2 : ℚ)^d := by
    have hoff (i : Fin d) : cycleMat k i (r i) = 1/2 := by
      change (if i=r i then (1:ℚ) else 0) + (if r i = r i then 1/2 else 0) = 1/2
      simp [Ne.symm (hnf i)]
    simp [f, hsign, hoff, d]
  calc
    (cycleMat k).det = ∑ σ, f σ := by rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
    _ = ∑ σ ∈ ({1,r} : Finset _), f σ := (Finset.sum_subset (Finset.subset_univ _) (by simpa using hzero)).symm
    _ = _ := by rw [Finset.sum_pair hn, hone, hr]

/-- The block length can be chosen so that substituting one level of cyclic blocks
contracts the projected determinant by at least a fixed factor. -/
theorem exists_cycle_shrink (m : ℕ) : ∃ k : ℕ, 0 < k ∧
    (1+(1/2:ℚ)^(2*k+1))^m / (3/2) ≤ 3/4 := by
  have hlim : Tendsto (fun n : ℕ ↦ (1+(1/2:ℚ)^n)^m) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 1/2)
      (by norm_num : (1/2:ℚ) < 1)).const_add 1).pow m
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (1:ℚ) < 9/8))
  refine ⟨j+1, by omega, ?_⟩
  have H := hj (2*(j+1)+1) (by omega)
  linarith

end CyclicPack
