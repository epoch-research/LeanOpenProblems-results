import FormalConjecturesUtil

/-! # Stability of the uniform lower bound on a full column-rank rectangular lattice -/

namespace Erdos1.Port
open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]

/-- Adding a fixed matrix to a large multiple of an admissible rectangular lattice map
can only reduce its shortest nonzero image by a bounded additive amount. -/
theorem rectangular_perturbation_bound (M E : Matrix ι κ ℚ) (pick : κ → ι)
    (hminor : (M.submatrix pick id).det ≠ 0)
    (hshort : ∀ z : κ → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0) :
    ∃ K : ℚ, 0 ≤ K ∧ ∀ q t : ℚ, 0 ≤ q → q + K ≤ t → ∀ z : κ → ℤ,
      (∀ i, |((t • M + E) *ᵥ fun j => (z j : ℚ)) i| < q) → z = 0 := by
  classical
  let D := M.submatrix pick id
  let F := E * D⁻¹
  have hFD : F * D = E := by
    rw [show F * D = E * (D⁻¹ * D) by simp [F, Matrix.mul_assoc]]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hminor), Matrix.mul_one]
  let rownorm := fun i => ∑ j, |F i j|
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ rownorm Finset.univ_nonempty
  have hK : 0 ≤ rownorm r := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨rownorm r, hK, ?_⟩
  intro q t hq ht z hz
  let x := fun j => (z j : ℚ)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |(M *ᵥ x) i|) Finset.univ_nonempty
  let l := |(M *ᵥ x) k|
  have hl : 0 ≤ l := abs_nonneg _
  by_contra hne
  have hl1 : 1 ≤ l := by
    by_contra! h
    exact hne (hshort z fun i => (hk i (Finset.mem_univ i)).trans_lt h)
  have hx (i : κ) : (D *ᵥ x) i = (M *ᵥ x) (pick i) := by rfl
  have hEz : |(E *ᵥ x) k| ≤ rownorm r * l := by
    calc |(E *ᵥ x) k| = |(F *ᵥ (D *ᵥ x)) k| := by rw [Matrix.mulVec_mulVec, hFD]
      _ ≤ ∑ j, |F k j * (D *ᵥ x) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |F k j| * l := Finset.sum_le_sum fun j _ => by
        simpa only [abs_mul, hx] using mul_le_mul_of_nonneg_left (hk (pick j) (Finset.mem_univ _)) (abs_nonneg (F k j))
      _ = rownorm k * l := by simp [rownorm, Finset.sum_mul]
      _ ≤ rownorm r * l := mul_le_mul_of_nonneg_right (hr _ (Finset.mem_univ _)) hl
  have hw := hz k
  change |((t • M + E) *ᵥ x) k| < q at hw
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw
  have ht' : 0 ≤ t := le_trans (add_nonneg hq hK) ht
  have htL : t * l ≤ |t * (M *ᵥ x) k + (E *ᵥ x) k| + |(E *ᵥ x) k| := by
    simpa [l, abs_mul, abs_of_nonneg ht'] using abs_sub (t * (M *ᵥ x) k + (E *ᵥ x) k) ((E *ᵥ x) k)
  nlinarith [mul_le_mul_of_nonneg_right ht hl, mul_le_mul_of_nonneg_left hl1 hq]

end Erdos1.Port
