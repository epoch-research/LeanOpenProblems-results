import Submission.E773.Defs

/-! # Torsion grids and off-diagonal character sums on the additive circle -/

namespace E773

noncomputable section

open scoped BigOperators

/-- The equally spaced grid of fractions `k / q` in the additive unit circle. -/
def torsionGrid (q : ℕ) : Finset T := by
  classical
  exact (Finset.range q).image fun k : ℕ => (((k : ℝ) / (q : ℝ) : ℝ) : T)

/-- The positive-denominator grid is exactly the kernel of multiplication by `q`. -/
theorem mem_torsionGrid_iff {q : ℕ} (hq : 0 < q) {v : T} :
    v ∈ torsionGrid q ↔ q • v = 0 := by
  rw [AddCircle.nsmul_eq_zero_iff hq]
  simp only [torsionGrid, Finset.mem_image, Finset.mem_range, mul_one]

/-- A point of a positive-denominator grid has positive additive order dividing the denominator. -/
theorem addOrderOf_of_mem_torsionGrid {q : ℕ} (hq : 0 < q) {v : T} (hv : v ∈ torsionGrid q) :
    0 < addOrderOf v ∧ addOrderOf v ∣ q := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((mem_torsionGrid_iff hq).mp hv)
  exact ⟨Nat.pos_of_dvd_of_pos hd hq, hd⟩

/-- The grid has at most `q` points, also when `q = 0`. -/
theorem card_torsionGrid_le (q : ℕ) : (torsionGrid q).card ≤ q := by
  unfold torsionGrid
  exact Finset.card_image_le.trans_eq (Finset.card_range q)

namespace TorsionKernel

/-- The canonical circle character always has unit norm. -/
theorem norm_e (v : T) : ‖e v‖ = 1 := Circle.norm_coe _

theorem e_zero : e 0 = 1 := congrArg ((↑) : Circle → ℂ) AddCircle.toCircle_zero

theorem e_add (u v : T) : e (u + v) = e u * e v :=
  congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_add u v)

theorem e_neg (v : T) : e (-v) = starRingEnd ℂ (e v) :=
  (congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_neg v)).trans (Circle.coe_inv_eq_conj _)

theorem e_nsmul (n : ℕ) (v : T) : e (n • v) = e v ^ n :=
  congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_nsmul v n)

theorem e_ne_one {v : T} (hne : v ≠ 0) : e v ≠ 1 := by
  intro h
  apply hne
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_zero]
  exact Circle.coe_eq_one.mp h

/-- In a nontrivial geometric sum the full periods cancel: reducing the length
modulo `q` leaves the sum unchanged, and each remaining term has norm one. -/
private theorem norm_geom_sum_le_mod {z : ℂ} {q : ℕ} (hz : z ≠ 1) (hper : z ^ q = 1)
    (hunit : ‖z‖ = 1) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, z ^ k‖ ≤ ((m % q : ℕ) : ℝ) := by
  have hsum : (∑ k ∈ Finset.range m, z ^ k) = ∑ k ∈ Finset.range (m % q), z ^ k := by
    rw [geom_sum_eq hz, geom_sum_eq hz, pow_eq_pow_mod m hper]
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ Finset.range (m % q), ‖z ^ k‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow, hunit]

/-- On any integer interval, the character sum is bounded by the number of terms
left over after removing full periods. This also covers the empty interval. -/
theorem norm_sum_Icc_e_le_mod (a b : ℤ) {q : ℕ} {v : T} (hne : v ≠ 0) (hper : q • v = 0) :
    ‖∑ n ∈ Finset.Icc a b, e (n • v)‖ ≤ (((b + 1 - a).toNat % q : ℕ) : ℝ) := by
  have hz : e v ^ q = 1 := by rw [← e_nsmul, hper, e_zero]
  simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, add_zsmul, natCast_zsmul, e_add,
    e_nsmul, ← Finset.mul_sum, norm_mul, norm_e, one_mul]
  exact norm_geom_sum_le_mod (e_ne_one hne) hz (norm_e v) _

end TorsionKernel

/-- The box kernel of a nonzero frequency killed by a positive `q` has norm at most `q`. -/
theorem norm_sum_box_e_le_of_nsmul_eq_zero (N : ℕ) {q : ℕ} (hq : 0 < q) {v : T}
    (hne : v ≠ 0) (hper : q • v = 0) : ‖∑ n ∈ box N, e (n • v)‖ ≤ (q : ℝ) := by
  apply (TorsionKernel.norm_sum_Icc_e_le_mod (-(N : ℤ)) (N : ℤ) hne hper).trans
  exact_mod_cast (Nat.mod_lt _ hq).le

/-- Distinct points on grids of denominators `q₁` and `q₂` have off-diagonal box kernel
bounded by `q₁*q₂`, uniformly in `N` (including `N=0`). -/
theorem norm_sum_box_e_sub_le (N : ℕ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    {v v' : T} (hv : v ∈ torsionGrid q₁) (hv' : v' ∈ torsionGrid q₂) (hne : v ≠ v') :
    ‖∑ n ∈ box N, e (n • (v - v'))‖ ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
  apply norm_sum_box_e_le_of_nsmul_eq_zero N (Nat.mul_pos hq₁ hq₂) (sub_ne_zero.mpr hne)
  have h₁ : (q₁ * q₂) • v = 0 := by
    rw [Nat.mul_comm, mul_smul, (mem_torsionGrid_iff hq₁).mp hv, smul_zero]
  have h₂ : (q₁ * q₂) • v' = 0 := by
    rw [mul_smul, (mem_torsionGrid_iff hq₂).mp hv', smul_zero]
  rw [nsmul_sub, h₁, h₂, sub_self]

end
end E773
