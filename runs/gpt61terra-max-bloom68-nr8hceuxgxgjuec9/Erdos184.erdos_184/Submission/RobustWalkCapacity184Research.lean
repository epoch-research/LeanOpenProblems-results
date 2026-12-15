import Mathlib

/-!
# Kernel-checked arithmetic behind joint connector routing

This file proves only finite-sum collision accounting, a real-number
capacity implication, and generic parity-repair bookkeeping. It does NOT
formalize the Lovász local lemma, the existence of a parity forest, the
robust-walk graph theorem, or the Erdős–Gallai conjecture. See
`Submission/JointParityLocalLemma184Research.md`.
-/

open scoped BigOperators

namespace Erdos184.RobustWalkCapacityResearch

/-- Individual expected collision mass is at most the connector's expected
edge count times the total fractional edge-traffic budget. -/
theorem collision_mass_le_traffic {ι ε : Type*} [DecidableEq ι]
    (I : Finset ι) (E : Finset ε) (q : ι → ε → ℝ)
    (rho L : ℝ) (hrho : 0 ≤ rho)
    (hq : ∀ i ∈ I, ∀ e ∈ E, 0 ≤ q i e)
    (htraffic : ∀ e ∈ E, (∑ j ∈ I, q j e) ≤ rho)
    (hsize : ∀ i ∈ I, (∑ e ∈ E, q i e) ≤ L)
    {i : ι} (hi : i ∈ I) :
    (∑ e ∈ E, q i e * (∑ j ∈ I.erase i, q j e)) ≤ rho * L := by
  have herase (e : ε) (he : e ∈ E) :
      (∑ j ∈ I.erase i, q j e) ≤ ∑ j ∈ I, q j e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i I)
    intro j hj _
    exact hq j hj e he
  calc
    _ ≤ ∑ e ∈ E, q i e * rho := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left ((herase e he).trans (htraffic e he)) (hq i hi e he)
    _ = rho * (∑ e ∈ E, q i e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ ≤ rho * L := mul_le_mul_of_nonneg_left (hsize i hi) hrho

/-- The numerical hypothesis in the robust-walk router indeed makes
`2K * traffic <= 1/16`, even when the number of demands is only known
relative to the ambient order through a normalized value `a <= 1`. -/
theorem robust_walk_capacity (K c h r a : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hh : 0 < h) (ha : a ≤ 1)
    (hcap : 128 * K * (r + (K - 1) / c) ≤ h) :
    (2 * K * (4 * r + 4 * (K - 1) * a / c)) / h ≤ 1 / 16 := by
  have hcomp : (K - 1) * a / c ≤ (K - 1) / c := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hc)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 8 * K by nlinarith)
  apply (div_le_iff₀ hh).2
  calc
    2 * K * (4 * r + 4 * (K - 1) * a / c) =
        8 * K * r + 8 * K * ((K - 1) * a / c) := by ring
    _ ≤ 8 * K * r + 8 * K * ((K - 1) / c) := by linarith [hm]
    _ = 8 * K * (r + (K - 1) / c) := by ring
    _ ≤ (1 / 16) * h := by nlinarith [hcap]

/-- Removing a subset with the same boundary as the whole edge set leaves
zero boundary. The group and incidence weights are abstract; this lemma
alone does not construct the parity-correcting forest. -/
theorem boundary_sdiff_eq_zero {ε A : Type*} [DecidableEq ε] [AddCommGroup A]
    (H F : Finset ε) (w : ε → A) (hFH : F ⊆ H)
    (hboundary : (∑ e ∈ F, w e) = ∑ e ∈ H, w e) :
    (∑ e ∈ H \ F, w e) = 0 := by
  have hs := Finset.sum_sdiff hFH (f := w)
  rw [← hboundary] at hs
  exact add_right_cancel (hs.trans (zero_add _).symm)

/-- If the complement of a reserve has zero boundary, the reserve has the
same boundary as the entire graph. This is valid in particular over `ZMod 2`. -/
theorem reserve_boundary_of_even_source {ε A : Type*} [DecidableEq ε] [AddCommGroup A]
    (G R : Finset ε) (w : ε → A) (hRG : R ⊆ G)
    (heven : (∑ e ∈ G \ R, w e) = 0) :
    (∑ e ∈ R, w e) = ∑ e ∈ G, w e := by
  have hs := Finset.sum_sdiff hRG (f := w)
  rw [heven, zero_add] at hs
  exact hs

/-- Adjoining two edge sets adds at most the sum of their cardinalities,
including when the sets overlap the initial reserve or each other. -/
theorem added_edges_le {ε : Type*} [DecidableEq ε]
    (R₀ T F : Finset ε) :
    ((R₀ ∪ T ∪ F) \ R₀).card ≤ T.card + F.card := by
  have hsubset : (R₀ ∪ T ∪ F) \ R₀ ⊆ T ∪ F := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_union] at he ⊢
    tauto
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le T F)

#print axioms collision_mass_le_traffic
#print axioms robust_walk_capacity
#print axioms boundary_sdiff_eq_zero
#print axioms reserve_boundary_of_even_source
#print axioms added_edges_le

end Erdos184.RobustWalkCapacityResearch
