import Submission.CircleCount
import Submission.UnitLetters

/-! # Elekes's construction from subset sums of unit vectors -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- At the level of `k`-fold sums, the `(k+1)`-fold sums are centers of unit circles
with at least `k+1` witnesses: delete a summand in each of the possible ways. -/
theorem exists_subsetSum_configuration (m k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Finset ℝ², P.card = m.choose k ∧
      m.choose (k+1) ≤ (richUnitCircles P (k+1)).ncard := by
  classical
  obtain ⟨u, hu, hinj⟩ := exists_unitLetters m
  let F (t : Finset (Fin m)) := ∑ i ∈ t, u i
  let level (j : ℕ) := Finset.univ.powersetCard (α := Fin m) j
  let P := (level k).image F
  let S (t : Finset (Fin m)) : Sphere ℝ² := ⟨F t, 1⟩
  have hF : Function.Injective F := hinj
  have hlev (j : ℕ) : (level j).card = m.choose j := by
    simp [level, Finset.card_powersetCard]
  refine ⟨P, (Finset.card_image_of_injective _ hF).trans (hlev _), ?_⟩
  rw [← hlev, Set.ncard_eq_toFinset_card _ (richUnitCircles_finite P (by omega))]
  apply Finset.card_le_card_of_injOn S _ (fun t _ t' _ h => hF (congrArg Sphere.center h))
  intro t ht
  have ht' : t.card = k+1 := (Finset.mem_powersetCard.mp ht).2
  apply (Set.Finite.mem_toFinset _).mpr
  refine ⟨rfl, ?_⟩
  let A := P.filter (· ∈ S t)
  have hA : {p ∈ (P : Set ℝ²) | p ∈ S t}.ncard = A.card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  rw [hA, ← ht']
  apply Finset.card_le_card_of_injOn fun i => F (t.erase i)
  · intro i hi
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨t.erase i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, rfl⟩
      simp [Finset.card_erase_of_mem hi, ht']
    · apply mem_sphere'.mpr
      change dist (F t) (∑ j ∈ t.erase i, u j) = 1
      rw [dist_eq_norm, Finset.sum_erase_eq_sub hi]
      simpa [F] using hu i
  · intro i hi j _ hij
    exact (t.erase_inj hi).mp (hF hij)

end Erdos104
