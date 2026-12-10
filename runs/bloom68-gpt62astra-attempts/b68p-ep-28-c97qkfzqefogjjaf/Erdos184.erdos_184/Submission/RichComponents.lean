import Submission.Stages
import Submission.RichComponentsGraph
import Submission.RichComponentsPacking

/-! # Batching the edges internal to rich components

The supports are the pullbacks to `X \ R` of the connected components on
classes. We batch each support separately, charging only its own vertices.
The uniform cutoff does not depend on the vertex type or the solver.
-/

namespace EG.Route

open Filter

universe u

/-- The raw routing stage: all retained edges are partitioned by compatible
jobs, and the edges between different rich components are sparse. -/
theorem rawStage : RawStage.{u} := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro V _ solve U E X R P hc hG hX hP
  classical
  let W := X \ R
  have hWX : W ⊆ X := Finset.sdiff_subset
  have hnW : W.card ≤ n := hc ▸ Finset.card_le_card (hWX.trans hX)
  obtain ⟨T, hcover, hd, hlink, hoff⟩ := RichComponents.exists_regions n E hP.toIsPartitionOf hWX
  have hs {A : Finset V} (hA : A ∈ T) : A ⊆ W := hcover ▸ Finset.subset_biUnion_of_mem id hA
  obtain ⟨bs, hb⟩ := RichComponents.pack_regions solve hG T
    (fun _ hA => (Finset.card_le_card (hs hA)).trans hnW) hd hlink
  rw [hcover] at hb
  have hsub : T.biUnion (inside E) ⊆ inside E W := by
    apply Finset.biUnion_subset_iff_forall_subset.mpr
    intro A hA e he
    obtain ⟨hE, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, hv.trans (hs hA)⟩
  refine ⟨_, hsub, bs, hb.toPacking, hb.compatible, hb.batch_count.trans (Nat.mul_le_mul_left _ hnW),
    hb.rod_count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnW)), hb.width, hoff.trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn'
  calc
    (P.card : ℝ)^2 * (n : ℝ)^(1.50 : ℝ) ≤ ((n : ℝ)^(0.02 : ℝ))^2 * (n : ℝ)^(1.50 : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hP.count_le _)
        (Real.rpow_nonneg hpos.le _)
    _ = (n : ℝ)^(1.54 : ℝ) := by
      rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
      norm_num
    _ ≤ (n : ℝ)^(1.545 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

end EG.Route
