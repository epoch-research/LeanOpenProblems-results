import Submission.Proof.Work.WeightPrice13
import Submission.Proof.Work.RadicalCarrier22

/-! # Fiber weights of projected canonical points

Off the kernel, the integral mass of a downstairs containment trace equals the number
of upstairs points in its full inverse image, restricted to the off-kernel sample.
The order shift for that inverse image pays exactly the normalizing factor `R^r`.
-/

namespace Erdos1083.RadicalWeights22

open Finset Module PolarClaims5 RadicalCarrier22
open QuadricCore (Carrier)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open Classical in
/-- The points which project nontrivially. -/
noncomputable def off (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) : Finset (Space V) :=
  Y.filter fun S => ¬ S ≤ π.ker

open Classical in
/-- Distinct projected points; multiplicity is recorded separately by `weight`. -/
noncomputable def imagePts (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) : Finset (Space W) :=
  (off π Y).image (·.map π)

open Classical in
/-- The integral multiplicity of a downstairs point, counting only off-kernel sites. -/
noncomputable def weight (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) (T : Space W) : ℕ :=
  ((off π Y).filter fun S => S.map π = T).card

@[simp] theorem mem_off {π : V →ₗ[ℝ] W} {Y : Finset (Space V)} {S : Space V} :
    S ∈ off π Y ↔ S ∈ Y ∧ ¬ S ≤ π.ker := by
  classical exact mem_filter

theorem mem_imagePts {π : V →ₗ[ℝ] W} {Y : Finset (Space V)} {T : Space W} :
    T ∈ imagePts π Y ↔ ∃ S ∈ off π Y, S.map π = T := by
  classical exact mem_image

/-- Counting every image point with multiplicity recovers the off-kernel population. -/
theorem sum_weight_eq_card_off (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) :
    ∑ T ∈ imagePts π Y, weight π Y T = (off π Y).card := by
  classical
  exact (card_eq_sum_card_image (fun S : Space V => S.map π) (off π Y)).symm

/-- With an arbitrary score, the same fiber count recovers the sum of upstairs scores. -/
theorem sum_weight_image (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) (v : Space W → ℝ) :
    ∑ T ∈ imagePts π Y, (weight π Y T : ℝ) * v T = ∑ S ∈ off π Y, v (S.map π) := by
  classical
  simpa only [imagePts, weight, nsmul_eq_mul] using
    (Finset.sum_comp (s := off π Y) v (fun S : Space V => S.map π)).symm

/-- The normalized sum formula; take `H = (R^r : ℕ)` for the weights in `weightedGood_image`. -/
theorem sum_weight_image_div (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) (H : ℝ) (v : Space W → ℝ) :
    ∑ T ∈ imagePts π Y, ((weight π Y T : ℝ) / H) * v T = (∑ S ∈ off π Y, v (S.map π)) / H := by
  rw [← sum_weight_image π Y v, sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div ..

/-- Exact pullback of the integral mass in any downstairs subspace (not just a carrier). -/
theorem sum_weight_inside (π : V →ₗ[ℝ] W) (Y : Finset (Space V)) (J : Space W) :
    ∑ T ∈ inside (imagePts π Y) J, weight π Y T = (inside (off π Y) (J.comap π)).card := by
  classical
  calc
    _ = ((off π Y).filter fun S => S.map π ∈ inside (imagePts π Y) J).card :=
      sum_card_fiberwise_eq_card_filter _ _ (fun S : Space V => S.map π)
    _ = _ := by
      apply congrArg Finset.card
      ext S
      simp only [mem_filter, mem_inside]
      exact ⟨fun h => ⟨h.1, Submodule.map_le_iff_le_comap.mp h.2.2⟩,
        fun h => ⟨h.1, mem_imagePts.mpr ⟨S, h.1, rfl⟩, Submodule.map_le_iff_le_comap.mpr h.2⟩⟩

variable [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {B' : LinearMap.BilinForm ℝ W}

/-- A rank-zero kernel contains no canonical projective point, not even one exceptional site. -/
theorem inside_kernel_eq_empty_of_finrank_zero (π : V →ₗ[ℝ] W) {Y : Finset (Space V)}
    (hmem : ∀ S ∈ Y, Carrier B 0 S) (hr : finrank ℝ π.ker = 0) : inside Y π.ker = ∅ := by
  apply eq_empty_of_forall_notMem
  intro S hS
  obtain ⟨hSY, hle⟩ := mem_inside.mp hS
  have hrS := (carrier_zero_iff.mp (hmem S hSY)).1
  have hdim := Submodule.finrank_mono hle
  omega

/-- Discarding the projective center costs at most the cap of its null flat (also for `r = 0`). -/
theorem inside_kernel_card (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π)
    (hB : ∀ x y, B x y = B' (π x) (π y)) {b R : ℕ} {Y : Finset (Space V)}
    (hY : Good (Carrier B) (b + finrank ℝ π.ker) 0 R Y) :
    (inside Y π.ker).card ≤ R ^ (finrank ℝ π.ker - 1) := by
  by_cases hr : 0 < finrank ℝ π.ker
  · have hker := (pullback_carriers π hπ hB).2.1 hr
    simpa only [Nat.sub_zero] using hY.cap _ (Nat.zero_le _) (by omega) _ hker
  · rw [inside_kernel_eq_empty_of_finrank_zero π hY.mem_carrier (by omega)]
    exact Nat.zero_le _

/-- A good upstairs blue sample gives a normalized weighted-good sample of distinct
points downstairs. All positive-order caps and the individual weight bound use full
pullbacks; the distinct-point cap at order zero uses equality of nested lines. -/
theorem weightedGood_image (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π)
    (hB : ∀ x y, B x y = B' (π x) (π y)) {b R : ℕ} (hb : 0 < b) (hR : 1 ≤ R)
    {Y : Finset (Space V)} (hY : Good (Carrier B) (b + finrank ℝ π.ker) 0 R Y) :
    GoodSample13.WeightedGood (Carrier B') b 0 R 1 (b + finrank ℝ π.ker) (imagePts π Y)
      (fun i => (weight π Y i : ℝ) / (R ^ finrank ℝ π.ker : ℕ)) := by
  classical
  let _ : FiniteDimensional ℝ W := Module.Finite.of_surjective π hπ
  let r := finrank ℝ π.ker
  obtain ⟨hpull, _, hmap⟩ := pullback_carriers π hπ hB
  have hmem (T) (hT : T ∈ imagePts π Y) : Carrier B' 0 T := by
    obtain ⟨S, hS, rfl⟩ := mem_imagePts.mp hT
    obtain ⟨hSY, hSK⟩ := mem_off.mp hS
    exact hmap S (hY.mem_carrier S hSY) hSK
  have hcap (l : ℕ) (hl : l < b) (J : Space W) (hJ : Carrier B' l J) :
      ∑ T ∈ inside (imagePts π Y) J, weight π Y T ≤ R ^ (l + r) := by
    rw [sum_weight_inside]
    have hsub : inside (off π Y) (J.comap π) ⊆ inside Y (J.comap π) := by
      intro S hS
      obtain ⟨hSY, hSJ⟩ := mem_inside.mp hS
      exact mem_inside.mpr ⟨(mem_off.mp hSY).1, hSJ⟩
    apply (card_le_card hsub).trans
    simpa only [Nat.sub_zero] using
      hY.cap (l + r) (Nat.zero_le _) (Nat.add_lt_add_right hl r) _ (hpull l J hJ)
  have hoff : (off π Y).card ≤ R ^ (b + r) :=
    (card_le_card (show off π Y ⊆ Y from fun S h => (mem_off.mp h).1)).trans (by
      simpa only [Nat.sub_zero] using hY.size)
  refine WeightPrice13.of_counts (R ^ r) (pow_pos hR _) (weight π Y) ?_ hmem ?_
    (card_image_le.trans hoff) ?_ ?_
  · intro T hT
    have hTJ : T ∈ inside (imagePts π Y) T := mem_inside.mpr ⟨hT, le_rfl⟩
    apply (single_le_sum (fun i _ => Nat.zero_le (weight π Y i)) hTJ).trans
    simpa only [Nat.zero_add] using hcap 0 hb T (hmem T hT)
  · intro J hJ
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨J, fun T hT => mem_singleton.mpr ?_⟩
    obtain ⟨hTi, hTJ⟩ := mem_inside.mp hT
    exact Submodule.eq_of_le_of_finrank_eq hTJ
      ((carrier_zero_iff.mp (hmem T hTi)).1.trans (carrier_zero_iff.mp hJ).1.symm)
  · rw [sum_weight_eq_card_off]
    simpa only [Nat.sub_zero, mul_one, pow_add, mul_comm (R ^ b)] using hoff
  · intro l _ hl J hJ
    simpa only [Nat.sub_zero, mul_one, pow_add, mul_comm (R ^ l)] using hcap l hl J hJ

end Erdos1083.RadicalWeights22
