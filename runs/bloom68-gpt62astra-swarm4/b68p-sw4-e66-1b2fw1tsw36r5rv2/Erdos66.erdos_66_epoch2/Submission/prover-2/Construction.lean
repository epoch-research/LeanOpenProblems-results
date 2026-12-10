import Submission.E66NearClipAssembly
import Submission.E66PaidFarNative
import Submission.E66NativeMean

/-! The near, intermediate and remaining representations for the same physical plan. -/
noncomputable section
namespace E66Construction
open E66Cohort E66RowTags E66NearClipAssembly E66PaidMedium Filter
open scoped Topology

private theorem joint (inner : ℕ → ℕ) (outer : Charge {}) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep A n : ℝ) / Real.log n) atTop (𝓝 Real.pi) := by
  let F := tuned inner outer
  let P := plan F
  have hcal := E66Near.eventually_nearDyad_of_time (P := P) (C := F.time) (level := F.level)
    rfl F.period_eq F.time_geometry F.level_le F.shape_poly F.count_poly F.spacing_poly
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hfull : Tendsto (fun n ↦ E66BiGate.mean P n (E66Assemble.near P n) / Real.log n) atTop (𝓝 (Real.pi/2)) := by
    apply (E66NativeMean.supply F (installedPolicy F)).full_near (C := F.time) (level := F.level)
      rfl F.period_eq F.time_geometry F.level_le F.shape_poly F.count_poly F.spacing_poly
      (Eventually.of_forall fun _ ↦ le_rfl)
    filter_upwards [frames F (monitors F) (E66RowLocal.Policy.span F.schedule)] with k hf n _ hn a ha
    have hl := (E66Near.mem_leftnear_iff.mp ha).1
    have ho := E66Near.leftnear_ordered ha
    have hright := (Nat.sub_le n a).trans_lt hn
    exact (hf a (n-a) ⟨hl,ho.trans hright⟩ ⟨hl.trans ho.le,hright⟩).1
  exact E66Assemble.settle (P := P) (test := E66NearKey.Smooth P) (E66RowLocal.Policy.few P.layout)
    (nearGates inner outer) F.time.era_mono
    (E66NearCaps.period_mono_of_time (P := P) F.time_geometry F.period_eq) hcal (E66NearReal.D₀_pos F)
    hfull (tinyMean inner outer) (eligible inner outer) (degree inner outer) (profile F)
    (bad1 inner outer) (E66PaidFar.tuned_rawTail inner outer)

theorem exists_ordered_limit : ∃ A : Set ℕ, Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep A n : ℝ) / Real.log n) atTop (𝓝 Real.pi) :=
  joint (fun _ ↦ 0) (fun _ _ _ _ ↦ 0)

end E66Construction
