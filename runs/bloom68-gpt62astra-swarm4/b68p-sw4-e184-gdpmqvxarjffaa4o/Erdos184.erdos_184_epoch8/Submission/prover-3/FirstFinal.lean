import Submission.Targets
import Submission.FirstOracle
import Submission.EarExecute
import Submission.BoundaryPlan

/-!
# Closing the paired outside ears at the outer dense node

Pairing at every exterior vertex leaves at most one spoke per such vertex. The paired
spokes form short ears. Batching and routing these gives one legal partition using only
a controlled-degree edge set inside the old core, ready for the recursive quotient lift.
-/
namespace EG
open SimpleGraph Finset OuterNumbers EarExtract
universe u

theorem first_step : FirstStep.{u} := by
  intro V _ _ G _ B z P hz _ hR lad ht horder hcut
  have hnum := of_ladder hz lad.scale_upper (B.ladder_bounds lad).1
  have hR' : B.R = R B.S.card z := hR
  have hc (y : V) (hy : y ∈ B.Y) : (B.N y).card ≤ B.R := by
    rw [hR']; exact ((B.ladder_bounds lad).2 y hy).le.trans hnum.endpoint
  obtain ⟨p, hp, heq, hk, hn, hl⟩ := boundaryPlan P B.N
    (B.disjoint_Y_D.mono_right B.hXD)
    (fun _ _ ↦ (Finset.filter_subset _ _).trans B.A_sub_X)
    B.fiber_count_le (fun y hy ↦ (hc y hy).trans (by omega))
  have hsp : spokes B.Y id B.N = B.bedges.val := B.bedges_val.symm
  have hcard : (spokes B.Y id B.N).card = B.bedges.card := congrArg Multiset.card hsp
  rw [hcard] at hk hn
  have hj : p.jobs ≤ B.mOut + B.S.card := (hn.trans B.bedges_card_le).trans (Nat.le_add_right ..)
  have hroom := FirstOracle.execute_room hnum hj (le_rfl : Dcap B.S.card z ≤ _)
  rw [← hR'] at hroom
  have hD : 2*Λ B.S.card z + B.R ≤ Dcap B.S.card z := by rw [hR']; unfold Dcap; omega
  obtain ⟨U, hpart, hon, hreg, _, hinc⟩ := p.execute hp (fun c ↦ P.subset c.property)
    (fun v ↦ (hl v).trans (B.fiber_count_le v)) hnum.Λ_pos hD hroom
    (FirstOracle.first P hnum horder hcut)
  refine ⟨leftLabels B.Y B.N, port id B.N, leftLabels_subset .., fun _ hy ↦ port_mem id hy,
    p.edges, heq.trans hsp, U, ?_, hinc, hpart.mono ?_⟩
  · intro e he
    exact mem_filter.mpr ⟨mem_sym2_iff.mpr (hon e he).2, (hreg e he).1⟩
  · have hdiv : B.bedges.card / B.R ≤ B.mOut / B.R := Nat.div_le_div_right B.bedges_card_le
    have htotal := hnum.class_cost lad.scale_size ht
    rw [← hR'] at htotal
    omega

end EG
