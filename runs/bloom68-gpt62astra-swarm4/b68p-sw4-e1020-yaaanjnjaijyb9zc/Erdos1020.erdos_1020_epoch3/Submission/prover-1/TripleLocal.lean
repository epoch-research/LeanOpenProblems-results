import Submission.TripleLabels
import Submission.Width
import Submission.Local3Base

/-!
# From the eleven-vertex inequality to the rank-three two-layer bound

Select three blocks of a frame, keeping the two hole vertices. `TripleLabels.t`
orders each of the four parts separately, so even interleaved frames induce the
zone shifts required by the local theorem. We restrict both the pairs and the
*missing* triples, apply the local inequality, and sum over the block choices.
-/

namespace Erdos1020.TripleLocal
open Finset TriplePartition TripleLabels Shifts

variable {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}

/-- The full pullbacks (not traces) of the two layers satisfy the verifier's
hypotheses. A forbidden local partition would extend to a matching by padding
with the `s-3` unused blocks. -/
theorem pull_admissible (fr : Frame L F) (J : Finset (Fin s)) (hJ : J.card = 3)
    (ha : TriplePartition.Admissible (s+1) L F) (hL : LeftShifted L) (hF : LeftShifted F) :
    Local3.Admissible (pull (t fr J hJ) L) (pull (t fr J hJ) F) where
  pairs := fun _ he ↦ pull_sized _ ha.pairs he
  triples := fun _ he ↦ pull_sized _ ha.triples he
  upper := fun _ he _ hx ↦ insert_mem_pull _ ha.nested he hx
  pairShift := fun _ he _ hx _ hy hlt hz ↦ shift_mem_pull fr J hJ hL he hx hy hlt hz
  tripleShift := fun _ he _ hx _ hy hlt hz ↦ shift_mem_pull fr J hJ hF he hx hy hlt hz
  noHole := by
    change hole ∉ pull (t fr J hJ) L
    simpa only [mem_pull, map_hole] using fr.hole_notMem
  hasBlock := by
    intro i
    change block i ∈ pull (t fr J hJ) F
    simpa only [mem_pull, map_block] using fr.block_mem (j J hJ i)
  hasArm := by
    intro i
    change insert (arm i) hole ∈ pull (t fr J hJ) F
    simpa only [mem_pull, map_insert, map_arm, map_hole] using fr.arm_edge (j J hJ i)
  edgeArm := fun _ he hd ↦ edge_arm_pull fr J hJ he hd
  noPartition := fun _ ha' _ hb _ hc _ hd ↦ noPartition_pull fr J hJ ha ha' hb hc hd

/-- Identify the verifier's weighted sum with the block-support sum used in averaging. -/
theorem sum_pull_restrict (fr : Frame L F) (J : Finset (Fin s)) (hJ : J.card = 3)
    (A : Finset (Finset (Fin (3*s+2)))) :
    (∑ e ∈ pull (t fr J hJ) A, Local3.weight s (Local3.width e)) =
      ∑ e ∈ Width.restrict A (Width.blockSupport fr.block) J,
        Local3.weight s (Width.blockSupport fr.block e).card := by
  rw [Width.restrict_blockSupport fr.block_disjoint fr.cover]
  exact sum_pull_width fr J hJ A (Local3.weight s)

/-- The inequality at a single value of `s` suffices for every frame of that size. -/
theorem frameBound_of_local (hs : 3 ≤ s)
    (hloc : ∀ A R, Local3.Admissible A R → Local3.Goal A R s) : FrameBound s := by
  intro L F ha hL hF fr
  let D := (univ : Finset (Fin (3*s+2))).powersetCard 3 \ F
  have wd := Width.card_blockSupport_le fr.block fr.block_disjoint
  have bound : (2*s+2).choose 3 * L.card ≤ ((3*s+2).choose 2 - (2*s+2).choose 2) * D.card := by
    refine Width.transfer_three (σ := Width.blockSupport fr.block) (τ := Width.blockSupport fr.block)
      (w := Local3.weight s) hs ?_ ?_ rfl rfl rfl rfl ?_
    · intro e he
      exact (wd e).trans (by rw [ha.pairs he]; decide)
    · intro e he
      exact (wd e).trans_eq (mem_powersetCard.mp (mem_sdiff.mp he).1).2
    · intro J hJ
      have hc := (mem_powersetCard.mp hJ).2
      rw [← sum_pull_restrict fr J hc L, ← sum_pull_restrict fr J hc D]
      simp only [D, pull_sdiff, pull_powersetCard_univ]
      exact hloc _ _ (pull_admissible fr J hc ha hL hF)
  have hcard : D.card = (3*s+2).choose 3 - F.card := by
    simp only [D, card_sdiff_of_subset (subset_powersetCard_univ_iff.mpr ha.triples),
      card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcard, mul_comm _ ((3*s+2).choose 3 - F.card)] at bound
  simpa only [Interpolate.B, show 3*s+2-s = 2*s+2 by omega] using bound

/-- A certificate-independent interface: supply `@Local3.weighted` from `Submission.Local3`,
or any proof of the same finite theorem. No partition or shiftedness is assumed in `TwoLayer`. -/
theorem twoLayer_of_local
    (hloc : ∀ L R, Local3.Admissible L R → ∀ s, 3 ≤ s → Local3.Goal L R s)
    (s : ℕ) (hs : 3 ≤ s) : LayerReduction.TwoLayer 3 (s+1) :=
  (twoLayer_iff_frameBound s).mpr (frameBound_of_local hs fun L R h ↦ hloc L R h s hs)

end Erdos1020.TripleLocal
