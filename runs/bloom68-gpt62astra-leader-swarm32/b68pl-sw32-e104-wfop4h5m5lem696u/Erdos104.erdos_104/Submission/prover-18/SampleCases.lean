import Submission.NativeTriage
import Submission.StaticSeedPair

/-! # Classification of the actual retained sample

All incidences and distinctness tests use the same retained mark. The finite
counts are on the selected marks and the active labels of their original row.
-/

namespace Erdos104.StaticSeedInput.Sample
open Filter Finset GermSeeds SevenDegree SplitGerms
open scoped Erdos104.StaticFront Erdos104.SplitGerms

/-- The normalized single- or double-square alternatives for the canonical
moving legs and the observed static point and center, with no extra inputs. -/
theorem classified {P : StaticFront.Sequence} (S : Sample P) :
    PairedCases.Branch S.V bar S.πB S.πC S.leftBase S.rightBase S.jointBase S.B S.C
      (pt S.V (onPt (algebraMap kC LC) ∘ S.A)) (pt S.V S.Q) := by
  classical
  have width (n : ℕ) (r : Fin 3) :
      Fintype.card (MarkRows.Active (S.sel.H n) (fun e ↦ (P.row n).flag e r)) ≤ Scale P n :=
    (Fintype.card_coe _).le.trans ((card_le_univ _).trans ((P.row n).sites_le r))
  refine PairedCases.triage S.V S.generic
    (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).b) (fun n ↦ MarkRows.slot (S.sel.H n) (P.row n).c)
    S.πB S.πC (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (D := SevenSeeds.densityLoss 2 P.D 7)
    P.atTop_width (.of_forall fun n ↦ by simpa only [Fintype.card_coe] using S.substantial n)
    (.of_forall fun n ↦ (card_le_univ _).trans (width n 0))
    (.of_forall fun n ↦ (card_le_univ _).trans (width n 1))
    starOver S.bs S.cs S.rowsB S.rowsC (.of_forall fun m j ↦ ⟨S.realSeedB m.1 j, S.realSeedC m.1 j⟩)
    S.A S.Q (fun n ↦ (P.row n).split.inj_Z.comp Subtype.val_injective) ?_
  intro m
  obtain ⟨hab, hac, hbc⟩ := S.distinct m
  obtain ⟨ha, hb, hc⟩ := S.marked m
  exact ⟨fun h ↦ hab (congrArg Prod.fst h), fun h ↦ hac (congrArg Prod.fst h),
    fun h ↦ hbc (congrArg Prod.fst h), hit_rev ha, hit_rev hb, hit_rev hc⟩

end Erdos104.StaticSeedInput.Sample
