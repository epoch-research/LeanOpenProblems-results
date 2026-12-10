import Submission.TangentRun
import Submission.RunExits

/-! The exceptional endpoint loss of a tangent run is exactly its two disjoint spill sets. -/
namespace Erdos104.ExceptionalSpill

open Finset ParabolicFiber TangentRun

private theorem mem_image_iff_persists {I L : Type*} [DecidableEq L]
    (g : I → L) (T : Finset I) (e : I) : g e ∈ T.image g ↔ Persists g T e := by
  constructor
  · intro h
    obtain ⟨j, hj, hje⟩ := mem_image.mp h
    exact ⟨j, hj, hje.symm⟩
  · rintro ⟨j, hj, hej⟩
    exact mem_image.mpr ⟨j, hj, hej.symm⟩

variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (P : ParabolicScale.Family I A B C F)
    [NeZero (2 : FixedSpokes.Residue v)] {E T : Finset I}

/-- An erased mark cannot have both its B and its C label at the endpoint. -/
theorem spill_disjoint (H : Reach v P E T) : Disjoint (spillB P E T) (spillC P E T) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro e hB hC
  obtain ⟨he, hT, _, hc⟩ := mem_filter.mp hB
  obtain ⟨_, _, _, hb⟩ := mem_filter.mp hC
  exact hT ((whole v P H).noA e he hb hc)

variable [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Of the three pairs of surviving labels in `RunExits.exceptional`, only AB and CA
can occur outside the endpoint. They are precisely `spillC` and `spillB`, respectively. -/
theorem exceptional_eq (H : Reach v P E T) :
    RunExits.exceptional E T P.a P.b P.c = spillB P E T ∪ spillC P E T := by
  ext e
  simp only [RunExits.exceptional, spillB, spillC, mem_union, mem_filter, mem_sdiff,
    mem_image_iff_persists]
  constructor
  · rintro ⟨⟨he, hT⟩, ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩⟩
    · exact Or.inr ⟨he, hT, ha, hb⟩
    · exact (hT ((whole v P H).noA e he hb hc)).elim
    · exact Or.inl ⟨he, hT, ha, hc⟩
  · rintro (⟨he, hT, ha, hc⟩ | ⟨he, hT, ha, hb⟩)
    · exact ⟨⟨he, hT⟩, Or.inr (Or.inr ⟨hc, ha⟩)⟩
    · exact ⟨⟨he, hT⟩, Or.inl ⟨ha, hb⟩⟩

theorem card_exceptional_eq (H : Reach v P E T) :
    (RunExits.exceptional E T P.a P.b P.c).card = (spillB P E T).card + (spillC P E T).card := by
  rw [exceptional_eq v P H, card_union_of_disjoint (spill_disjoint v P H)]

theorem card_exceptional_le (H : Reach v P E T) :
    (RunExits.exceptional E T P.a P.b P.c).card ≤ (spillB P E T).card + (spillC P E T).card :=
  (card_exceptional_eq v P H).le

end Erdos104.ExceptionalSpill
