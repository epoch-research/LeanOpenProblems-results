import Submission.Params

/-! # Ordered tags for the shift graph -/

namespace Erdos595.Sizes
universe u

private def Index (D : Type u) : Type u := Set (Set D)

private noncomputable instance (D : Type u) : LinearOrder (Index D) := by
  classical exact linearOrderOfSTO WellOrderingRel

/-- Shift graphs on well-orders have arbitrarily high chromatic number. -/
theorem large_shift (D : Type u) :
    ∃ (I : Type u) (_ : LinearOrder I), WellFoundedLT I ∧
      ∀ d : Tag I → D, ∃ t s : Tag I, t.tgt = s.src ∧ d t = d s := by
  classical
  let I := Index D
  refine ⟨I, inferInstance, ⟨WellOrderingRel.isWellOrder.wf⟩, ?_⟩
  intro d
  by_contra h
  let S : I → Set D := fun a => {q : D | ∃ b, ∃ hab : a < b, d ⟨a,b,hab⟩ = q}
  have aux {a b : I} (hab : a < b) : S a ≠ S b := by
    intro eq
    let t : Tag I := ⟨a,b,hab⟩
    have ht : d t ∈ S a := ⟨b,hab,rfl⟩
    obtain ⟨c,hbc,hc⟩ := eq ▸ ht
    exact h ⟨t,⟨b,c,hbc⟩,rfl,hc.symm⟩
  have hinj : Function.Injective S := by
    intro a b e
    exact le_antisymm (le_of_not_gt fun hba => aux hba e.symm)
      (le_of_not_gt fun hab => aux hab e)
  exact Function.cantor_injective S hinj

end Erdos595.Sizes
