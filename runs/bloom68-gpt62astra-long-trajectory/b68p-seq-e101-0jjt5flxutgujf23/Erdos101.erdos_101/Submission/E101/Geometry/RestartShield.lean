import Submission.E101.Geometry.RestartWindow

/-! # Shield in the priced alphabet, return a subdrawing on original names

Flatten the two crops (restrict to the separated rows, then take the live
mask) to a *single* restriction of the original diagram. In particular the
new lines are neither rank curves nor transports of anonymous lines.
-/
namespace E101.Restart
noncomputable section
open Finset
open scoped Classical

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {Z : Finset R}

/-- The input wire bound need hold only on `D.witnessWires Z`. Wires not
used by a successful row are not put back in the final alphabet. -/
theorem shield_subrows {P : Shield.Bounds} {o : ℝ × ℝ} {m η L : ℝ} {hm : 0 < m}
    (H : (frame D Z o m hm).VisibleWindow P univ 0 L) (hη : 0 < η) :
    ∃ T ⊆ Z, (frame D T o m hm).Shielded η univ univ ∧
      (frame D T o m hm).VisibleWindow (P.thinned η) univ 0 L := by
  let E := frame D Z o m hm
  obtain ⟨b, s, _, sh, _, _, count⟩ := E.exists_shielded_crop H hη
  let T : Finset R := s.image Subtype.val
  have size : T.card = s.card := card_image_of_injective _ Subtype.val_injective
  have sub : T ⊆ Z := image_subset_iff.mpr fun r _ => r.property
  let lift (r : T) : Z := ⟨r.val, sub r.property⟩
  have maps (r : T) : lift r ∈ s := by
    obtain ⟨p, hp, he⟩ := mem_image.mp r.property
    exact (show p = lift r from Subtype.ext he) ▸ hp
  have mono : D.witnessWires T ⊆ D.witnessWires Z := by
    intro w hw
    obtain ⟨r, hr, j, rfl⟩ := FourDiagram.mem_witnessWires.mp hw
    exact D.slot_mem_witnessWires Z r (sub hr) j
  let wire (w : D.witnessWires T) : D.witnessWires Z := ⟨w.val, mono w.property⟩
  have used (w : D.witnessWires T) : ∃ r : T, ∃ j, (frame D T o m hm).slot r j = w := by
    obtain ⟨r, hr, j, he⟩ := FourDiagram.mem_witnessWires.mp w.property
    exact ⟨⟨r,hr⟩, j, Subtype.ext he⟩
  have live (w : D.witnessWires T) : wire w ∈ b := by
    obtain ⟨r, j, e⟩ := used w
    have he : E.slot (lift r) j = wire w := Subtype.ext (congrArg (fun v : D.witnessWires T => v.val) e)
    exact he ▸ sh.live (lift r) (maps r) j
  refine ⟨T, sub, ⟨fun _ _ _ => mem_univ _, ?_, ?_⟩, ⟨H.one_le, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w _; obtain ⟨r,j,he⟩ := used w; exact ⟨r,mem_univ _,j,he⟩
  · intro p _ w _ other
    exact sh.guard (lift p) (maps p) (wire w) (live w) (fun j e => other j (Subtype.ext (congrArg (fun v : D.witnessWires Z => v.val) e)))
  · exact fun p _ => H.box (lift p) (mem_univ _)
  · intro p _ q _ ne
    have hne : lift p ≠ lift q := fun e => ne (Subtype.ext (congrArg (fun r : Z => r.val) e))
    exact @H.separated (lift p) (mem_univ _) (lift q) (mem_univ _) hne
  · exact fun w => H.speed (wire w)
  · rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card mono)).trans (by simpa only [Fintype.card_coe, Shield.Bounds.thinned] using H.wires)
  · rw [card_univ, Fintype.card_coe, size]; exact count

end
end E101.Restart
