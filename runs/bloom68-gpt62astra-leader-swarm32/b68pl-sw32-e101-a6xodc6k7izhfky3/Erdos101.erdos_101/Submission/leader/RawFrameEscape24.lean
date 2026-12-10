import Submission.FrameEscape24
/-! # Check unsheared escape. -/
namespace Erdos101.FrameEscape24
open CurveData24 SceneData14 Filter
variable (D : Family) (G : Register U D.s 4)
/-- The unsheared input to the moving-pencil obstruction, on the actual spatial row IDs. -/
theorem raw (keep : ∀ i, Finset (D.scene i).E) {K : ℕ} (hkeep : ∀ᶠ i in U, keep i ⊆ Finset.univ ∧ (Fintype.card (D.scene i).Sites)^2 ≤ K*(keep i).card) :
    ∀ (d : ℕ) (bad : FrameEscape24.RowID D → Finset (G.L × G.L)), (∀ l, (bad l).card ≤ d) →
      ∃ e : Events D.scene, (∀ᶠ i in U, e i ∈ keep i) ∧
        ∀ j : Fin 3, (G.κ (sx D.scene (hub D.scene e)),G.κ (sy D.scene (hub D.scene e))) ∉ bad ((slot D.scene j e : FrameEscape24.RowID D)) := by
  intro d bad hb
  obtain ⟨e,he,hj⟩ := FrameEscape24.escapable D G keep (hkeep.mono fun _ h=>h.2) 0 id d bad hb
  refine ⟨e,he,?_⟩
  intro j
  have hh := hj j
  change (G.κ (sx D.scene (hub D.scene e)) - 0 * G.κ (sy D.scene (hub D.scene e)), G.κ (sy D.scene (hub D.scene e))) ∉ bad _ at hh
  rw [zero_mul,sub_zero] at hh
  exact hh
end Erdos101.FrameEscape24
#print axioms Erdos101.FrameEscape24.raw
