import Submission.OpenSample14
import Submission.OrbitPairedPins104
import Submission.PairedClean104

/-! # A fixed field and physical pin diagram on the retained sample -/
namespace Erdos104.CodeReader
open Stationary Stationary.Palm.Rank MeasureTheory Filter

/-- The seed field and the persistent pin diagram use the coordinates of the same
retained sample. The only external estimate is on finite clean paired configurations. -/
theorem Opened.field_of_paired (Y : Opened) (clean : PairedTransfer.PairedCleanEstimate) :
    ∃ F : Subfield Hyperreal, Algebra.EssFiniteType ℚ F ∧
      Nonempty (CofullPins.Diagram F (Hyperreal × Hyperreal) ℕ atTop) := by
  let : IsFiniteMeasure (rawLaw Y.μ) := mark_law_finite Y.μ
  let P : OrbitDrawing.Physical Y.e := {
    q := Y.q
    p := fun t => Y.p t.val
    site_inj := Y.draw.site_inj
    p_next := fun t => by
      change Y.p (Y.e t).val = Y.p t.val
      rw [Y.facts.matched t]
      exact Y.cert.step_label _ t.property
    role_inj := fun _ hx => Y.draw.role_injective hx
    unit := fun t => RealLens.inc_comm.mp (Y.draw.unit (s := t.val) t.property) }
  have hch : P.SiteChords (PalmShell.sites Y.C shift Y.x) :=
    fun _ hx _ i j hij => Y.draw.transcendental (i := i) (j := j) hx hij
  let hf := PalmShell.noCycles_of_raw Y.facts.matched Y.cert.no_cycle
  let J := Y.facts.joinCertified Y.sf Y.hN Y.cert
  have hs : 1 ≤ Y.N := (by decide : 1 ≤ 2).trans Y.hN
  obtain ⟨n, -, hd⟩ := P.exists_fixed_pin_diagram_of_areaControl_paired Y.ctl
    MarkSystem.weight_nonneg Y.facts.root_active Y.facts.hjump_delta hf J.decor Y.N hs J.hreg
    (PalmShell.budget Y.hN) (PalmShell.minSpeed_pos Y.hN) Y.C.threshold_pos
    (PalmShell.threshold_le_one Y.C) ⟨0, Y.origin.1, Y.origin.2⟩ hch J.hrec
    (PairedTransfer.realPaired_of_clean clean)
  exact ⟨_, inferInstance, hd⟩

end Erdos104.CodeReader
