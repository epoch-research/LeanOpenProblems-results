import Submission.PositiveFrameBounds
import Submission.HouseholderRows

/-! # The physical projector in the canonical positive frame -/
namespace Erdos1083.PositiveFrameBounds

/-- A root/whole-ray estimate in this single signed frame gives the physical
projector used in target interpolation and separation of blue segments. -/
theorem Bounds.projector {ι : Type*} {m q fee : ℕ} (h : Bounds ι m q fee) :
    HouseholderRows.Projector ι ℂ m q fee (frame m) where
  orth := (MixedFrameField.signedCayley_spec 0 1 (Or.inl rfl) _
    (CanonicalFrameField.uIndependent ℂ (CayleyCenter.Edge (m+1)))).1
  point E a b _ _ hD mass reg hreg hclip := h.point E a b hD reg mass hreg hclip
  ray E u _ _ _ hD reg hreg hclip := h.rays E u hD reg hreg hclip

end Erdos1083.PositiveFrameBounds
