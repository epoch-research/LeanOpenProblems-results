import Submission.FrameMenu
import Submission.PinnedFrameGates

/-! Actual two-layer frame menu on ordinary pinned robust snapshots. -/
namespace Erdos104.FrontDesign

theorem frames : Frames SeedCircuit.template_num (fun _ ↦ SeedCircuit.template_den) :=
  fun J _ hε ↦ PinnedFrameGates.frame_charts J hε

end Erdos104.FrontDesign
