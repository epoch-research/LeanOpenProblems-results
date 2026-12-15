import Submission.L.Pair
import Submission.L.Fund
import Submission.L.Pass
import Submission.L.Read

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

theorem Sum.thick {f : Line z → ℝ} {w : ℝ} (h : Sum f w) (hw : 0 < w) :
    Thick (fun l => 0 < f l) := by
  obtain ⟨g,hg,h1,rfl⟩ := h
  obtain ⟨ε,he,H,hm⟩ := has_mass hg hw hg.tend
  refine ⟨_,⟨hm,H,Eventually.of_forall fun _ => Finset.filter_subset _ _⟩,fun l hl => ?_⟩
  change 0 < f l; rw [← h1]; exact he.trans_le (ge_of_tendsto (hg.val l) (hl.mono fun _ h => (Finset.mem_filter.mp h).2.le))
end Erdos104.Z
