import Submission.B.Major
import Submission.B.Foot

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

abbrev rep (h : Lab Y ι) (z : Lens Y C F) (i : ℕ) (l : V) := h.vec (parent i) ((z.atI i).home l)
open scoped Classical in
abbrev integral (h : Lab Y ι) (z : Lens Y C F) (f : Vec ι → ℝ) (r : ℝ) : Prop :=
  Z.Sum (fun l : Line z => if central l then f (h.val l) else 0) r

abbrev nrm (h : Lab Y ι) (z : Lens Y C F) (u : Vec ι) (i : ℕ) :=
  ∑ l ∈ center z i, (u ⬝ᵥ rep h z i l)^2

end Erdos104.B
