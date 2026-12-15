import Submission.H.Align
import Submission.H.Move
import Submission.H.Link
import Submission.H.Form
import Submission.H.Two

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

/-- An observation of an individual line that can be read off the finite
arrangements. -/
def Observed {X : Type} [TopologicalSpace X] (g : Line z → X) :=
  ∃ f : ℕ → V → X, ∀ l, Tendsto (fun i => f i (l.seq i)) z.U (𝓝 (g l))

def Several (z : Lens Y C F) := ∃ i m m' m'', m ≠ m' ∧ m ≠ m'' ∧ m' ≠ m'' ∧
    Seen z i m ∧ Seen z i m' ∧ Seen z i m''

/-- The whole diagram could be confined to a single slope in each role. -/
def Few (a : Frame) := ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (b : Scene a) (S : System) (m : R → ℝ), S ⊆ b.E ∧ b.ε ≤ ε ∧ Large δ S ∧
      n ≤ N S ∧ ∀ e ∈ S, ∀ j : R, |b.m (v e j) - m j| ≤ ε
end Erdos104.H
