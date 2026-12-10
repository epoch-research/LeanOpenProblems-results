import Submission.Radial.Basic

/-! # Mean of bounded readouts on rigid frames

The frame `(p,u)` places the site `z` at `p + u*z`. The mean is invariant under
changing both the frame's origin by a local vector and its orientation by a turn.
-/

namespace Erdos508.Radial
abbrev Frame := ℂ × Circle

def move (z : ℂ) (q : Frame) : Frame := (q.1 + (q.2:ℂ) * z, q.2)

noncomputable def turn (u : Circle) (q : Frame) : Frame := (q.1, q.2 * u)

structure PoseMean where
  mass : (Frame → ℝ) → ℝ
  mass_add {f g : Frame → ℝ} (hf : UB f) (hg : UB g) :
    mass (fun q => f q + g q) = mass f + mass g
  mass_mul (c : ℝ) {f : Frame → ℝ} (hf : UB f) : mass (fun q => c * f q) = c * mass f
  mass_mono {f g : Frame → ℝ} (hf : UB f) (hg : UB g) (hle : ∀ q, f q ≤ g q) : mass f ≤ mass g
  mass_const (c : ℝ) : mass (fun _ => c) = c
  mass_move (z : ℂ) {f : Frame → ℝ} (hf : UB f) : mass (fun q => f (move z q)) = mass f
  mass_turn (u : Circle) {f : Frame → ℝ} (hf : UB f) : mass (fun q => f (turn u q)) = mass f
end Erdos508.Radial
