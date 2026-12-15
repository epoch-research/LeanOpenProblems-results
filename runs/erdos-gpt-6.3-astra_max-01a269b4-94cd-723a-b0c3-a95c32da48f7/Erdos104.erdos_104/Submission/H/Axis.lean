import Submission.Z.Rate

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology

/-- Rescalings of a line, measured on tent functions. -/
abbrev Field1 := ℝ → ℝ → ℝ

def Move (f g : Field1) (a b : ℝ) : Prop := a ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧
  ∀ x r : ℝ, 0 < r → g (a*x+b) (|a| * r) = d*f x r

def Hom (f : Field1) := 0 < f 0 1 ∧ ∀ x r : ℝ, 0 < r → f x r = f 0 1 * r^2

structure Smooth (f : Field1) : Prop where
  nn : ∀ x r : ℝ, 0 < r → 0 ≤ f x r
  nz : ∃ x r : ℝ, 0 < r ∧ 0 < f x r
  cont : ∀ r : ℝ, 0 < r → Continuous fun x => f x r
  form : (∀ x r : ℝ, 0 < r → f x r = f 0 r) → Hom f

variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

def Opened (z : Lens Y C F) : Prop := ∀ l : Line z, l.Active → Smooth l.θ ∧
  ∀ i : R, l.role ≠ i →
    ∃ b b' : Line z, b.Active ∧ b'.Active ∧ b.role = i ∧ b'.role = i ∧ l.inter b ≠ l.inter b'

def Align (z : Lens Y C F) : Prop :=
  ∀ (l b : Line z), l.Active → b.Active → ∀ i m, Seen z i m → l.role ≠ i → b.role ≠ i →
    Move l.θ b.θ ((l.m - m)/(b.m - m)) ((l.b - b.b)/(b.m-m))

end Erdos104.H
