import Mathlib

/-! # Real scalar readings for co-unit triangles with two pins on a line -/
namespace Audit104.LineSweep

/-- First entry is the abscissa of an external pin, second its absolute height. -/
abbrev Head := ℝ × ℝ

/-- Scalar equation on two abscissas on the real axis. -/
def Link (q : Head) (a b : ℝ) : Prop :=
  ((a-q.1)^2+q.2^2)*((b-q.1)^2+q.2^2) = 4*q.2^2

@[symm] theorem Link.symm {q : Head} {a b : ℝ} (h : Link q a b) : Link q b a := by
  unfold Link at *; rwa [mul_comm]

/-- The two ordinary line chords share a real endpoint; its position is hidden. -/
def Via (q r : Head) (x y : ℝ) : Prop := ∃ z : ℝ, Link q x z ∧ Link r y z

/-- A choice of either strict order between distinct end pairs, ignoring their slopes. -/
def OrderedGraph (s : Finset (ℝ × ℝ)) : Prop :=
  Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) ∧ Set.InjOn Prod.snd (s : Set (ℝ × ℝ)) ∧
  ((∀ p ∈ s, ∀ q ∈ s, p.1 ≤ q.1 → p.2 ≤ q.2) ∨
   (∀ p ∈ s, ∀ q ∈ s, p.1 ≤ q.1 → q.2 ≤ p.2))

end Audit104.LineSweep
