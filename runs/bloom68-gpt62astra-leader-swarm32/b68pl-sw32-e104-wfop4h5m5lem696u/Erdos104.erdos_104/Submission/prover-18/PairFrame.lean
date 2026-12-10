import Mathlib

/-! # Proper unit-circle frames with a distinguished pair of sites per circle -/
namespace Erdos104.PairFrame
universe u v

/-- Each distinguished pair is on a *distinct* unit circle containing a third site
    of the same roster. The two distinguished endpoint labels are ordered. -/
structure Realizes {I M : Type*} (p : I → ℂ) (a b : M → I) where
  center : M → ℂ
  third : M → I
  point_inj : Function.Injective p
  center_inj : Function.Injective center
  ab : ∀e, a e ≠ b e
  ac : ∀e, a e ≠ third e
  bc : ∀e, b e ≠ third e
  hitA : ∀e, dist (p (a e)) (center e) = 1
  hitB : ∀e, dist (p (b e)) (center e) = 1
  hitC : ∀e, dist (p (third e)) (center e) = 1

/-- A single ordinary circle or line simultaneously contains both distinguished sites. -/
def Supported {I M : Type*} (p : I → ℂ) (a b : M → I) : Prop :=
  (∃ q : ℂ, ∃ r : ℝ, 0 ≤ r ∧ ∀ e, dist (p (a e)) q = r ∧ dist (p (b e)) q = r) ∨
    ∃ x y z : ℝ, (x≠0 ∨ y≠0) ∧ ∀ e,
      x*(p (a e)).re + y*(p (a e)).im + z = 0 ∧ x*(p (b e)).re + y*(p (b e)).im + z = 0

/-- Uniform ordinary double-hit cap for all sufficiently large finite rosters. -/
def Law (m N : ℕ) : Prop := ∀ {I : Type u} {M : Type v} [Fintype I] [Fintype M]
  (p : I → ℂ) (a b : M → I), Realizes p a b → N ≤ Fintype.card I → Supported p a b →
    m*Fintype.card M < Fintype.card I ^ 2

end Erdos104.PairFrame
