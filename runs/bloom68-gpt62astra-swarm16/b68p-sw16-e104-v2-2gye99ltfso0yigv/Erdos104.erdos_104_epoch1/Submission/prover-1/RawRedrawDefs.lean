import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card

/-! # Shared Cartesian primitives and the raw ordinary redraw bound -/

noncomputable section

namespace CircleRadChart

abbrev RP := ℝ × ℝ
abbrev CP := ℂ × ℂ

def inc (a : RP) : CP := (a.1, a.2)
def quad (p : CP) : ℂ := p.1 ^ 2 + p.2 ^ 2
def disc (b : CP) (a : RP) : ℂ := quad (b - inc a)

end CircleRadChart

namespace Erdos104.CleanOrdinaryRedraw

open CircleRadChart

universe u
variable {E : Type u}

/-- The equivalence used by `PhysicalCoarse.cp`. -/
abbrev rp : ℂ ≃ RP := Complex.equivRealProd

/-- Complex Cartesian coordinates of an ordinary physical point. -/
abbrev pt (z : ℂ) : CP := inc (rp z)

/-- Ordinary real squared distance. -/
abbrev d2 (z w : ℂ) : ℝ := Complex.normSq (z - w)

/-- Exactly the ordinary hypotheses used here. Center injectivity and the other
properties are only needed on this finite list. No color-class disjointness. -/
structure GenuineOn (S : Finset E) (a b c q : E → ℂ) : Prop where
  inj : Set.InjOn q S
  distinct : ∀ e ∈ S, a e ≠ b e ∧ a e ≠ c e ∧ b e ≠ c e
  bars : ∀ e ∈ S, d2 (q e) (a e) = 1 ∧ d2 (q e) (b e) = 1 ∧ d2 (q e) (c e) = 1

/-- Only this direction of the matched zero tests for squared length 0 and 4 is used. -/
def Reflects (r : ℝ) (z : ℂ) : Prop := (z = 0 → r = 0) ∧ (z = 4 → r = 4)

/-- Pinned site `pt (a e)`, moved site `gB (b e)`. There is no motion requirement
on `c` or on the center. Tests are about the three **sides**, not the three bars. -/
structure RedrawOn (S : Finset E) (a b c : E → ℂ) (q' : E → CP) (gB gC : ℂ → CP) : Prop where
  movedB : ∀ e ∈ S, gB (b e) ≠ pt (b e)
  bars : ∀ e ∈ S, quad (q' e - pt (a e)) = 1 ∧ quad (q' e - gB (b e)) = 1 ∧
    quad (q' e - gC (c e)) = 1
  guards : ∀ e ∈ S,
    Reflects (d2 (b e) (a e)) (disc (gB (b e)) (rp (a e))) ∧
    Reflects (d2 (c e) (a e)) (disc (gC (c e)) (rp (a e))) ∧
    Reflects (d2 (c e) (b e)) (quad (gC (c e) - gB (b e)))

end Erdos104.CleanOrdinaryRedraw

namespace Erdos104.RawRedraw

open Erdos104.CleanOrdinaryRedraw CircleRadChart

def RawBound : Prop := ∀ J : ℕ, 0 < J → ∃ m : ℕ, ∀ {E : Type} (S : Finset E) (a b c q : E → ℂ)
  (q' : E → CP) (gB gC : ℂ → CP) (n : ℕ), m ≤ n →
  (S.image a).card ≤ n → (S.image b).card ≤ n → (S.image c).card ≤ n →
  GenuineOn S a b c q → RedrawOn S a b c q' gB gC → n^2 ≤ J*S.card → False

end Erdos104.RawRedraw
