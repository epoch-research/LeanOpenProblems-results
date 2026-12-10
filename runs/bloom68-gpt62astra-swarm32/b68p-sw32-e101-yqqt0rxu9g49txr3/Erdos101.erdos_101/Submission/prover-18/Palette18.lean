import Mathlib

/-! A bounded ordered palette of physical graph slopes and its dense finite realizations.
The phase and normalization theorem use this common interface without choosing a rank map. -/
namespace Erdos101.Palette18
open Finset Set
open scoped Classical
abbrev Param := ℝ × ℝ

/-- Absolute bounds for four graph-slope slots used at every extraction scale. -/
structure Palette where
  B : Fin 4 → Set ℝ
  M : ℝ
  Δ : ℝ
  M_nonneg : 0 ≤ M
  Δ_pos : 0 < Δ
  compact : ∀ i, IsCompact (B i)
  bound : ∀ i s, s ∈ B i → |s| ≤ M
  gap : ∀ i j, i < j → ∀ s ∈ B i, ∀ t ∈ B j, Δ ≤ t-s

/-- The global affine coefficient cap (including verticals), stated on every subset. -/
def DualCap (S : Finset Param) : Prop :=
  ∀ U ⊆ S, ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 → (U.filter fun l => a*l.1+b*l.2=c).card ≤ 4

/-- A dense finite countersequence in the *same* physical chart palette.
`j+1≤...` just omits the possibly empty zeroth instance. The real coordinate pair of a
label is the label itself, not a nominal tuple requiring a name-matching assumption. -/
structure Family (P : Palette) (ρ : ℝ) where
  S : ℕ → Finset Param
  T : ℕ → Finset Param
  role : ℕ → Param → Fin 4
  grow : ∀ j, j+1 ≤ (S j).card
  assigned : ∀ j l, l ∈ S j → l.1 ∈ P.B (role j l)
  four : ∀ j p, p ∈ T j → ∀ r, ∃ l ∈ S j, role j l = r ∧ p.2=l.1*p.1+l.2
  cap : ∀ j (p : Param), ((S j).filter fun l => p.2=l.1*p.1+l.2).card≤4
  dual : ∀ j, DualCap (S j)
  dens : ∀ j, ρ*((S j).card : ℝ)^2 ≤ (T j).card

lemma Family.bound {P : Palette} {ρ : ℝ} (D : Family P ρ) (j) (l) (h : l ∈ D.S j) :
    |l.1| ≤ P.M := P.bound _ _ (D.assigned j l h)
lemma Family.gap {P : Palette} {ρ : ℝ} (D : Family P ρ) (j) (l) (h : l ∈ D.S j)
    (l') (h' : l' ∈ D.S j) (hs : D.role j l < D.role j l') : P.Δ ≤ l'.1-l.1 :=
  P.gap _ _ hs _ (D.assigned j l h) _ (D.assigned j l' h')

end Erdos101.Palette18
