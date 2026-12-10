import Submission.R970.F185.Local

/-! # Natural multiplicities and actual site finsets

All the sums in the input of this adapter are sums **in `ℕ`** before casting.
On a fitted column the comparison of counts is an inequality in `ℕ`.
-/

namespace Erdos970.F185
open Finset
open scoped BigOperators

variable {P G : Type*}

structure NatSourceOn (K : Rates) (U : ℝ) (S : Finset P) (T : Finset G) (O : Finset P)
    (n a : P → G → ℕ) : Prop where
  allP : ∀ g ∈ T, K.c₂ * U * S.card ≤ ((∑ p ∈ S, a p g : ℕ) : ℝ)
  cap : ∀ p ∈ S, ∀ g ∈ T, (a p g : ℝ) ≤ K.C * U
  fit : ∀ p ∈ S, p ∉ O → ∀ g ∈ T, a p g ≤ n p g

variable {K : Rates} {U : ℝ} {S : Finset P} {T : Finset G}

theorem NatSourceOn.cast {O : Finset P} {n a : P → G → ℕ} (H : NatSourceOn K U S T O n a) :
    SourceOn K U S T O (fun p g => (n p g : ℝ)) (fun p g => (a p g : ℝ)) where
  allP g hg := by simpa only [Nat.cast_sum] using H.allP g hg
  cap := H.cap
  fit p hp ho g hg := Nat.cast_le.mpr (H.fit p hp ho g hg)

/-- Takes a *single cast of a natural sum* for each lower bound. In particular
`n p g` need not already be presented as a real coefficient/weight. -/
def Columns.ofNat (n : P → G → ℕ) (O E : Finset P) (hO : O ⊆ S)
    (small : K.c₁ * E.card ≤ K.gain * S.card)
    (hOff : ∀ p ∈ O, p ∉ E → K.c₁ * U * T.card ≤ ((∑ g ∈ T, n p g : ℕ) : ℝ))
    (hSource : O = S ∨ ∃ a, NatSourceOn K U S T O n a) :
    Columns K U S T (fun p g => (n p g : ℝ)) where
  off := O
  exc := E
  off_sub := hO
  small := small
  nonneg p _ g _ := Nat.cast_nonneg _
  off_lower p hp he := by simpa only [Nat.cast_sum] using hOff p hp he
  source := hSource.imp_right (fun ⟨a,h⟩ => ⟨_, h.cast⟩)

/-- Reusable with the literal finite set of integer sites for each physical `d`. -/
abbrev siteCount {σ : Type*} (sites : ℕ → Finset σ) (d : ℕ) : ℝ := ((sites d).card : ℝ)

/-- Real certificate from physical **cardinalities** summed in `ℕ`, and
possibly a graph count (in `ℕ`, hence possibly from a different site type). -/
def Box.certOfCards {σ : Type*} (b : Box P G) (sites : ℕ → Finset σ) (O E : Finset P)
    (hO : O ⊆ b.ps) (small : K.c₁ * E.card ≤ K.gain * b.ps.card)
    (hOff : ∀ p ∈ O, p ∉ E →
      K.c₁ * U * b.gs.card ≤ ((∑ g ∈ b.gs, (sites (b.parent p g)).card : ℕ) : ℝ))
    (hSource : O = b.ps ∨ ∃ a, NatSourceOn K U b.ps b.gs O (fun p g => (sites (b.parent p g)).card) a) :
    b.Cert K U (siteCount sites) := Columns.ofNat _ O E hO small hOff hSource

/-- Sum of physical mark cardinalities, over the actual distinct parents, in `ℕ`. -/
theorem Box.nat_sum_lower {σ : Type*} (b : Box P G) {sites : ℕ → Finset σ}
    (h : b.LeafInjective) (D : b.Cert K U (siteCount sites)) (hU : 0 ≤ U) :
    K.gain * U * b.parents.card ≤ ((∑ d ∈ b.parents, (sites d).card : ℕ) : ℝ) := by
  simpa only [Nat.cast_sum] using b.mean_parents h D hU

end Erdos970.F185
