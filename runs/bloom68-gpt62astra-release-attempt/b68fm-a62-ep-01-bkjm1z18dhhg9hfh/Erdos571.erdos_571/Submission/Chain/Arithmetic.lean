import Submission.Chain.ArithmeticFit
import Submission.Chain.ArithmeticReciprocal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Conditional closure of the rational rooted-density strip

This module depends on the chain contract and `TuranCone`, *not* on a forcing
proof. It only asks for seeds on the corrected ceiling chains associated to
reduced strictly proper fractional parts. The integer-reciprocal cases are
supplied here by paths. `Chain.ArithmeticStripped` plugs the existing
ordinary-seed conversion into this interface.
-/
namespace SC.Arithmetic
open TuranCone

/-- Seed obligation restricted to precisely the shapes chosen by the arithmetic.
The denominator in the seed's density is formed from the *actual whole-chain
slope*. There is no extra obligation for an integer reciprocal excess. -/
def CeilingSeeds : Prop := ∀ (k u v : ℕ), 2 ≤ k → 0 < u → u < v → u.Coprime v →
  RootedSeed (1/(1-slope k (multiplicity u v) 0 u))

/-- The corrected whole-chain density is the requested `ρ`, not merely a
bound on it. -/
theorem density_eq {ρ : ℚ} (lo : 1 < ρ) {k u v : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hx : ρ/(ρ-1) = (k:ℚ) + (u:ℚ)/v) :
    1/(1-slope k (multiplicity u v) 0 u) = ρ := by
  rw [slope_whole_recip hu huv, ← hx, undo_reciprocal lo]

/-- Full strip, including `ρ=2`. All non-arithmetic content still required
by this implication is displayed in `CeilingSeeds`. -/
theorem strip_of_ceiling_seeds (seeds : CeilingSeeds) (ρ : ℚ) (lo : 1 < ρ) (hi : ρ ≤ 2) :
    RootedSeed ρ := by
  obtain ⟨k,hk,hint | ⟨u,v,hu,huv,cop,hx⟩⟩ := reciprocal_split ρ lo hi
  · rw [← undo_reciprocal lo, hint]
    exact integral_seed k hk
  · rw [← density_eq lo hu huv.le hx]
    exact seeds k u v hk hu huv cop

/-- Version for a general chain-seed theorem in its division-free form.
Only start index zero, more than one root and domination of all nonempty
subintervals by the whole interval are requested from that theorem. -/
theorem strip_of_chain_seeds (seed : ∀ (k : ℕ) (m : ℕ → ℕ) (h : ℕ),
    2 ≤ k → 0 < h → 1 < cuts m 0 h →
    (∀ l s, Within 0 h l s → (cuts m l s - 1)*wholeEdges k m 0 h ≤
      (cuts m 0 h - 1)*wholeEdges k m l s) → RootedSeed (1/(1-slope k m 0 h))) :
    ∀ ρ : ℚ, 1 < ρ → ρ ≤ 2 → RootedSeed ρ := by
  apply strip_of_ceiling_seeds
  intro k u v hk hu huv _
  exact seed k (multiplicity u v) u hk hu (by rw [total_cuts hu huv.le]; omega)
    (fun _ _ w ↦ interval_cross hu huv.le k w)

/-- This uses the supplied *rooted-power* strip reduction; arbitrary ordinary
single-graph witnesses on the strip would not suffice for this implication. -/
theorem erdos571_of_ceiling_seeds (seeds : CeilingSeeds) (α : ℚ) (lo : 1 ≤ α) (hi : α < 2) :
    Realizes α := erdos571_of_strip (strip_of_ceiling_seeds seeds) α lo hi

end SC.Arithmetic
