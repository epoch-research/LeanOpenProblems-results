import Submission.Chain.Arithmetic
import Submission.Chain.Ordinary

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Adapter from the `StripFit`-based forcing contract

The arithmetic-only entry point is `Chain.Arithmetic`. This optional adapter
uses the already supplied `SC.rootedSeed_of_stripped_cross`; it does not
import or assume a particular implementation of the forcing stages.
-/
namespace SC.Arithmetic
open TuranCone

/-- Counts of the actual labelled whole chain, including its private vertices. -/
theorem ceiling_chain_cards {k u v : ℕ} (hk : 2 ≤ k) (hu : 0 < u) (huv : u ≤ v) :
    (chain k (multiplicity u v) 0 u).roots.card = v+1 ∧
    (chain k (multiplicity u v) 0 u).edges.card = k*v+u ∧
    (chain k (multiplicity u v) 0 u).inner.card = (k-1)*v+u := by
  rw [chain_roots_card hk hu, chain_edges_card hk hu, chain_inner_card hk hu,
    total_cuts hu huv, total_edges hu huv]
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k=j+1 := ⟨k-1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega

/-- It suffices to force these chains, not every choice of the multiplicity
function, and not chains for the integral reciprocal excesses. -/
def CeilingStripped : Prop := ∀ (k u v : ℕ), 2 ≤ k → 0 < u → u < v → u.Coprime v →
  Stripped k (multiplicity u v) 0 u

theorem ceiling_seeds_of_stripped (force : CeilingStripped) : CeilingSeeds := by
  intro k u v hk hu huv cop
  exact rootedSeed_of_stripped_cross hk hu (force k u v hk hu huv cop)
    (by rw [total_cuts hu huv.le]; omega) (fun _ _ w ↦ interval_cross hu huv.le k w)

theorem strip_of_ceiling_stripped (force : CeilingStripped) :
    ∀ ρ : ℚ, 1 < ρ → ρ ≤ 2 → RootedSeed ρ :=
  strip_of_ceiling_seeds (ceiling_seeds_of_stripped force)

/-- Direct plug-in for the general `SC.Stripped` theorem. -/
theorem strip_of_stripped (force : ∀ k m l h, 2 ≤ k → 0 < h → Stripped k m l h) :
    ∀ ρ : ℚ, 1 < ρ → ρ ≤ 2 → RootedSeed ρ :=
  strip_of_ceiling_stripped (fun k u v hk hu _ _ ↦ force k (multiplicity u v) 0 u hk hu)

theorem erdos571_of_ceiling_stripped (force : CeilingStripped) (α : ℚ) (lo : 1 ≤ α) (hi : α < 2) :
    Realizes α := erdos571_of_strip (strip_of_ceiling_stripped force) α lo hi

theorem erdos571_of_stripped (force : ∀ k m l h, 2 ≤ k → 0 < h → Stripped k m l h)
    (α : ℚ) (lo : 1 ≤ α) (hi : α < 2) : Realizes α :=
  erdos571_of_strip (strip_of_stripped force) α lo hi

end SC.Arithmetic
