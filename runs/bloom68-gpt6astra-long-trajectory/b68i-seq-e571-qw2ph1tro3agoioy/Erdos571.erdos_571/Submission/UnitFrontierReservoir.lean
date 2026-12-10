import Submission.UnitFrontierJoint
import Submission.ReservoirStationary

/-!
# Usable strict-leaf reservoir interface

A `LeafSource` can invoke actual-edge marking in either recorded orientation.
The entire nonport root block is stored jointly, every entry is isolated in
the next host, and physical capacities remain in the PRECEDING current host.
No statement here turns a nonleaf unit output into a reservoir port.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W M N V : Type*}

/-- Orient the chosen anchor part as `true` for the existing marking API. -/
def anchorSide (side : V → Bool) (c : Bool) (z : V) : Bool := if c then side z else !(side z)

theorem anchorSide_true (side : V → Bool) (c : Bool) (z : V) :
    anchorSide side c z = true ↔ side z = c := by
  cases c <;> cases hz : side z <;> simp [anchorSide, hz]

theorem anchorSide_proper {G : SimpleGraph V} {side : V → Bool}
    (hside : ProperColor G side) (c : Bool) : ProperColor G (anchorSide side c) := by
  intro x y hxy
  have hh := hside hxy
  cases c <;> simpa [anchorSide] using hh

variable [Fintype W] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The canonical oriented tail is the old API's actual-edge mass. -/
theorem leaf_tail_marking_mass (F : SimpleGraph (Option M ⊕ N))
    {S : SimpleGraph W} (hS : S.IsTree) {out : Option M → W} (L : LeafSource S out)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ) (q : ℕ) :
    tail F S out G side σ q =
      2 * prob G S (fun φ => anchorSide side (σ L.anchor) (φ L.anchor) = true ∧ Function.Injective φ ∧
        Ample F G (Reservoir.portRoots (φ (out none)) (fun m => φ (L.output (some m)).val)) q) := by
  rw [tail, orientedProb_eq_two]
  congr 1
  apply prob_congr_on_hom
  intro φ hh
  rw [all_colors_iff_at G hS.connected side σ hside hσ hh L.anchor, anchorSide_true]
  have hr : Reservoir.portRoots (φ (out none)) (fun m => φ (L.output (some m)).val) = φ ∘ out := by
    funext r
    cases r <;> rfl
  rw [hr]

/-- Actual-edge marking for a strict source-leaf label. In particular the
homogeneous parent's `PrefixSource.parentLeafSource` supplies this certificate
without any additional source-geometry assumption. -/
theorem leaf_source_marking [Fintype M]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (L : LeafSource S out)
    (hG : ∀ z, 0 < G.degree z)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {q : ℕ} (hq : 0 < q) :
    ∃ (J : SimpleGraph V) (block : V → M → V), J ≤ G ∧
      tail F S out G side σ q * G.edgeFinset.card / (2 : ℝ)^(Fintype.card M + 2) ≤ J.edgeFinset.card ∧
      ∀ x y, J.Adj x y → side x = σ L.anchor →
        Function.Injective (block x) ∧ (∀ r, block x r ≠ x) ∧
        (∀ r z, ¬J.Adj (block x r) z) ∧ Ample F G (Reservoir.portRoots y (block x)) q := by
  obtain ⟨J,block,hJG,hcard,hdec⟩ := Reservoir.stationary_bipartite_marking G
    (fun z => by simpa only [degree_eq_natCard] using hG z) hS L.leaf
    (anchorSide side (σ L.anchor)) (anchorSide_proper hside _)
    F hq (fun r => L.output (some r))
    (L.output_injective.comp (Option.some_injective _)) (fun r => (L.avoids (some r)).symm)
  refine ⟨J,block,hJG,?_,?_⟩
  · rw [leaf_tail_marking_mass G F hS L side σ hside hσ]
    simpa only [prob, eventMass, weight, volume, degreeProduct, degree_eq_natCard,
      edgeCard_eq_natCard] using hcard
  · intro x y hxy hx
    exact hdec x y hxy ((anchorSide_true side _ x).mpr hx)

end Erdos571.UnitFrontier
