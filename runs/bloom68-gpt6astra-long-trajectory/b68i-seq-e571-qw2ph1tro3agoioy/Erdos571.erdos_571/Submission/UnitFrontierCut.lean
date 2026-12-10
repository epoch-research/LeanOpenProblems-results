import Submission.UnitFrontierJoint

/-!
# Exact singleton incident cuts and literal source marginals

The cut size counts ALL incident source edges. For a genuine source leaf it
is exactly one, even when the remaining source is a singleton. These lemmas
make the `(L,m)=(1,1)` normalization and the heavy-sector domination explicit.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

universe u

/-- No incident edges are charged when no coordinates move. -/
theorem cutEdges_empty {W : Type u} {S : SimpleGraph W} {r : W} (g : Growth S r) :
    cutEdges g (fun _ => False) = 0 := by
  induction g with
  | singleton r hr => rfl
  | leaf hl r old ih => simpa only [cutEdges, or_self, if_false, add_zero] using ih

/-- The full incident edge count for one actual leaf is exactly one. -/
theorem leaf_incident_card {W : Type u} [Fintype W] {S : SimpleGraph W}
    (hS : S.IsTree) {v h : W} (hl : Leaf S v h) :
    (incidentGraph S (fun w => w = v)).edgeFinset.card = 1 := by
  obtain ⟨g⟩ := exists_growth (hl.isTree_prune hS) (⟨h,hl.ne.symm⟩ : Without v)
  let g' : Growth S h := Growth.leaf hl ⟨h,hl.ne.symm⟩ g
  rw [← cutEdges_eq_incident g']
  change cutEdges g (fun w : Without v => w.val = v) + (if v = v ∨ h = v then 1 else 0) = 1
  have he : (fun w : Without v => w.val = v) = (fun _ => False) := by
    funext w
    exact propext (iff_false_intro w.property)
  rw [he, cutEdges_empty]
  simp

/-- Both normalized quantities, and therefore the normalized cost, are exact. -/
theorem leaf_cut_exact {W : Type u} [Fintype W] {S : SimpleGraph W}
    (hS : S.IsTree) {v h : W} (hl : Leaf S v h) :
    Fintype.card (Moving (fun w : W => w = v)) = 1 ∧
      (incidentGraph S (fun w => w = v)).edgeFinset.card = 1 :=
  ⟨Fintype.card_unique, leaf_incident_card hS hl⟩

theorem leaf_normalized_cost {W : Type u} [Fintype W] {S : SimpleGraph W}
    (hS : S.IsTree) {v h : W} (hl : Leaf S v h) (β : ℝ) :
    ((incidentGraph S (fun w => w = v)).edgeFinset.card : ℝ) -
      (Fintype.card (Moving (fun w : W => w = v)) : ℝ) -
        β * (incidentGraph S (fun w => w = v)).edgeFinset.card = -β := by
  rw [(leaf_cut_exact hS hl).1, (leaf_cut_exact hS hl).2]
  norm_num

variable {W M N V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equality of the actual connected-subtree marginal in its inherited
orientation, before imposing any selection or full-source injectivity. -/
theorem unit_subtree_marginal (hG : ∀ z, 0 < G.degree z)
    {S : SimpleGraph W} (hS : S.IsTree) {out : Option M → W} (L : LeafSource S out)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    (E : (L.SourceVertex → V) → Prop) :
    orientedProb G S side σ (fun φ => E (φ ∘ L.inclusion)) =
      orientedProb G L.source side (σ ∘ L.inclusion) E :=
  orientedProb_subtree G hG hS (L.source_tree hS).connected L.inclusion side σ hside hσ E

/-- Drop the input payload and weaken injectivity before the marginal. This
is domination, not an incorrect equality of full-injective source sectors. -/
theorem unit_heavy_sector_le (hG : ∀ z, 0 < G.degree z)
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (L : LeafSource S out)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    (payload : (W → V) → Prop) (q : ℕ) :
    orientedProb G S side σ (fun φ => Function.Injective φ ∧ payload φ ∧
      Ample (unitPattern F) G ((φ ∘ L.inclusion) ∘ L.output) q) ≤
        tail (unitPattern F) L.source L.output G side (σ ∘ L.inclusion) q := by
  calc
    _ ≤ orientedProb G S side σ (fun φ => Function.Injective φ ∧
        Ample (unitPattern F) G ((φ ∘ L.inclusion) ∘ L.output) q) :=
      orientedProb_mono G S side σ (fun _ h => ⟨h.1,h.2.2⟩)
    _ ≤ _ := oriented_injective_subtree_event_le G hG hS (L.source_tree hS).connected
      L.inclusion side σ hside hσ (fun ψ => Ample (unitPattern F) G (ψ ∘ L.output) q)

end Erdos571.UnitFrontier
