import Submission.UnitFrontierPort

/-!
# Typed correlated sequences of unit slides

Every step is the literal unit construction on a colored rooted-tree label.
The entire current source and all its output positions are retained. There
is no product law and no independence claim. Admissibility (the current leaf
and protected-anchor conditions) is rechecked at each step; this is not a
claim that a blocked multiport label always admits a continuation.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

universe u

/-- A literal finite rooted-tree/source label, including both proper colors
and a color-correct injective output map. Internal source outputs are allowed. -/
structure Label where
  Root : Type u
  Interior : Type u
  Source : Type u
  rootFinite : Fintype Root
  interiorFinite : Fintype Interior
  sourceFinite : Fintype Source
  pattern : SimpleGraph (Root ⊕ Interior)
  pattern_tree : pattern.IsTree
  source : SimpleGraph Source
  source_tree : source.IsTree
  output : Root → Source
  output_injective : Function.Injective output
  patternColor : Root ⊕ Interior → Bool
  sourceColor : Source → Bool
  patternColor_proper : ProperColor pattern patternColor
  sourceColor_proper : ProperColor source sourceColor
  colors : ∀ r, sourceColor (output r) = patternColor (.inl r)

attribute [instance] Label.rootFinite Label.interiorFinite Label.sourceFinite

namespace Label

/-- Reindex the chosen root, consume it, prune only its actual source leaf,
and output the fresh root at the protected source neighbor. -/
def consume (L : Label.{u}) (p : L.Root) (h : L.Source)
    (hl : Leaf L.source (L.output p) h) (ha : ∀ r, h ≠ L.output r) : Label.{u} where
  Root := Option (Without p)
  Interior := Option L.Interior
  Source := (leafAt p L.output_injective h hl ha).SourceVertex
  rootFinite := inferInstance
  interiorFinite := inferInstance
  sourceFinite := inferInstance
  pattern := consumePattern L.pattern p
  pattern_tree := unitPattern_tree ((rootRelabelIso L.pattern (Equiv.optionSubtypeNe p)).isTree_iff.mpr L.pattern_tree)
  source := (leafAt p L.output_injective h hl ha).source
  source_tree := (leafAt p L.output_injective h hl ha).source_tree L.source_tree
  output := (leafAt p L.output_injective h hl ha).output
  output_injective := (leafAt p L.output_injective h hl ha).output_injective
  patternColor := unitColor (L.patternColor ∘ rootRelabelIso L.pattern (Equiv.optionSubtypeNe p))
  sourceColor := L.sourceColor ∘ (leafAt p L.output_injective h hl ha).inclusion
  patternColor_proper := unitColor_proper (fun _ _ he =>
    L.patternColor_proper ((rootRelabelIso L.pattern (Equiv.optionSubtypeNe p)).toHom.map_rel he))
  sourceColor_proper := fun _ _ he => L.sourceColor_proper he
  colors := (leafAt p L.output_injective h hl ha).output_color L.sourceColor_proper
    (fun r => L.colors (Equiv.optionSubtypeNe p r))

/-- The nonroot count grows by exactly one; no target count is substituted. -/
theorem consume_nonroot_count (L : Label.{u}) (p : L.Root) (h : L.Source)
    (hl : Leaf L.source (L.output p) h) (ha : ∀ r, h ≠ L.output r) :
    Fintype.card (L.consume p h hl ha).Interior = Fintype.card L.Interior + 1 := Fintype.card_option

theorem consume_source_count (L : Label.{u}) (p : L.Root) (h : L.Source)
    (hl : Leaf L.source (L.output p) h) (ha : ∀ r, h ≠ L.output r) :
    Fintype.card (L.consume p h hl ha).Source + 1 = Fintype.card L.Source :=
  card_without_add_one (L.output p)

def phi {V : Type*} [Fintype V] (L : Label.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (q : ℕ) : ℝ := tail L.pattern L.source L.output G side L.sourceColor q

end Label

/-- A step is the actual construction, not a postulated scalar inequality. -/
inductive UnitStep : Label.{u} → Label.{u} → Prop
  | consume (L : Label.{u}) (p : L.Root) (h : L.Source)
      (hl : Leaf L.source (L.output p) h) (ha : ∀ r, h ≠ L.output r) :
      UnitStep L (L.consume p h hl ha)

namespace UnitStep

theorem nonroot_count {L K : Label.{u}} (h : UnitStep L K) :
    Fintype.card K.Interior = Fintype.card L.Interior + 1 := by
  cases h
  exact Label.consume_nonroot_count _ _ _ _ _

theorem source_count {L K : Label.{u}} (h : UnitStep L K) :
    Fintype.card K.Source + 1 = Fintype.card L.Source := by
  cases h
  exact Label.consume_source_count _ _ _ _ _

/-- Each typed step has the already proved sharp finite inequality. -/
theorem tail {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (hside : ProperColor G side)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {L K : Label.{u}} (h : UnitStep L K) {q u : ℕ} (hu : 1 ≤ u)
    (hq : unitThreshold (Fintype.card L.Interior) u ≤ q) :
    L.phi G side q ≤ K.phi G side u + (u-1 : ℕ) / (d : ℝ) := by
  cases h with
  | consume p h hl ha =>
    exact unit_source_leaf_at L.pattern L.source_tree L.output L.output_injective p h hl ha
      G hd hmin side L.sourceColor hside L.sourceColor_proper hu hq

end UnitStep

/-- Literal count ledger throughout a sequence, for any sequence of ports. -/
theorem unitSteps_nonroot_count (L : ℕ → Label.{u}) (k : ℕ)
    (hstep : ∀ j < k, UnitStep (L j) (L (j+1))) :
    Fintype.card (L k).Interior = Fintype.card (L 0).Interior + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(hstep k (by omega)).nonroot_count, ih (fun j hj => hstep j (by omega))]
    omega

/-- Scalar telescoping, used only after every typed source step is proved. -/
theorem finite_tail_telescope (A c : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, A j ≤ A (j+1) + c j) : A 0 ≤ A k + ∑ j ∈ range k, c j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (fun j hj => h j (by omega))
    calc
      _ ≤ A k + ∑ j ∈ range k, c j := hi
      _ ≤ (A (k+1) + c k) + ∑ j ∈ range k, c j := add_le_add (h k (by omega)) le_rfl
      _ = _ := by rw [sum_range_succ]; ring

/-- **JS: correlated successive unit slides**, with the exact threshold
recurrence and the sum of the `q_j-1` errors. Only actual source steps enter
this theorem. It neither separates a joint root block nor asserts fresh,
distinct future anchors. At `k=0` the result is the identity inequality.
-/
theorem joint_slides {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (hside : ProperColor G side)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    (L : ℕ → Label.{u}) (q : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ j < k, UnitStep (L j) (L (j+1)))
    (hqpos : ∀ j < k, 1 ≤ q (j+1))
    (hq : ∀ j < k, unitThreshold (Fintype.card (L 0).Interior + j) (q (j+1)) ≤ q j) :
    (L 0).phi G side (q 0) ≤ (L k).phi G side (q k) +
      ((∑ j ∈ range k, (q (j+1)-1 : ℕ) : ℕ) : ℝ) / d := by
  have hlocal (j : ℕ) (hj : j < k) :
      (L j).phi G side (q j) ≤ (L (j+1)).phi G side (q (j+1)) + (q (j+1)-1 : ℕ) / (d : ℝ) := by
    apply (hstep j hj).tail G side hside hd hmin (hqpos j hj)
    rw [unitSteps_nonroot_count L j (fun i hi => hstep i (by omega))]
    exact hq j hj
  have ht := finite_tail_telescope (fun j => (L j).phi G side (q j))
    (fun j => (q (j+1)-1 : ℕ) / (d : ℝ)) k hlocal
  simpa only [← Finset.sum_div, Nat.cast_sum] using ht

end Erdos571.UnitFrontier
