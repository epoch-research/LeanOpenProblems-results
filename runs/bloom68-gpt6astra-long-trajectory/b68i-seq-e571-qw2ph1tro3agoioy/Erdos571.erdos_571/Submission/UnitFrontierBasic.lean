import Submission.ForestRestorationSelection
import Submission.TreeCutOrientation

/-!
# Literal unit promotion: graph, roots, source, and colors

These are finite local constructions, not an extremal upper bound.  `none` is
an arbitrary distinguished root, and `M` indexes *all* other roots.  Pattern
interiors and source witnesses are separate types.  In particular no old fold
is reset.  Source outputs may be internal vertices.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W M N V R : Type*}

/-- Adjoin a genuinely new leaf, `none`, at the old vertex `p`. -/
def addLeaf (H : SimpleGraph W) (p : W) : SimpleGraph (Option W) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => y = p
    | some x, none => x = p
    | some x, some y => H.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | x) <;> simp⟩

@[simp] theorem addLeaf_some (H : SimpleGraph W) (p x y : W) :
    (addLeaf H p).Adj (some x) (some y) ↔ H.Adj x y := Iff.rfl

/-- Literal old-vertex inclusion. -/
def addLeafOld (H : SimpleGraph W) (p : W) : Copy H (addLeaf H p) :=
  ⟨⟨some, fun {_ _} h => h⟩, Option.some_injective W⟩

theorem addLeaf_leaf (H : SimpleGraph W) (p : W) :
    Leaf (addLeaf H p) none (some p) := by
  rintro (_ | x) <;> simp [addLeaf]

theorem addLeaf_degree [Fintype W] (H : SimpleGraph W) (p x : W) :
    (addLeaf H p).degree (some x) = H.degree x + if x = p then 1 else 0 := by
  rw [degree_eq_sum, Fintype.sum_option, degree_eq_sum]
  change (if x = p then 1 else 0) + (∑ y, if H.Adj x y then 1 else 0) = _
  omega

/-- This includes the one-vertex old tree. -/
theorem addLeaf_tree [Fintype W] {H : SimpleGraph W} (hH : H.IsTree) (p : W) :
    (addLeaf H p).IsTree := by
  have hc : (addLeaf H p).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨some p, ?_⟩
    rintro (_ | x)
    · exact Adj.reachable (show (addLeaf H p).Adj (some p) none from rfl)
    · exact (hH.connected p x).map (addLeafOld H p).toHom
  have hd : (∑ z, (addLeaf H p).degree z) = (∑ x, H.degree x) + 2 := by
    rw [Fintype.sum_option, (addLeaf_leaf H p).degree]
    simp_rw [addLeaf_degree]
    rw [Finset.sum_add_distrib]
    simp
    omega
  rw [(addLeaf H p).sum_degrees_eq_twice_card_edges,
    H.sum_degrees_eq_twice_card_edges] at hd
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  have hh := hH.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  simp only [Fintype.card_option]
  omega

/-- A copy of a leaf extension uses a *fresh* vertex, not a source interior. -/
def addLeafCopy {H : SimpleGraph W} {G : SimpleGraph V} (p : W)
    (c : Copy H G) (z : V) (hz : ∀ x, z ≠ c x) (he : G.Adj z (c p)) :
    Copy (addLeaf H p) G where
  toHom := {
    toFun := Option.elim' z c
    map_rel' := by
      rintro (_ | x) (_ | y) h
      · exact h.elim
      · change y = p at h
        simpa only [Option.elim', h] using he
      · change x = p at h
        simpa only [Option.elim', h] using he.symm
      · exact c.toHom.map_rel h }
  injective' := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (hz y h).elim
    · exact (hz x h.symm).elim
    · exact congrArg some (c.injective h)

/-- Exchange the old port with the new-root role. -/
def unitEquiv : (Option M ⊕ Option N) ≃ Option (Option M ⊕ N) where
  toFun
    | .inl none => none
    | .inl (some r) => some (.inl (some r))
    | .inr none => some (.inl none)
    | .inr (some a) => some (.inr a)
  invFun
    | none => .inl none
    | some (.inl none) => .inr none
    | some (.inl (some r)) => .inl (some r)
    | some (.inr a) => .inr (some a)
  left_inv := by rintro ((_ | r) | (_ | a)) <;> rfl
  right_inv := by rintro (_ | ((_ | r) | a)) <;> rfl

/-- Consume the old root; add one new root and exactly the edge between them. -/
def unitPattern (F : SimpleGraph (Option M ⊕ N)) : SimpleGraph (Option M ⊕ Option N) :=
  (addLeaf F (.inl none)).comap unitEquiv

def unitIso (F : SimpleGraph (Option M ⊕ N)) :
    unitPattern F ≃g addLeaf F (.inl none) where
  toEquiv := unitEquiv
  map_rel_iff' := Iff.rfl

/-- The restored old pattern does not use the new-root vertex. -/
def unitOld (F : SimpleGraph (Option M ⊕ N)) : Copy F (unitPattern F) :=
  (unitIso F).symm.toCopy.comp (addLeafOld F (.inl none))

@[simp] theorem unitOld_port (F : SimpleGraph (Option M ⊕ N)) :
    unitOld F (.inl none) = .inr none := rfl
@[simp] theorem unitOld_root (F : SimpleGraph (Option M ⊕ N)) (r : M) :
    unitOld F (.inl (some r)) = .inl (some r) := rfl
@[simp] theorem unitOld_nonroot (F : SimpleGraph (Option M ⊕ N)) (a : N) :
    unitOld F (.inr a) = .inr (some a) := rfl

theorem unitPattern_tree [Fintype M] [Fintype N]
    {F : SimpleGraph (Option M ⊕ N)} (hF : F.IsTree) : (unitPattern F).IsTree :=
  (unitIso F).isTree_iff.mpr (addLeaf_tree hF (.inl none))

theorem unitPattern_rootsIndependent {F : SimpleGraph (Option M ⊕ N)}
    (hF : RootedGraph.RootsIndependent F) : RootedGraph.RootsIndependent (unitPattern F) := by
  rintro (_ | r) (_ | s) h
  · exact h
  · cases h
  · cases h
  · exact hF _ _ h

/-- The inherited pattern coloring: only the new root has flipped port color. -/
def unitColor (c : Option M ⊕ N → Bool) : Option M ⊕ Option N → Bool
  | .inl none => !(c (.inl none))
  | .inl (some r) => c (.inl (some r))
  | .inr none => c (.inl none)
  | .inr (some a) => c (.inr a)

theorem unitColor_proper {F : SimpleGraph (Option M ⊕ N)}
    {c : Option M ⊕ N → Bool} (hc : ProperColor F c) :
    ProperColor (unitPattern F) (unitColor c) := by
  rintro ((_ | r) | (_ | a)) ((_ | s) | (_ | b)) h <;>
    first | exact h.elim | exact hc h | simpa [unitPattern, unitEquiv, addLeaf, unitColor] using h

/-- Actual source data for a unit move. The protected neighbor is outside the
ENTIRE output image, not merely distinct from the distinguished output. -/
structure LeafSource (S : SimpleGraph W) (out : Option M → W) where
  injective : Function.Injective out
  anchor : W
  leaf : Leaf S (out none) anchor
  avoids : ∀ r, anchor ≠ out r

namespace LeafSource
variable {S : SimpleGraph W} {out : Option M → W} (L : LeafSource S out)

/-- The actual source is pruned, not replaced by the new pattern. -/
abbrev SourceVertex (_L : LeafSource S out) := Without (out none)

def source : SimpleGraph L.SourceVertex := prune S (out none)

def inclusion : Copy L.source S := ⟨⟨Subtype.val, fun {_ _} h => h⟩, Subtype.val_injective⟩

def output : Option M → L.SourceVertex
  | none => ⟨L.anchor, L.avoids none⟩
  | some r => ⟨out (some r), fun he => Option.some_ne_none r (L.injective he)⟩

@[simp] theorem output_new : (L.output none).val = L.anchor := rfl
@[simp] theorem output_old (r : M) : (L.output (some r)).val = out (some r) := rfl

theorem output_injective : Function.Injective L.output := by
  rintro (_ | r) (_ | s) he
  · rfl
  · exact (L.avoids (some s) (congrArg Subtype.val he)).elim
  · exact (L.avoids (some r) (congrArg Subtype.val he).symm).elim
  · exact L.injective (congrArg Subtype.val he)

theorem source_tree [Fintype W] (hS : S.IsTree) : L.source.IsTree := L.leaf.isTree_prune hS

/-- Exact nonport source positions are retained, including all pre-existing folds. -/
theorem output_commutes (r : M) : L.inclusion (L.output (some r)) = out (some r) := rfl

theorem output_color {c : Option M ⊕ N → Bool} {σ : W → Bool}
    (hσ : ProperColor S σ) (hc : ∀ r, σ (out r) = c (.inl r)) (r : Option M) :
    σ (L.output r).val = unitColor c (.inl r) := by
  cases r with
  | none =>
    have hh := hσ L.leaf.adj
    have hp := hc none
    change σ L.anchor = !(c (.inl none))
    cases h₁ : σ L.anchor <;> cases h₂ : c (.inl none) <;> simp_all
  | some r => exact hc (some r)

/-- The promoted source port is a leaf only with an additional genuine stem.
This geometric hypothesis is NOT a conclusion of the unit tail inequality. -/
theorem next_leaf (x : W) (hx : x ≠ out none)
    (hstem : ∀ w, S.Adj L.anchor w ↔ w = out none ∨ w = x) :
    Leaf L.source (L.output none) ⟨x, hx⟩ := by
  intro w
  change S.Adj L.anchor w.val ↔ w = ⟨x, hx⟩
  rw [hstem]
  simp only [w.property, false_or, Subtype.ext_iff]

theorem next_protected (x : W) (hx : x ≠ out none)
    (hanchor : x ≠ L.anchor) (hout : ∀ r : M, x ≠ out (some r)) :
    ∀ r, (⟨x, hx⟩ : L.SourceVertex) ≠ L.output r := by
  rintro (_ | r) he
  · exact hanchor (congrArg Subtype.val he)
  · exact hout r (congrArg Subtype.val he)

end LeafSource

/-- Canonical source tail. `Ample` is the exact physical capacity predicate,
not a rolewise packing or a capacity in an auxiliary host.  Using the predicate
also makes the definition meaningful for empty input interiors. -/
def tail [Fintype W] [Fintype V] (F : SimpleGraph (R ⊕ N))
    (S : SimpleGraph W) (out : R → W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (σ : W → Bool) (q : ℕ) : ℝ :=
  orientedProb G S side σ (fun φ => Function.Injective φ ∧ Ample F G (φ ∘ out) q)

theorem tail_nonneg [Fintype W] [Fintype V] (F : SimpleGraph (R ⊕ N))
    (S : SimpleGraph W) (out : R → W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (σ : W → Bool) (q : ℕ) : 0 ≤ tail F S out G side σ q :=
  orientedProb_nonneg _ _ _ _ _

end Erdos571.UnitFrontier
