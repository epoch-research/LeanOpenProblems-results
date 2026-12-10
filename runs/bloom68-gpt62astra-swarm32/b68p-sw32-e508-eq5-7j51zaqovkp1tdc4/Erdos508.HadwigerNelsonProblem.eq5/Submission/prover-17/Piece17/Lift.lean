import FormalConjecturesUtil

/-!
# A masked lift of a graph along a piece-color map

Only active pieces can be endpoints of edges. Restricting to them gives the induced
color graph when the active pieces correspond bijectively to the active colors.
No finiteness assumptions, nor any injectivity on inactive pieces, are needed.
-/

namespace Piece17

open SimpleGraph

variable {I J : Type*}

/-- Pull back color adjacency on `A`, leaving every piece outside `A` isolated. -/
def maskedLift (A : Set J) (col : J → I) (G : SimpleGraph I) : SimpleGraph J where
  Adj a b := a ∈ A ∧ b ∈ A ∧ G.Adj (col a) (col b)
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.2.2

variable {A : Set J} {col : J → I} {B : Set I} {G : SimpleGraph I}

@[simp] theorem maskedLift_adj {a b : J} :
    (maskedLift A col G).Adj a b ↔ a ∈ A ∧ b ∈ A ∧ G.Adj (col a) (col b) := Iff.rfl

theorem maskedLift_isIsolated {a : J} (ha : a ∉ A) : (maskedLift A col G).IsIsolated a :=
  fun _ hab ↦ ha hab.1

theorem maskedLift_support_subset : (maskedLift A col G).support ⊆ A :=
  fun _ ⟨_, hab⟩ ↦ hab.1

/-- Coloring all pieces is a homomorphism, but need not be injective. -/
def maskHom (A : Set J) (col : J → I) (G : SimpleGraph I) : maskedLift A col G →g G where
  toFun := col
  map_rel' h := h.2.2

@[simp] theorem maskHom_apply (a : J) : maskHom A col G a = col a := rfl

/-- On the active subtype, an injective color map gives an embedding into the hue graph on `B`. -/
def maskEmbedding (G : SimpleGraph I) (hm : Set.MapsTo col A B) (hi : Set.InjOn col A) :
    (maskedLift A col G).induce A ↪g G.induce B where
  toFun a := ⟨col a, hm a.prop⟩
  inj' a b e := Subtype.ext (hi a.prop b.prop (congrArg Subtype.val e))
  map_rel_iff' {a b} := ⟨fun h ↦ ⟨a.prop, b.prop, h⟩, fun h ↦ h.2.2⟩

/-- Relabel the graph of active pieces by their colors. -/
noncomputable def maskIso (G : SimpleGraph I) (h : Set.BijOn col A B) :
    (maskedLift A col G).induce A ≃g G.induce B where
  toEquiv := h.equiv col
  map_rel_iff' {a b} := ⟨fun hab ↦ ⟨a.prop, b.prop, hab⟩, fun hab ↦ hab.2.2⟩

@[simp] theorem maskIso_apply (h : Set.BijOn col A B) (a : A) :
    maskIso G h a = ⟨col a, h.mapsTo a.prop⟩ := rfl

/-- A walk in the induced hue graph gives reachability in the full graph of pieces. -/
theorem maskedLift_reachable (h : Set.BijOn col A B) {a b : J} (ha : a ∈ A) (hb : b ∈ A)
    (hr : (G.induce B).Reachable ⟨col a, h.mapsTo ha⟩ ⟨col b, h.mapsTo hb⟩) :
    (maskedLift A col G).Reachable a b := by
  have r := (Iso.reachable_iff (φ := maskIso G h) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)).mp hr
  exact r.map (Embedding.induce A).toHom

/-- Every piece cycle projects to a simple cycle on `B`. The final equality records the
actual projected walk, so in particular its edges, order, and length are preserved. -/
theorem maskedLift_cycle (hm : Set.MapsTo col A B) (hi : Set.InjOn col A) {v : J}
    {w : (maskedLift A col G).Walk v v} (hw : w.IsCycle) :
    ∃ hv : col v ∈ B, ∃ c : (G.induce B).Walk ⟨col v, hv⟩ ⟨col v, hv⟩,
      c.IsCycle ∧ c.map (Embedding.induce B).toHom = w.map (maskHom A col G) := by
  have hs : ∀ x ∈ w.support, x ∈ A := fun _ hx ↦
    maskedLift_support_subset (mem_support_of_mem_walk_support w hw.not_nil hx)
  let p := w.induce A hs
  let inc := (Embedding.induce (G := maskedLift A col G) A).toHom
  have hback : p.map inc = w := Walk.map_induce w hs
  have hp : p.IsCycle := Walk.IsCycle.of_map (f := inc)
    ((congrArg (fun t : (maskedLift A col G).Walk v v ↦ t.IsCycle) hback).mpr hw)
  let e := maskEmbedding G hm hi
  let forget := (Embedding.induce (G := G) B).toHom
  refine ⟨hm (hs _ w.start_mem_support), p.map e.toHom, hp.map e.injective, ?_⟩
  exact (Walk.map_map e.toHom forget p).trans <|
    (Walk.map_map inc (maskHom A col G) p).symm.trans (congrArg (Walk.map (maskHom A col G)) hback)

/-- A cycle may start in any subgraph of the lifted graph, not necessarily an induced one. -/
theorem maskedLift_subgraph_cycle (hm : Set.MapsTo col A B) (hi : Set.InjOn col A)
    (H : (maskedLift A col G).Subgraph) {v : H.verts} {w : H.coe.Walk v v} (hw : w.IsCycle) :
    ∃ hv : col v ∈ B, ∃ c : (G.induce B).Walk ⟨col v, hv⟩ ⟨col v, hv⟩,
      c.IsCycle ∧ c.map (Embedding.induce B).toHom = (w.map H.hom).map (maskHom A col G) :=
  maskedLift_cycle hm hi (hw.map H.hom_injective)

/-- Only acyclicity on the relevant colors matters. -/
theorem maskedLift_isAcyclic_of_induce (hB : (G.induce B).IsAcyclic) (hm : Set.MapsTo col A B)
    (hi : Set.InjOn col A) : (maskedLift A col G).IsAcyclic := by
  intro v w hw
  obtain ⟨_, c, hc, _⟩ := maskedLift_cycle hm hi hw
  exact hB c hc

/-- Acyclicity is unchanged by bijective active relabeling and adding inactive isolated vertices. -/
theorem maskedLift_isAcyclic_iff (h : Set.BijOn col A B) :
    (maskedLift A col G).IsAcyclic ↔ (G.induce B).IsAcyclic :=
  ⟨fun hL ↦ (maskIso G h).isAcyclic_iff.mp (hL.induce A),
    fun hB ↦ maskedLift_isAcyclic_of_induce hB h.mapsTo h.injOn⟩

/-- Pulling a forest back along a map injective on active pieces yields a forest on all pieces. -/
theorem maskedLift_isAcyclic (hG : G.IsAcyclic) (hi : Set.InjOn col A) :
    (maskedLift A col G).IsAcyclic :=
  maskedLift_isAcyclic_of_induce (hG.induce (col '' A)) (Set.mapsTo_image col A) hi

end Piece17
