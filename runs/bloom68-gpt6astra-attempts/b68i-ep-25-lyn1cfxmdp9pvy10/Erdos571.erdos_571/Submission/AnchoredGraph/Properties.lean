import Submission.AnchoredGraph.Basic

/-!
# Counting and structural properties of anchored subdivisions

In particular the nonroot and edge counts of `P F c k` are exactly
`a + (k - 1) * b` and `a + k * b`. These equalities even hold for the
length-zero convention. Connectedness requires positive length, as it should.
-/

namespace Erdos571Proof
namespace AnchoredGraph

open SimpleGraph

variable {V R U : Type*}

/-- Trimming never introduces more than the two original color anchors. -/
theorem card_anchors_le_two (F : RootedGraph R U) (c : F.Bicoloring) :
    Fintype.card (Anchor F c) ≤ 2 := by
  exact (Fintype.card_le_of_embedding
    (⟨Subtype.val, Subtype.val_injective⟩ : Anchor F c ↪ Bool)).trans_eq Fintype.card_bool

namespace Q

variable (J : SimpleGraph V) (c : J.Coloring Bool) (k : ℕ)

/-- Each old vertex contributes exactly one anchor edge. -/
def linkOf (v : V) : AnchorExtension.Link (link J c k) :=
  ⟨(c v, .inl v), rfl⟩

noncomputable def linkEquiv : V ≃ AnchorExtension.Link (link J c k) :=
  Equiv.ofBijective (linkOf J c k) ⟨by
    intro v w h
    exact Sum.inl.inj (congrArg (fun p => p.val.2) h), by
    rintro ⟨⟨b, v | p⟩, h⟩
    · exact ⟨v, Subtype.ext (Prod.ext h rfl)⟩
    · exact h.elim⟩

/-- Label edges of `Q` by old vertices or by a base edge and a segment index. -/
noncomputable def edgeEquiv :
    (V ⊕ (Subdivision.OrientedEdge J c × Fin k)) ≃ (Q J c k).edgeSet :=
  (Equiv.sumCongr (linkEquiv J c k) (Subdivision.edgeEquiv J c k)).trans
    (AnchorExtension.edgeEquiv _ _)

/-- The canonical replacement path inside `Q`. -/
def pathVertex (e : Subdivision.OrientedEdge J c) (j : Fin (k + 1)) : QVertex J c k :=
  bodyEmbedding J c k (Subdivision.edgeVertex J c k e j)

@[simp] theorem pathVertex_zero (e : Subdivision.OrientedEdge J c) :
    pathVertex J c k e 0 = old J c k e.val.1 := by
  rw [pathVertex, Subdivision.edgeVertex_zero J c k e]
  rfl

@[simp] theorem pathVertex_last (hk : 0 < k) (e : Subdivision.OrientedEdge J c) :
    pathVertex J c k e (Fin.last k) = old J c k e.val.2 := by
  rw [pathVertex, Subdivision.edgeVertex_last J c hk e]
  rfl

@[simp] theorem pathVertex_inner (e : Subdivision.OrientedEdge J c) (i : Fin (k - 1)) :
    pathVertex J c k e ⟨i.val + 1, by omega⟩ = inner J c k e i := by
  rw [pathVertex, Subdivision.edgeVertex_inner J c k e i]
  rfl

theorem pathVertex_injective (e : Subdivision.OrientedEdge J c) :
    Function.Injective (pathVertex J c k e) :=
  (bodyEmbedding J c k).injective.comp (Subdivision.edgeVertex_injective J c k e)

theorem pathVertex_adj (e : Subdivision.OrientedEdge J c) (j : Fin k) :
    (Q J c k).Adj (pathVertex J c k e j.castSucc) (pathVertex J c k e j.succ) :=
  (bodyEmbedding J c k).toHom.map_adj (Subdivision.edgeVertex_adj J c k e j)

/-- A replacement path in the shared sequence-based path API. -/
def edgePath (e : Subdivision.OrientedEdge J c) : Erdos571Proof.Path (Q J c k) k :=
  ⟨pathVertex J c k e, pathVertex_injective J c k e, pathVertex_adj J c k e⟩

@[simp] theorem edgeEquiv_inl_val (v : V) :
    (edgeEquiv J c k (.inl v)).val = s(anchor J c k (c v), old J c k v) := rfl

@[simp] theorem edgeEquiv_inr_val (e : Subdivision.OrientedEdge J c) (j : Fin k) :
    (edgeEquiv J c k (.inr (e, j))).val =
      s(pathVertex J c k e j.castSucc, pathVertex J c k e j.succ) := rfl

theorem card_edges [Finite V] :
    Nat.card (Q J c k).edgeSet = Nat.card V + k * Nat.card J.edgeSet := by
  rw [← Nat.card_congr (edgeEquiv J c k), Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.card_congr (Subdivision.orientedEdgeEquiv J c), Nat.mul_comm]

theorem card_vertices [Fintype V] :
    Fintype.card (QVertex J c k) =
      2 + Fintype.card V + (k - 1) * Nat.card J.edgeSet := by
  have he : Fintype.card (Subdivision.OrientedEdge J c) = Nat.card J.edgeSet := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Subdivision.orientedEdgeEquiv J c)]
  simp [QVertex, Subdivision.Vertex, he, Nat.mul_comm, Nat.add_assoc]

/-- There are no private vertices when `k = 1`. -/
theorem vertex_one_cases (v : QVertex J c 1) :
    (∃ b, v = anchor J c 1 b) ∨ (∃ x, v = old J c 1 x) := by
  rcases v with b | (x | ⟨e, i⟩)
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨x, rfl⟩
  · exact Fin.elim0 i

end Q

namespace P

variable (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ)

/-- The used anchor belonging to an old nonroot. -/
def anchorOf (u : U) : Anchor F c := ⟨c (.inr u), u, rfl⟩

@[simp] theorem anchorOf_val (u : U) : (anchorOf F c u).val = c (.inr u) := rfl

instance anchorNonempty [Nonempty U] : Nonempty (Anchor F c) :=
  Nonempty.map (anchorOf F c) inferInstance

@[simp] theorem card_roots [Fintype R] :
    Fintype.card (PRoot F c) = Fintype.card R + Fintype.card (Anchor F c) := Fintype.card_sum

theorem card_roots_le [Fintype R] :
    Fintype.card (PRoot F c) ≤ Fintype.card R + 2 := by
  rw [card_roots]
  exact Nat.add_le_add_left (card_anchors_le_two F c) _

/-- Every retained anchor has an old nonroot neighbor, by construction. -/
theorem anchor_has_neighbor (a : Anchor F c) :
    ∃ u : U, (P F c k).graph.Adj (anchor F c k a) (old F c k u) := a.property

/-- Each old nonroot contributes exactly one new anchor edge. -/
def linkOf (u : U) : AnchorExtension.Link (link F c k) :=
  ⟨(anchorOf F c u, .inl (.inr u)), rfl⟩

noncomputable def linkEquiv : U ≃ AnchorExtension.Link (link F c k) :=
  Equiv.ofBijective (linkOf F c k) ⟨by
    intro u v h
    exact Sum.inr.inj (Sum.inl.inj (congrArg (fun p => p.val.2) h)), by
    rintro ⟨⟨a, (r | u) | p⟩, h⟩
    · exact h.elim
    · exact ⟨u, Subtype.ext (Prod.ext (Subtype.ext h) rfl)⟩
    · exact h.elim⟩

/-- Exact edge labels: one anchor edge per old nonroot, and `k` path edges
per base edge. This equivalence is also useful for local incidence counts. -/
noncomputable def edgeEquiv :
    (U ⊕ (F.OrientedEdge c × Fin k)) ≃ (P F c k).graph.edgeSet :=
  ((Equiv.sumCongr (linkEquiv F c k) (Subdivision.edgeEquiv F.graph c k)).trans
    (AnchorExtension.edgeEquiv _ _)).trans (attachmentIso F c k).symm.mapEdgeSet

/-- The copy of the subdivision body in the rooted construction. -/
def bodyEmbedding : Subdivision.graph F.graph c k ↪g (P F c k).graph :=
  (AnchorExtension.bodyEmbedding _ _).trans (attachmentIso F c k).symm.toEmbedding

@[simp] theorem bodyEmbedding_old (v : R ⊕ U) :
    bodyEmbedding F c k (Subdivision.old F.graph c v) = oldVertex F c k v := by
  cases v <;> rfl

@[simp] theorem bodyEmbedding_inner (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    bodyEmbedding F c k (Subdivision.inner F.graph c e i) = inner F c k e i := rfl

/-- Position `j` on the path replacing an edge of the rooted graph. -/
def pathVertex (e : F.OrientedEdge c) (j : Fin (k + 1)) : PVertex F c k :=
  bodyEmbedding F c k (Subdivision.edgeVertex F.graph c k e j)

@[simp] theorem pathVertex_zero (e : F.OrientedEdge c) :
    pathVertex F c k e 0 = oldVertex F c k e.val.1 := by
  rw [pathVertex, Subdivision.edgeVertex_zero F.graph c k e, bodyEmbedding_old]

@[simp] theorem pathVertex_last (hk : 0 < k) (e : F.OrientedEdge c) :
    pathVertex F c k e (Fin.last k) = oldVertex F c k e.val.2 := by
  simp [pathVertex, Subdivision.edgeVertex_last F.graph c hk e]

@[simp] theorem pathVertex_inner (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    pathVertex F c k e ⟨i.val + 1, by omega⟩ = inner F c k e i := by
  rw [pathVertex, Subdivision.edgeVertex_inner F.graph c k e i, bodyEmbedding_inner]

theorem pathVertex_injective (e : F.OrientedEdge c) : Function.Injective (pathVertex F c k e) :=
  (bodyEmbedding F c k).injective.comp (Subdivision.edgeVertex_injective F.graph c k e)

theorem pathVertex_adj (e : F.OrientedEdge c) (j : Fin k) :
    (P F c k).graph.Adj (pathVertex F c k e j.castSucc) (pathVertex F c k e j.succ) :=
  (bodyEmbedding F c k).toHom.map_adj (Subdivision.edgeVertex_adj F.graph c k e j)

/-- A replacement path in the shared sequence-based path API. -/
def edgePath (e : F.OrientedEdge c) : Erdos571Proof.Path (P F c k).graph k :=
  ⟨pathVertex F c k e, pathVertex_injective F c k e, pathVertex_adj F c k e⟩

@[simp] theorem edgeEquiv_inl_val (u : U) :
    (edgeEquiv F c k (.inl u)).val = s(anchor F c k (anchorOf F c u), old F c k u) := rfl

@[simp] theorem edgeEquiv_inr_val (e : F.OrientedEdge c) (j : Fin k) :
    (edgeEquiv F c k (.inr (e, j))).val =
      s(pathVertex F c k e j.castSucc, pathVertex F c k e j.succ) := rfl

/-- Every new nonroot is counted once, even when the subdivision length is one. -/
theorem card_nonroots [Fintype R] [Fintype U] :
    Fintype.card (PNonroot F c k) = Fintype.card U + (k - 1) * F.edgeCount := by
  have he : Fintype.card (F.OrientedEdge c) = F.edgeCount := by
    rw [RootedGraph.edgeCount, ← Nat.card_eq_fintype_card,
      Nat.card_congr (F.orientedEdgeEquiv c)]
  simp [PNonroot, he, Nat.mul_comm]

/-- The exact edge-count transformation `b' = a + k b`. -/
theorem edgeCount [Fintype R] [Fintype U] :
    (P F c k).edgeCount = Fintype.card U + k * F.edgeCount := by
  unfold RootedGraph.edgeCount
  rw [← Nat.card_congr (edgeEquiv F c k), Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.card_congr (F.orientedEdgeEquiv c), Nat.card_eq_fintype_card (α := U), Nat.mul_comm]

/-- The explicit bipartition of `P`, with no restriction on the parity of `k`. -/
def bicoloring : (P F c k).Bicoloring :=
  (AnchorExtension.bicoloring _ _ (Subdivision.bicoloring F.graph c k)
    (fun a : Anchor F c => !(Subdivision.oldColor k a.val)) (by
      rintro a ((r | u) | p) h
      · exact h.elim
      · change c (.inr u) = a.val at h
        rw [Subdivision.bicoloring_old, h]
        exact Bool.not_ne_self _
      · exact h.elim)).comp (attachmentIso F c k).toHom

@[simp] theorem bicoloring_oldVertex (v : R ⊕ U) :
    bicoloring F c k (oldVertex F c k v) = Subdivision.oldColor k (c v) := by
  cases v <;> exact Subdivision.bicoloring_old F.graph c k _

@[simp] theorem bicoloring_anchor (a : Anchor F c) :
    bicoloring F c k (anchor F c k a) = !(Subdivision.oldColor k a.val) := rfl

@[simp] theorem bicoloring_inner (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    bicoloring F c k (inner F c k e i) = Subdivision.parity (i.val + 1) := rfl

theorem isBipartite : (P F c k).graph.IsBipartite :=
  (P F c k).isBipartite_iff_nonempty_bicoloring.mpr ⟨bicoloring F c k⟩

/-- Trimming unused anchors makes connectedness unconditional on the two old
color classes. In particular this applies when `R` and `U` are both nonempty. -/
theorem connected (hk : 0 < k) (h : F.graph.Connected) : (P F c k).graph.Connected := by
  apply (attachmentIso F c k).connected_iff.mpr
  apply AnchorExtension.connected _ _ (Subdivision.connected F.graph c hk h)
  intro a
  obtain ⟨u, hu⟩ := a.property
  exact ⟨.inl (.inr u), hu⟩

/-- Nonempty proper root sets remain nonempty and proper. -/
theorem proper_roots [Nonempty R] [Nonempty U] :
    (Set.range (Sum.inl : PRoot F c → PVertex F c k)).Nonempty ∧
      Set.range (Sum.inl : PRoot F c → PVertex F c k) ≠ Set.univ := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨u⟩ := ‹Nonempty U›
  refine ⟨⟨root F c k r, ⟨.inl r, rfl⟩⟩, ?_⟩
  intro h
  have hu : old F c k u ∈ Set.range (Sum.inl : PRoot F c → PVertex F c k) := by
    rw [h]
    trivial
  obtain ⟨a, ha⟩ := hu
  cases ha

/-- Length one has only old vertices and retained anchors, never private vertices. -/
theorem vertex_one_cases (v : PVertex F c 1) :
    (∃ x, v = oldVertex F c 1 x) ∨ (∃ a, v = anchor F c 1 a) := by
  rcases v with (r | a) | (u | ⟨e, i⟩)
  · exact Or.inl ⟨.inl r, rfl⟩
  · exact Or.inr ⟨a, rfl⟩
  · exact Or.inl ⟨.inr u, rfl⟩
  · exact Fin.elim0 i

end P
end AnchoredGraph
end Erdos571Proof
