import Submission.Graph.ConstructionsSubdivision

/-! Two *distinct* hubs, with attachment to an arbitrary specified subset of old
vertices. Taking all old vertices gives the unrooted constructor `B`; restricting
to old nonroots will give the rooted constructor `A`. -/
namespace Erdos571Proof
namespace TwoHub

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ)
variable (attach : V → Prop)

abbrev Vertex := Fin 2 ⊕ Subdivision.Vertex G c m
abbrev Edge := Subdivision.Segment G c m ⊕ {v : V // attach v}

 def left : Edge G c m attach → Vertex G c m
  | .inl p => .inr (Subdivision.leftPoint G c m p)
  | .inr v => .inl (c v.1)

 def right : Edge G c m attach → Vertex G c m
  | .inl p => .inr (Subdivision.rightPoint G c m p)
  | .inr v => .inr (.inl v.1)

 theorem ne (e : Edge G c m attach) : left G c m attach e ≠ right G c m attach e := by
  cases e with
  | inl p => exact fun h => Subdivision.point_ne G c m p (Sum.inr.inj h)
  | inr v => exact Sum.inl_ne_inr

 theorem pair_injective :
    Injective (fun e : Edge G c m attach => s(left G c m attach e, right G c m attach e)) := by
  intro e f h
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      apply congrArg Sum.inl
      apply Subdivision.segment_injective G c m
      apply Sym2.eq_iff.mpr
      simpa only [left, right, Sym2.eq_iff, Sum.inr.injEq] using h
    | inr f => simp [left, right] at h
  | inr e =>
    cases f with
    | inl f => simp [left, right] at h
    | inr f =>
      apply congrArg Sum.inr
      apply Subtype.ext
      simpa only [left, right, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, false_and, or_false] using (Sym2.eq_iff.mp h).resolve_right (by simp [left, right]) |>.2

 def model : EdgeModel (Vertex G c m) (Edge G c m attach) :=
  ⟨left G c m attach, right G c m attach, ne G c m attach, pair_injective G c m attach⟩

 def graph : SimpleGraph (Vertex G c m) := (model G c m attach).graph

/-- The two hubs are distinct, regardless of whether their eventual new colors agree. -/
theorem hubs_distinct : (Sum.inl (0 : Fin 2) : Vertex G c m) ≠ Sum.inl 1 := by simp

 def opposite (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

 theorem opposite_ne (d : Fin 2) : opposite d ≠ d := by
  fin_cases d <;> decide

 def oldColor (m : ℕ) (d : Fin 2) : Fin 2 :=
  if d = 0 then 0 else Subdivision.bit (m + 1)

 def color : Vertex G c m → Fin 2
  | .inl d => opposite (oldColor m d)
  | .inr v => Subdivision.coloring G c m v

 theorem color_old (v : V) : color G c m (.inr (.inl v)) = oldColor m (c v) := by
  simp only [color, Subdivision.coloring_old, oldColor]
  split_ifs <;> rfl

 def coloring : (graph G c m attach).Coloring (Fin 2) :=
  (model G c m attach).coloring (color G c m) (by
    intro e
    cases e with
    | inl p => exact (Subdivision.coloring G c m).valid (Subdivision.segment_adj G c m p)
    | inr v =>
      change opposite (oldColor m (c v.1)) ≠ color G c m (.inr (.inl v.1))
      rw [color_old]
      exact opposite_ne _)

@[simp] theorem coloring_old (v : V) :
    coloring G c m attach (.inr (.inl v)) = oldColor m (c v) := color_old G c m v

@[simp] theorem coloring_internal (e : ColoredEdge.Edge G c) (i : Fin m) :
    coloring G c m attach (.inr (.inr (e, i))) = Subdivision.bit (i.val + 1) := rfl

/-- The subdivided old graph is a spanning nonhub subgraph. -/
def subdivisionCopy : (Subdivision.graph G c m).Copy (graph G c m attach) where
  toHom :=
    { toFun := Sum.inr
      map_rel' := by
        intro x y h
        obtain ⟨p, hp | hp⟩ := (Subdivision.model G c m).adj_iff x y |>.1 h
        · exact (model G c m attach).adj_iff _ _ |>.2 ⟨.inl p, Or.inl ⟨congrArg Sum.inr hp.1, congrArg Sum.inr hp.2⟩⟩
        · exact (model G c m attach).adj_iff _ _ |>.2 ⟨.inl p, Or.inr ⟨congrArg Sum.inr hp.1, congrArg Sum.inr hp.2⟩⟩ }
  injective' := Sum.inr_injective

 theorem hub_adj {v : V} (hv : attach v) :
    (graph G c m attach).Adj (.inl (c v)) (.inr (.inl v)) :=
  (model G c m attach).adj (.inr ⟨v, hv⟩)

 theorem card_edges [Fintype V] :
    (graph G c m attach).edgeFinset.card =
      Fintype.card {v : V // attach v} + (m + 1) * G.edgeFinset.card := by
  classical
  rw [graph, EdgeModel.card_edges, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, ColoredEdge.card]
  ac_rfl

@[simp] theorem adj_nonhub_iff (x y : Subdivision.Vertex G c m) :
    (graph G c m attach).Adj (.inr x) (.inr y) ↔ (Subdivision.graph G c m).Adj x y := by
  rw [graph, Subdivision.graph, EdgeModel.adj_iff, EdgeModel.adj_iff]
  simp only [model, Subdivision.model, Sum.exists, left, right, Sum.inr.injEq, Sum.inl_ne_inr, false_and,
    or_self, exists_false, or_false]

@[simp] theorem hub_old_adj_iff (d : Fin 2) (v : V) :
    (graph G c m attach).Adj (.inl d) (.inr (.inl v)) ↔ attach v ∧ c v = d := by
  rw [graph, EdgeModel.adj_iff]
  simp only [model, Sum.exists, left, right, Sum.inr_ne_inl, false_and, and_false,
    or_self, exists_false, false_or, Sum.inl.injEq, Sum.inr.injEq, or_false]
  constructor
  · rintro ⟨⟨u, hu⟩, hc, he⟩
    dsimp at he hc
    subst u
    exact ⟨hu, hc⟩
  · rintro ⟨hv, hc⟩
    exact ⟨⟨v, hv⟩, hc, rfl⟩

@[simp] theorem hubs_not_adj (d e : Fin 2) :
    ¬ (graph G c m attach).Adj (.inl d) (.inl e) := by
  rw [graph, EdgeModel.adj_iff]
  simp [model, left, right, Sum.exists]

/-- Both hubs have a neighbor, so adding them preserves connectedness. -/
theorem connected (hG : G.Connected)
    (hattach : ∀ d : Fin 2, ∃ v, attach v ∧ c v = d) :
    (graph G c m attach).Connected := by
  obtain ⟨v⟩ := hG.nonempty
  have hs := Subdivision.connected G c m hG
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨.inr (.inl v), ?_⟩
  intro w
  cases w with
  | inl d =>
    obtain ⟨u, hu, hcu⟩ := hattach d
    have hreach := (hs (.inl v) (.inl u)).map (subdivisionCopy G c m attach).toHom
    change (graph G c m attach).Reachable (.inr (.inl v)) (.inr (.inl u)) at hreach
    exact hreach.trans (by simpa [hcu] using (hub_adj G c m attach hu).symm.reachable)
  | inr w => exact (hs (.inl v) w).map (subdivisionCopy G c m attach).toHom

end TwoHub

/-- The unrooted two-hub constructor. Old edges become private length-`k` paths
for `k ≥ 1`; hub edges, attached to *all* old vertices of each specified color,
are not subdivided. -/
def B {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ) :
    SimpleGraph (TwoHub.Vertex G c (k - 1)) :=
  TwoHub.graph G c (k - 1) (fun _ => True)

 def B_coloring {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ) :
    (B G c k).Coloring (Fin 2) := TwoHub.coloring G c (k - 1) (fun _ => True)

 theorem B_connected {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ)
    (hG : G.Connected) (hc : Function.Surjective c) : (B G c k).Connected :=
  TwoHub.connected G c (k - 1) _ hG (fun d => by
    obtain ⟨v, hv⟩ := hc d
    exact ⟨v, trivial, hv⟩)

end Erdos571Proof
