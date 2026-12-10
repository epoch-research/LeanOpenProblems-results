import Submission.Context

/-!
# A layered host of tagged cones

A raw vertex is a tree whose root lists its children on a subset of `I × W`.
Only edges to children at strictly earlier levels count. We retain the vertices
whose earlier children span no triangle in the raw graph. This is a local
condition: it need not be checked recursively down the tree.
-/

namespace Erdos595.Construction

universe u

open Function

private abbrev Twin (I W : Type u) := Set (((I × W) → ℕ) × W)

private inductive Raw (I W T : Type u) : Type u where
  | node (level : I) (tag : T) (id : Twin I W) (dom : Set (I × W))
      (children : dom → Raw I W T)

variable {I W T : Type u}

private def level : Raw I W T → I
  | .node j _ _ _ _ => j

private def tag : Raw I W T → T
  | .node _ t _ _ _ => t

private def twinId : Raw I W T → Twin I W
  | .node _ _ k _ _ => k

private def Child (x : Raw I W T) : Raw I W T → Prop
  | .node _ _ _ _ f => ∃ p, f p = x

variable [LinearOrder I]

private def EarlierChild (x y : Raw I W T) : Prop := level x < level y ∧ Child x y

private def rawGraph : SimpleGraph (Raw I W T) where
  Adj x y := EarlierChild x y ∨ EarlierChild y x
  symm.symm _ _ h := h.symm
  loopless.irrefl x h := (lt_irrefl (level x)) (h.elim And.left And.left)

private theorem raw_adj_iff {x y : Raw I W T} (hle : level x ≤ level y) :
    rawGraph.Adj x y ↔ EarlierChild x y :=
  or_iff_left (fun h : EarlierChild y x => hle.not_gt h.1)

private def Valid (v : Raw I W T) : Prop :=
  ∀ x y z, EarlierChild x v → EarlierChild y v → EarlierChild z v →
    rawGraph.Adj x y → rawGraph.Adj x z → rawGraph.Adj y z → False

private abbrev Vertex (I W T : Type u) [LinearOrder I] := {v : Raw I W T // Valid v}

private def graph (I W T : Type u) [LinearOrder I] : SimpleGraph (Vertex I W T) :=
  rawGraph.comap Subtype.val

private theorem graph_horiz (x y : Vertex I W T) (h : level x.val = level y.val) :
    ¬ (graph I W T).Adj x y := fun hxy => (raw_adj_iff h.le |>.mp hxy).1.ne h

/-- Removing a vertex of greatest level from a four-clique would leave a
triangle of earlier children of that vertex. -/
private theorem graph_free : (graph I W T).CliqueFree 4 := by
  classical
  intro s hs
  have hs₀ : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun x => level x.val) hs₀
  have child (x : Vertex I W T) (hx : x ∈ s.erase v) : EarlierChild x.val v.val := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (raw_adj_iff (hmax x hmem)).mp (hs.isClique hmem hv hne)
  have h₃ : (graph I W T).IsNClique 3 (s.erase v) := hs.erase_of_mem hv
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := SimpleGraph.is3Clique_iff.mp h₃
  exact v.prop _ _ _ (child x (by simp [he])) (child y (by simp [he]))
    (child z (by simp [he])) hxy hxz hyz

private theorem vertex_nonempty [Nonempty I] [Nonempty T] : Nonempty (Vertex I W T) := by
  let root : Raw I W T := .node (Classical.arbitrary I) (Classical.arbitrary T) ∅ ∅
    (fun p => False.elim p.prop)
  refine ⟨⟨root, ?_⟩⟩
  intro x _ _ hx _ _ _ _ _
  obtain ⟨p, _⟩ := hx.2
  exact p.prop

/-- With `Set (P × W)` many twin IDs, a `P`-valued record repeats on a
`W`-indexed family. Otherwise we could encode every ID by its record and its
position in that record's fiber, contradicting Cantor. -/
private theorem uniform_fiber {P : Type u} (record : Set (P × W) → P) :
    ∃ e : W ↪ Set (P × W), ∀ v w, record (e v) = record (e w) := by
  classical
  let Fiber (r : P) := {s // record s = r}
  have large : ∃ r, Nonempty (W ↪ Fiber r) := by
    by_contra h
    have small (r : P) : Nonempty (Fiber r ↪ W) :=
      (Embedding.total W (Fiber r)).resolve_left (fun e => h ⟨r, e⟩)
    let code : (Σ r, Fiber r) ↪ (Σ _ : P, W) :=
      Embedding.sigmaMap (.refl P) (fun r => Classical.choice (small r))
    let bad := (Equiv.sigmaFiberEquiv record).symm.toEmbedding.trans
      (code.trans (Equiv.sigmaEquivProd P W).toEmbedding)
    exact cantor_injective bad bad.injective
  obtain ⟨r, ⟨g⟩⟩ := large
  exact ⟨g.trans (.subtype _), fun v w => (g v).prop.trans (g w).prop.symm⟩

private def cone (j : I) (old : I → W → Vertex I W T) (D : T → I → W → Prop)
    (t : T) (k : Twin I W) : Raw I W T :=
  .node j t k {p | D t p.1 p.2} (fun p => (old p.val.1 p.val.2).val)

private theorem cone_children {j : I} {old : I → W → Vertex I W T} {D : T → I → W → Prop}
    (early : ∀ t i w, D t i w → level (old i w).val < j) {t : T} {k : Twin I W}
    {x : Raw I W T} : EarlierChild x (cone j old D t k) ↔
      ∃ i w, D t i w ∧ (old i w).val = x := by
  constructor
  · rintro ⟨_, ⟨⟨⟨i, w⟩, hd⟩, he⟩⟩
    exact ⟨i, w, hd, he⟩
  · rintro ⟨i, w, hd, rfl⟩
    exact ⟨early t i w hd, ⟨⟨⟨i, w⟩, hd⟩, rfl⟩⟩

private def treeHost (I W T : Type u) [LinearOrder I] : Host I W T where
  V := Vertex I W T
  g := graph I W T
  free := graph_free
  lev x := level x.val
  horiz := graph_horiz
  spawn c j old D early tri := by
    classical
    have validCone (t k) : Valid (cone j old D t k) := by
      intro x y z hx hy hz hxy hxz hyz
      obtain ⟨i, w, hi, rfl⟩ := (cone_children early).mp hx
      obtain ⟨l, v, hl, rfl⟩ := (cone_children early).mp hy
      obtain ⟨m, u, hm, rfl⟩ := (cone_children early).mp hz
      exact tri t i w l v m u hi hl hm hxy hxz hyz
    let apex (t : T) (k : Twin I W) : Vertex I W T := ⟨_, validCone t k⟩
    let profile (t : T) (k : Twin I W) (p : I × W) := c (old p.1 p.2) (apex t k)
    choose e same using fun t => uniform_fiber (profile t)
    refine ⟨fun t w => apex t (e t w), ?_, fun _ _ => rfl, ?_, ?_⟩
    · rintro ⟨t, w⟩ ⟨t', w'⟩ h
      have ht : t = t' := congrArg (fun x : Vertex I W T => tag x.val) h
      subst t'
      have he : e t w = e t w' := congrArg (fun x : Vertex I W T => twinId x.val) h
      exact Prod.ext rfl ((e t).injective he)
    · intro t w x hx
      change rawGraph.Adj x.val (cone j old D t (e t w)) ↔ _
      rw [raw_adj_iff (y := cone j old D t (e t w)) hx.le, cone_children early]
      simp only [Subtype.val_inj]
    · intro t w z x
      by_cases h : ∃ i y, D t i y ∧ old i y = x
      · obtain ⟨i, y, _, rfl⟩ := h
        exact Or.inl (congrFun (same t w z) (i, y))
      · exact Or.inr h

/-- A layered host with at least one vertex (an empty-child node). -/
theorem host_exists (I W T : Type u) [LinearOrder I] [Nonempty I] [Nonempty W] [Nonempty T] :
    ∃ U : Host I W T, Nonempty U.V :=
  ⟨treeHost I W T, vertex_nonempty⟩

/-- A layered host exists on any nonempty linearly ordered set of levels. -/
theorem host_exist (I W T : Type u) [LinearOrder I] [Nonempty I] [Nonempty W] [Nonempty T] :
    Nonempty (Host I W T) := by
  obtain ⟨U, _⟩ := host_exists I W T
  exact ⟨U⟩

end Erdos595.Construction
