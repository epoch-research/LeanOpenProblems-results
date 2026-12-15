import Submission.RootedGraph

/-!
# Kang–Kim–Liu Densification of Rooted Bipartite Graphs

Given a rooted bipartite graph `F : RootedBipartiteGraph r a` with `b = #F.G.edgeFinset` edges,
its densification `F.densify : RootedBipartiteGraph (r + 2) a` adds two new root vertices
(at indices `r` and `r + 1`), joining root `r` (color `true`) to all non-root vertices of color
`false`, and root `r + 1` (color `false`) to all non-root vertices of color `true`.

We prove:
1. `#((F.densify).incidentEdges S) = #(F.incidentEdges S) + #S` for every `S : Finset (Fin a)`.
2. `#(F.densify).G.edgeFinset = #F.G.edgeFinset + a`.
3. `F.IsBalanced → (F.densify).IsBalanced`.
-/

open SimpleGraph Finset

namespace Erdos571

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- The adjacency relation between a root `i : Fin (r + 2)` and a non-root `u : Fin a` in `F.densify`. -/
def densifyRootAdj (i : Fin (r + 2)) (u : Fin a) : Prop :=
  if h : i.val < r then
    F.G.Adj (Sum.inl ⟨i.val, h⟩) (Sum.inr u)
  else if i.val = r then
    F.color (Sum.inr u) = false
  else
    F.color (Sum.inr u) = true

instance : DecidableRel F.densifyRootAdj := fun i u => by
  unfold densifyRootAdj
  infer_instance

/-- The 2-coloring of `Fin (r + 2) ⊕ Fin a` in `F.densify`. -/
def densifyColor : Fin (r + 2) ⊕ Fin a → Bool
  | Sum.inl i =>
    if h : i.val < r then F.color (Sum.inl ⟨i.val, h⟩)
    else if i.val = r then true
    else false
  | Sum.inr u => F.color (Sum.inr u)

/-- The underlying `SimpleGraph (Fin (r + 2) ⊕ Fin a)` of `F.densify`. -/
def densifyGraph : SimpleGraph (Fin (r + 2) ⊕ Fin a) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl i, Sum.inr u => F.densifyRootAdj i u
    | Sum.inr u, Sum.inl i => F.densifyRootAdj i u
    | Sum.inr u, Sum.inr v => F.G.Adj (Sum.inr u) (Sum.inr v)
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact F.G.symm.symm _ _ h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl i => exact h
    | inr u => exact F.G.loopless.irrefl _ h⟩

instance : DecidableRel F.densifyGraph.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [densifyGraph] <;> infer_instance

/-- Kang–Kim–Liu densification `F_*(1)` of a rooted bipartite graph `F`. -/
def densify : RootedBipartiteGraph (r + 2) a where
  G := F.densifyGraph
  color := F.densifyColor
  valid_color := by
    intro x y hadj
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim hadj
      | inr u =>
        dsimp [densifyGraph, densifyRootAdj, densifyColor] at hadj ⊢
        split_ifs at hadj ⊢ with h1 h2
        · exact F.valid_color hadj
        · simp [hadj]
        · simp [hadj]
    | inr u =>
      cases y with
      | inl i =>
        dsimp [densifyGraph, densifyRootAdj, densifyColor] at hadj ⊢
        split_ifs at hadj ⊢ with h1 h2
        · exact F.valid_color (F.G.symm.symm _ _ hadj)
        · simp [hadj]
        · simp [hadj]
      | inr v =>
        exact F.valid_color hadj
  root_indep := fun _ _ h => h

/-- Embedding of vertices `Fin r ⊕ Fin a ↪ Fin (r + 2) ⊕ Fin a` mapping old roots to `< r`. -/
def embedOldVert (r a : ℕ) : Fin r ⊕ Fin a ↪ Fin (r + 2) ⊕ Fin a where
  toFun
    | Sum.inl i => Sum.inl ⟨i.val, by omega⟩
    | Sum.inr u => Sum.inr u
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr h

/-- Embedding of old edges into `Sym2 (Fin (r + 2) ⊕ Fin a)`. -/
def embedOldEdge (r a : ℕ) : Sym2 (Fin r ⊕ Fin a) ↪ Sym2 (Fin (r + 2) ⊕ Fin a) where
  toFun := Sym2.map (embedOldVert r a)
  inj' := Sym2.map.injective (embedOldVert r a).injective

/-- The new root in `Fin (r + 2)` attached to a non-root vertex `u : Fin a` in `F.densify`. -/
def newRootFor (u : Fin a) : Fin (r + 2) :=
  if F.color (Sum.inr u) = false then ⟨r, by omega⟩ else ⟨r + 1, by omega⟩

/-- The new edge in `Sym2 (Fin (r + 2) ⊕ Fin a)` attached to `u : Fin a` in `F.densify`. -/
def newEdgeFor : Fin a ↪ Sym2 (Fin (r + 2) ⊕ Fin a) where
  toFun u := s(Sum.inl (F.newRootFor u), Sum.inr u)
  inj' := by
    intro u v h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact nomatch h1

lemma newEdgeFor_mem_incidentEdges {S : Finset (Fin a)} {u : Fin a} (hu : u ∈ S) :
    F.newEdgeFor u ∈ (F.densify).incidentEdges S := by
  rw [incidentEdges, mem_filter]
  refine ⟨?_, u, hu, ?_⟩
  · rw [mem_edgeFinset]
    change (F.densify).G.Adj (Sum.inl (F.newRootFor u)) (Sum.inr u)
    dsimp [densify, densifyGraph, densifyRootAdj, newRootFor]
    rcases Bool.eq_false_or_eq_true (F.color (Sum.inr u)) with hc | hc <;> simp [hc]
  · exact Sym2.mem_mk_right _ _

lemma embedOldEdge_mem_incidentEdges {S : Finset (Fin a)} {e : Sym2 (Fin r ⊕ Fin a)}
    (he : e ∈ F.incidentEdges S) :
    embedOldEdge r a e ∈ (F.densify).incidentEdges S := by
  rw [incidentEdges, mem_filter] at he ⊢
  rcases he with ⟨he_edge, u, huS, hue⟩
  refine ⟨?_, u, huS, ?_⟩
  · induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he_edge ⊢
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim (F.root_indep i j he_edge)
      | inr v =>
        change (F.densify).G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr v)
        dsimp [densify, densifyGraph, densifyRootAdj]
        rw [if_pos i.isLt]
        exact he_edge
    | inr v =>
      cases y with
      | inl j =>
        change (F.densify).G.Adj (Sum.inr v) (Sum.inl ⟨j.val, by omega⟩)
        dsimp [densify, densifyGraph, densifyRootAdj]
        rw [if_pos j.isLt]
        exact F.G.symm.symm _ _ he_edge
      | inr w =>
        exact he_edge
  · induction e using Sym2.ind with | _ x y =>
    change Sum.inr u ∈ s(embedOldVert r a x, embedOldVert r a y)
    rw [Sym2.mem_iff] at hue ⊢
    rcases hue with rfl | rfl
    · left; rfl
    · right; rfl

lemma disjoint_old_new_incidentEdges (S : Finset (Fin a)) :
    Disjoint ((F.incidentEdges S).map (embedOldEdge r a)) (S.map F.newEdgeFor) := by
  rw [Finset.disjoint_left]
  intro e he_old he_new
  rw [mem_map] at he_old he_new
  rcases he_old with ⟨e₀, _, rfl⟩
  rcases he_new with ⟨u, _, heq⟩
  induction e₀ using Sym2.ind with | _ x y =>
  change s(Sum.inl (F.newRootFor u), Sum.inr u) = s(embedOldVert r a x, embedOldVert r a y) at heq
  rw [Sym2.eq_iff] at heq
  have hnot : ∀ z : Fin r ⊕ Fin a, embedOldVert r a z ≠ Sum.inl (F.newRootFor u) := by
    intro z hz
    cases z with
    | inl i =>
      dsimp [embedOldVert, newRootFor] at hz
      have hval : i.val = (if F.color (Sum.inr u) = false then (⟨r, by omega⟩ : Fin (r + 2)) else ⟨r + 1, by omega⟩).val :=
        congrArg Fin.val (Sum.inl.inj hz)
      have := i.isLt
      split_ifs at hval <;> simp at hval <;> omega
    | inr v => exact nomatch hz
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hnot x h1.symm
  · exact hnot y h1.symm

/-- In `F.densify`, the incident edges of any `S ⊆ Fin a` decompose into the old incident edges
of `S` and one new edge per vertex in `S`. -/
lemma densify_incidentEdges_eq (S : Finset (Fin a)) :
    (F.densify).incidentEdges S =
      (F.incidentEdges S).map (embedOldEdge r a) ∪ S.map F.newEdgeFor := by
  ext e
  simp only [mem_union, mem_map]
  constructor
  · intro he
    rw [incidentEdges, mem_filter] at he
    rcases he with ⟨he_edge, u, huS, hue⟩
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he_edge
    have hcase : ∀ (i : Fin (r + 2)) (v : Fin a),
        (F.densify).G.Adj (Sum.inl i) (Sum.inr v) → v ∈ S →
        (∃ a_1 ∈ F.incidentEdges S, embedOldEdge r a a_1 = s(Sum.inl i, Sum.inr v)) ∨
          ∃ a_1 ∈ S, F.newEdgeFor a_1 = s(Sum.inl i, Sum.inr v) := by
      intro i v hadj hvS
      dsimp [densify, densifyGraph, densifyRootAdj] at hadj
      by_cases hi : i.val < r
      · rw [dif_pos hi] at hadj
        left
        refine ⟨s(Sum.inl ⟨i.val, hi⟩, Sum.inr v), ?_, ?_⟩
        · rw [incidentEdges, mem_filter]
          refine ⟨?_, v, hvS, Sym2.mem_mk_right _ _⟩
          rw [mem_edgeFinset]
          exact hadj
        · rfl
      · rw [dif_neg hi] at hadj
        right
        refine ⟨v, hvS, ?_⟩
        change s(Sum.inl (F.newRootFor v), Sum.inr v) = s(Sum.inl i, Sum.inr v)
        dsimp [newRootFor]
        by_cases hir : i.val = r
        · rw [ if_pos hir ] at hadj
          rw [ if_pos hadj ]
          have hi_eq : (⟨r, by omega⟩ : Fin (r + 2)) = i := Fin.ext hir.symm
          rw [hi_eq]
        · rw [ if_neg hir ] at hadj
          have hnotfalse : ¬ F.color (Sum.inr v) = false := by simp [hadj]
          rw [ if_neg hnotfalse ]
          have hi_eq : (⟨r + 1, by omega⟩ : Fin (r + 2)) = i := by
            apply Fin.ext
            change r + 1 = i.val
            have := i.isLt
            omega
          rw [hi_eq]
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim he_edge
      | inr v =>
        rw [Sym2.mem_iff] at hue
        rcases hue with h1 | h2
        · exact nomatch h1
        · cases h2
          exact hcase i u he_edge huS
    | inr v =>
      cases y with
      | inl i =>
        rw [Sym2.mem_iff] at hue
        rcases hue with h1 | h2
        · cases h1
          have hsym := hcase i u ((F.densify).G.symm.symm _ _ he_edge) huS
          rcases hsym with ⟨e₀, he₀, heq⟩ | ⟨w, hw, heq⟩
          · left; refine ⟨e₀, he₀, heq.trans (Sym2.eq_swap)⟩
          · right; refine ⟨w, hw, heq.trans (Sym2.eq_swap)⟩
        · exact nomatch h2
      | inr w =>
        left
        refine ⟨s(Sum.inr v, Sum.inr w), ?_, rfl⟩
        rw [incidentEdges, mem_filter]
        refine ⟨?_, u, huS, ?_⟩
        · rw [mem_edgeFinset]
          exact he_edge
        · rw [Sym2.mem_iff] at hue ⊢
          rcases hue with h1 | h2
          · left; exact congrArg Sum.inr (Sum.inr.inj h1)
          · right; exact congrArg Sum.inr (Sum.inr.inj h2)
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨u, huS, rfl⟩)
    · exact F.embedOldEdge_mem_incidentEdges he₀
    · exact F.newEdgeFor_mem_incidentEdges huS

lemma card_densify_incidentEdges (S : Finset (Fin a)) :
    #((F.densify).incidentEdges S) = #(F.incidentEdges S) + #S := by
  rw [F.densify_incidentEdges_eq S,
    card_union_of_disjoint (F.disjoint_old_new_incidentEdges S),
    card_map, card_map]

lemma card_densify_edgeFinset :
    #(F.densify).G.edgeFinset = #F.G.edgeFinset + a := by
  rw [← (F.densify).card_incidentEdges_univ, F.card_densify_incidentEdges univ,
    F.card_incidentEdges_univ, card_univ, Fintype.card_fin]

/-- Kang–Kim–Liu Proposition 4.2: Densification preserves the Bukh–Conlon balancedness condition. -/
theorem isBalanced_densify (hbal : F.IsBalanced) : (F.densify).IsBalanced := by
  intro S
  rw [F.card_densify_edgeFinset, F.card_densify_incidentEdges S]
  have hS := hbal S
  calc #S * (#F.G.edgeFinset + a)
    _ = #S * #F.G.edgeFinset + #S * a := Nat.mul_add _ _ _
    _ ≤ a * #(F.incidentEdges S) + a * #S := by
      exact Nat.add_le_add hS (by rw [Nat.mul_comm])
    _ = a * (#(F.incidentEdges S) + #S) := (Nat.mul_add _ _ _).symm

end RootedBipartiteGraph

end Erdos571
