import FormalConjecturesUtil

/-!
# Rooted Bipartite Graphs, Rooted Blowups, Balancedness, and Densification

This file defines rooted bipartite graphs on `Fin r ⊕ Fin a` (with `r` root vertices and `a`
non-root vertices), their rooted `p`-blowups on `Fin r ⊕ (Fin p × Fin a)`, the Bukh–Conlon
balancedness condition in integer form, and the Kang–Kim–Liu densification operation `densify`.
-/

open SimpleGraph Finset

namespace Erdos571

/-- A rooted bipartite graph with `r` root vertices (`Sum.inl i`) and `a` non-root vertices
(`Sum.inr u`), equipped with a proper 2-coloring `color : Fin r ⊕ Fin a → Bool` and having no
edges between root vertices. -/
structure RootedBipartiteGraph (r a : ℕ) where
  G : SimpleGraph (Fin r ⊕ Fin a)
  decAdj : DecidableRel G.Adj := by infer_instance
  color : Fin r ⊕ Fin a → Bool
  valid_color : ∀ {x y : Fin r ⊕ Fin a}, G.Adj x y → color x ≠ color y
  root_indep : ∀ (i j : Fin r), ¬ G.Adj (Sum.inl i) (Sum.inl j)

attribute [instance] RootedBipartiteGraph.decAdj

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Every rooted bipartite graph is bipartite (`Colorable 2`). -/
lemma isBipartite : F.G.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if F.color v then (1 : Fin 2) else 0) ?_⟩
  intro x y hadj
  have hne := F.valid_color hadj
  cases hcx : F.color x <;> cases hcy : F.color y <;> simp_all

/-- The set of edges of `F.G` incident to at least one non-root vertex in `S ⊆ Fin a`. -/
def incidentEdges (S : Finset (Fin a)) : Finset (Sym2 (Fin r ⊕ Fin a)) :=
  F.G.edgeFinset.filter (fun e => ∃ u ∈ S, Sum.inr u ∈ e)

/-- Since the root set is independent, every edge of `F.G` is incident to `univ : Finset (Fin a)`. -/
lemma incidentEdges_univ : F.incidentEdges univ = F.G.edgeFinset := by
  ext e
  simp only [incidentEdges, mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  intro he
  rcases e with ⟨x, y⟩
  rw [mem_edgeFinset] at he
  cases x with
  | inl i =>
    cases y with
    | inl j => exact False.elim (F.root_indep i j he)
    | inr u => exact ⟨u, Sym2.mem_mk_right _ _⟩
  | inr u => exact ⟨u, Sym2.mem_mk_left _ _⟩

lemma card_incidentEdges_univ : #(F.incidentEdges univ) = #F.G.edgeFinset := by
  rw [F.incidentEdges_univ]

/-- A rooted bipartite graph `F` is balanced if for every subset `S` of non-root vertices,
`#S * #F.G.edgeFinset ≤ a * #(F.incidentEdges S)`, i.e., `e_F(S) / |S| ≥ e(F) / a`. -/
def IsBalanced : Prop :=
  ∀ S : Finset (Fin a), #S * #F.G.edgeFinset ≤ a * #(F.incidentEdges S)

/-- The rooted `p`-blowup of `F`, taking `p` copies of `Fin a` while keeping `Fin r` shared. -/
def blowup (p : ℕ) : SimpleGraph (Fin r ⊕ (Fin p × Fin a)) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl i, Sum.inr (_, v) => F.G.Adj (Sum.inl i) (Sum.inr v)
    | Sum.inr (_, u), Sum.inl j => F.G.Adj (Sum.inr u) (Sum.inl j)
    | Sum.inr (k₁, u), Sum.inr (k₂, v) => k₁ = k₂ ∧ F.G.Adj (Sum.inr u) (Sum.inr v)
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact F.G.symm.symm _ _ h
    · exact F.G.symm.symm _ _ h
    · exact ⟨h.1.symm, F.G.symm.symm _ _ h.2⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl i => exact h
    | inr ku => exact F.G.loopless.irrefl _ h.2⟩

instance (p : ℕ) : DecidableRel (F.blowup p).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [blowup] <;> infer_instance

/-- The rooted `p`-blowup of a rooted bipartite graph is bipartite. -/
lemma blowup_isBipartite (p : ℕ) : (F.blowup p).IsBipartite := by
  let c : Fin r ⊕ (Fin p × Fin a) → Bool :=
    Sum.elim (fun i => F.color (Sum.inl i)) (fun ku => F.color (Sum.inr ku.2))
  refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) ?_⟩
  intro x y hadj
  have hne : c x ≠ c y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim hadj
      | inr kv => exact F.valid_color hadj
    | inr ku =>
      cases y with
      | inl j => exact F.valid_color hadj
      | inr kv => exact F.valid_color hadj.2
  cases hcx : c x <;> cases hcy : c y <;> simp_all

/-- Transporting `F.blowup p` along `Fintype.equivFin` gives a bipartite graph on `Fin (r + p * a)`. -/
noncomputable def blowupFin (p : ℕ) : SimpleGraph (Fin (r + p * a)) :=
  have hcard : Fintype.card (Fin r ⊕ (Fin p × Fin a)) = r + p * a := by
    simp [Fintype.card_sum, Fintype.card_prod]
  (F.blowup p).map (Fintype.equivFinOfCardEq hcard).toEmbedding

lemma blowupFin_iso (p : ℕ) : Nonempty ((F.blowup p) ≃g (F.blowupFin p)) := by
  have hcard : Fintype.card (Fin r ⊕ (Fin p × Fin a)) = r + p * a := by
    simp [Fintype.card_sum, Fintype.card_prod]
  exact ⟨SimpleGraph.Iso.map (Fintype.equivFinOfCardEq hcard) (F.blowup p)⟩

lemma blowupFin_isBipartite (p : ℕ) : (F.blowupFin p).IsBipartite := by
  rcases F.blowupFin_iso p with ⟨iso⟩
  rcases F.blowup_isBipartite p with ⟨col⟩
  exact ⟨col.comp iso.symm.toHom⟩

end RootedBipartiteGraph

end Erdos571
