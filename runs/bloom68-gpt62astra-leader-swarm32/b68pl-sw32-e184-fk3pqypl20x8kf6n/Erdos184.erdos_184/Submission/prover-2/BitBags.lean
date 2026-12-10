import FormalConjecturesUtil

/-! A dyadic decomposition of the edges of a finite simple graph into bipartite layers. -/

open SimpleGraph
namespace Erdos184.BitBags

variable {V : Type*} {L : ℕ}

/-- Layer of the edges whose endpoints first differ in coordinate `i`. -/
def layer (G : SimpleGraph V) (c : V → Fin L → Fin 2) (i : Fin L) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x i ≠ c y i ∧ ∀ j < i, c x j = c y j
  symm := ⟨by rintro _ _ ⟨h₁,h₂,h₃⟩; exact ⟨h₁.symm,h₂.symm,fun _ h ↦ (h₃ _ h).symm⟩⟩
  loopless := ⟨by simp⟩

lemma layer_sub (G : SimpleGraph V) (c : V → Fin L → Fin 2) (i : Fin L) : layer G c i ≤ G :=
  fun _ _ h ↦ h.1

lemma layer_bipartite (G : SimpleGraph V) (c : V → Fin L → Fin 2) (i : Fin L) :
    (layer G c i).IsBipartite := by
  exact ⟨SimpleGraph.Coloring.mk (fun x ↦ c x i) (fun h ↦ h.2.1)⟩

lemma layer_disjoint (G : SimpleGraph V) (c : V → Fin L → Fin 2) :
    Pairwise (fun i j ↦ Disjoint (layer G c i).edgeSet (layer G c j).edgeSet) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ h h'
  change (layer G c i).Adj x y at h
  change (layer G c j).Adj x y at h'
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.2.1 (h'.2.2 i hlt)
  · exact h'.2.1 (h.2.2 j hgt)

lemma layer_union (G : SimpleGraph V) (c : V ↪ (Fin L → Fin 2)) :
    (⋃ i, (layer G c i).edgeSet) = G.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with | _ x y =>
    simp only [Set.mem_iUnion, mem_edgeSet]
    constructor
    · rintro ⟨i,hi⟩; exact layer_sub G c i hi
    · intro hxy
      let T := Finset.univ.filter (fun i ↦ c x i ≠ c y i)
      have hT : T.Nonempty := by
        have hne : c x ≠ c y := c.injective.ne hxy.ne
        have ⟨i,hi⟩ := not_forall.mp (fun h ↦ hne (funext h))
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      let j := T.min' hT
      refine ⟨j,hxy,(Finset.mem_filter.mp (T.min'_mem hT)).2,?_⟩
      intro i hi
      by_contra! hne
      exact (T.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)).not_gt hi

/-- Color order bound without edge counts or graph degree assumptions. -/
theorem exists_layers [Fintype V] (G : SimpleGraph V) {L : ℕ} (hL : Fintype.card V ≤ 2^L) :
    ∃ Q : Fin L → SimpleGraph V, (∀ i, Q i ≤ G ∧ (Q i).IsBipartite) ∧
      Pairwise (fun i j ↦ Disjoint (Q i).edgeSet (Q j).edgeSet) ∧
      (⋃ i, (Q i).edgeSet) = G.edgeSet := by
  classical
  obtain ⟨c : V ↪ (Fin L → Fin 2)⟩ := Function.Embedding.nonempty_of_card_le (α:=V) (β:=Fin L → Fin 2) (by simpa using hL)
  exact ⟨layer G c,fun _ ↦ ⟨layer_sub ..,layer_bipartite ..⟩,layer_disjoint G c,layer_union G c⟩

theorem exists_log2_layers [Fintype V] (G : SimpleGraph V) :
    ∃ Q : Fin ((Fintype.card V).log2 + 1) → SimpleGraph V, (∀ i, Q i ≤ G ∧ (Q i).IsBipartite) ∧
      Pairwise (fun i j ↦ Disjoint (Q i).edgeSet (Q j).edgeSet) ∧
      (⋃ i, (Q i).edgeSet) = G.edgeSet := by
  apply exists_layers
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

end Erdos184.BitBags
