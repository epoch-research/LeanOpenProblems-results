import FormalConjecturesUtil

/-! # Edges touching a vertex set and the cost of retiring it -/

namespace Erdos184Aux

variable {V : Type*}

/-- The spanning subgraph of `H` consisting of its edges incident to `A`. -/
def touching (H : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (x ∈ A ∨ y ∈ A)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := H.irrefl h.1

instance touchingDecidableAdj [DecidableEq V] (H : SimpleGraph V) (A : Finset V)
    [DecidableRel H.Adj] : DecidableRel (touching H A).Adj :=
  inferInstanceAs (DecidableRel fun x y => H.Adj x y ∧ (x ∈ A ∨ y ∈ A))

@[simp] theorem touching_adj (H : SimpleGraph V) (A : Finset V) (x y : V) :
    (touching H A).Adj x y ↔ H.Adj x y ∧ (x ∈ A ∨ y ∈ A) := Iff.rfl

theorem touching_le (H : SimpleGraph V) (A : Finset V) : touching H A ≤ H :=
  fun _ _ h => h.1

theorem touching_support_subset (H : SimpleGraph V) (A U : Finset V) (hAU : A ⊆ U)
    (hN : ∀ v ∈ A, ∀ u, H.Adj v u → u ∈ U) : (touching H A).support ⊆ (U : Set V) := by
  rintro x ⟨y, hxy, hx | hy⟩
  · exact hAU hx
  · exact hN y hy x hxy.symm

/-- When `A` is independent in `H`, every touching edge crosses from `A` to its complement. -/
theorem touching_isBipartite (H : SimpleGraph V) (A : Finset V)
    (hno : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) : (touching H A).IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite (s := (A : Set V)) (t := (A : Set V)ᶜ)
  refine ⟨disjoint_compl_right, ?_⟩
  rintro x y ⟨hxy, hx | hy⟩
  · exact Or.inl ⟨hx, fun hy => hno x hx y hy hxy⟩
  · exact Or.inr ⟨fun hx => hno x hx y hy hxy, hy⟩

/-- The number of non-isolated vertices. -/
noncomputable def alive (G : SimpleGraph V) : ℕ := G.support.ncard

/-- A subgraph with fewer non-isolated vertices is a strict subgraph, hence has fewer edges. -/
theorem edgeFinset_card_lt_of_alive_lt {H G : SimpleGraph V} [Fintype H.edgeSet]
    [Fintype G.edgeSet] (h : H ≤ G) (ha : alive H < alive G) :
    H.edgeFinset.card < G.edgeFinset.card :=
  Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono
    (lt_of_le_of_ne h (ne_of_apply_ne alive ha.ne)))

variable [Fintype V]

theorem alive_mono {G H : SimpleGraph V} (h : H ≤ G) : alive H ≤ alive G :=
  Set.ncard_le_ncard (SimpleGraph.support_mono h)

theorem alive_le_card (G : SimpleGraph V) : alive G ≤ Fintype.card V := by
  simpa only [alive, Nat.card_eq_fintype_card] using G.support.ncard_le_card

/-- After deleting all `H`-edges incident to `A`, the surviving support is in
`G.support ∖ A`. Thus each vertex of `A` active in `G` can be counted separately. -/
theorem alive_retire {H G : SimpleGraph V} (h : H ≤ G) (A : Finset V)
    (hA : ∀ v ∈ A, ∃ y, G.Adj v y) : alive (H \ touching H A) + A.card ≤ alive G := by
  have hAS : (A : Set V) ⊆ G.support := fun v hv => G.mem_support.mpr (hA v hv)
  have hs : (H \ touching H A).support ⊆ G.support \ (A : Set V) := by
    rintro v ⟨w, hvw, hn⟩
    exact ⟨⟨w, h hvw⟩, fun hv => hn ⟨hvw, Or.inl hv⟩⟩
  calc
    alive (H \ touching H A) + A.card ≤ (G.support \ (A : Set V)).ncard + A.card :=
      Nat.add_le_add_right (Set.ncard_le_ncard hs) _
    _ = alive G := by
      simpa only [alive, Set.ncard_coe_finset] using Set.ncard_sdiff_add_ncard_of_subset hAS

/-- Retiring a nonempty set of vertices active in `G` strictly decreases the edge count,
with any chosen finite enumerations of the two edge sets. -/
theorem edgeFinset_card_retire_lt {H G : SimpleGraph V} (h : H ≤ G) (A : Finset V)
    [Fintype (H \ touching H A).edgeSet] [Fintype G.edgeSet]
    (hA : ∀ v ∈ A, ∃ y, G.Adj v y) (hAn : A.Nonempty) :
    (H \ touching H A).edgeFinset.card < G.edgeFinset.card := by
  apply edgeFinset_card_lt_of_alive_lt (sdiff_le.trans h)
  exact (Nat.lt_add_of_pos_right (Finset.card_pos.mpr hAn)).trans_le (alive_retire h A hA)

end Erdos184Aux
