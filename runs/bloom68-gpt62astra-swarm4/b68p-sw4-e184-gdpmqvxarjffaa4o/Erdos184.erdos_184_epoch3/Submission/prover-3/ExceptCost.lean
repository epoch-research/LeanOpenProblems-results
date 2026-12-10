import Submission.Cost

/-!
# Decomposition cost of exceptional edges

After paying for a spanning subgraph, split the residual edges at an exceptional vertex set:
crossing edges form a bipartite graph, internal edges use only that set, and each remaining
edge can be charged to a listed ordered pair.
-/

open SimpleGraph

namespace Erdos184

universe u

variable {V : Type u} [Fintype V]

/-- Forgetting the order of a list of endpoint pairs can only decrease its cardinality. -/
private theorem cost_le_of_ordered_pairs (H : SimpleGraph V) (E : Finset (V × V))
    (hE : ∀ x y, H.Adj x y → (x, y) ∈ E) : cost H ≤ E.card := by
  classical
  let q : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hsub : H.edgeFinset ⊆ E.image q := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hxy := (H.mem_edgeSet).mp (mem_edgeFinset.mp he)
      exact Finset.mem_image.mpr ⟨(x, y), hE x y hxy, rfl⟩
  exact (cost_le_edgeCard H).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

open scoped Classical in
/-- Charge edges outside `A` to the cut of `Z`, the graph supported on `Z`, or `E`. -/
theorem cost_exc_edges {b : ℕ} (hb : BipartiteBound.{u} b) {G A : SimpleGraph V}
    (hA : A ≤ G) (Z : Finset V) (E : Finset (V × V))
    (hx : ∀ x y, G.Adj x y → ¬A.Adj x y → x ∈ Z ∨ y ∈ Z ∨ (x, y) ∈ E) :
    cost G ≤ cost A + b * Fintype.card V + b * Z.card * (Nat.log 2 Z.card + 1) + E.card := by
  let R := G \ A
  let B := R.between (Z : Set V) (Z : Set V)ᶜ
  let T := R \ B
  let I := T.between (Z : Set V) (Z : Set V)
  have hB : cost B ≤ b * Fintype.card V := hb B (between_isBipartite disjoint_compl_right)
  have hI : cost I ≤ b * Z.card * (Nat.log 2 Z.card + 1) := by
    apply cost_le_log_on_support hb I Z
    rintro x ⟨y, hxy⟩
    exact hxy.2.elim And.left And.left
  have hE : cost (T \ I) ≤ E.card := by
    apply cost_le_of_ordered_pairs
    intro x y hxy
    have hcases := hx x y hxy.1.1.1 hxy.1.1.2
    simp only [I, T, B, sdiff_adj, between_adj, or_self, Set.mem_compl_iff, Finset.mem_coe] at hxy
    tauto
  have h₀ : cost G ≤ cost A + cost R := cost_le_add_sdiff hA
  have h₁ : cost R ≤ cost B + cost T := cost_le_add_sdiff (show B ≤ R from between_le)
  have h₂ : cost T ≤ cost I + cost (T \ I) := cost_le_add_sdiff (show I ≤ T from between_le)
  omega

open scoped Classical in
/-- Retain the induced graph on `W` and charge for removing all other vertices. -/
theorem cost_remove_vertices {b : ℕ} (hb : BipartiteBound.{u} b) (G : SimpleGraph V)
    (W : Finset V) :
    cost G ≤ cost (G.induce (W : Set V)) + b * Fintype.card V +
      b * (Finset.univ \ W).card * (Nat.log 2 (Finset.univ \ W).card + 1) := by
  have h := cost_exc_edges hb (G.spanningCoe_induce_le (W : Set V)) (Finset.univ \ W) ∅ (by
    intro x y hxy hn
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, or_false]
    by_contra! hw
    exact hn ⟨hxy.ne, ⟨x, hw.1⟩, ⟨y, hw.2⟩, hxy, rfl, rfl⟩)
  simp only [Finset.card_empty, Nat.add_zero] at h
  have hmap := cost_map_le (.subtype _) (G.induce (W : Set V))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right hmap _) _)

end Erdos184
