import Submission.Parts

/-!
# Local gluing for vertex retirement

A graph `Q` on an embedded carrier may use donor edges outside the vertices being
retired. We charge all of `Q` once, then charge the still-uncovered incident edges
as a bipartite graph supported in `T`. The residual graph omits both sets of edges.
-/

namespace Erdos184.Retirement

open SimpleGraph Packing
open scoped Classical

universe u

variable {V : Type u} [Fintype V]

/-- Retire `A.map e` using a local graph `Q` that covers every edge internal to `A`.
With `hB : BipartitePBound 2` the extra charge is `2 * T.card`, regardless of the
size of the ambient vertex type. The witness `H` deletes donor edges even when both
of their endpoints survive. -/
theorem exists_peel_of_local_cover {W : Type u} [Finite W] {C : ℝ}
    (hB : BipartitePBound.{u} C) (G : SimpleGraph V) (T : Finset V)
    (e : W ↪ V) (he : ∀ w, e w ∈ T) (A : Finset W) (Q : SimpleGraph W)
    (hQ : Q ≤ G.comap e) (hcov : ((G.comap e).induce (A : Set W)).spanningCoe ≤ Q)
    (hN : ∀ w ∈ A, ∀ v, G.Adj (e w) v → v ∈ T) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (P G : ℝ) ≤ (P Q : ℝ) + C * T.card + (P (H.induce ((A.map e : Set V)ᶜ)) : ℝ) := by
  let := Fintype.ofFinite W
  let S : Set V := A.map e
  let M := Q.map e
  let B := Packing.star G S \ M
  have hMG : M ≤ G := (map_le_iff_le_comap e Q G).mpr hQ
  have hinternal {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) : M.Adj x y := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact map_adj_apply.mpr (hcov (spanningCoe_induce_adj.mpr ⟨hxy, ha, hb⟩))
  have hbip : B.IsBipartite := by
    apply IsBipartiteWith.isBipartite (s := S) (t := Sᶜ)
    refine ⟨disjoint_compl_right, ?_⟩
    intro x y h
    obtain ⟨hstar, hnot⟩ := h
    obtain ⟨hxy, hx | hy⟩ := star_adj.mp hstar
    · exact Or.inl ⟨hx, fun hy ↦ hnot (hinternal hx hy hxy)⟩
    · exact Or.inr ⟨fun hx ↦ hnot (hinternal hx hy hxy), hy⟩
  have hsupp : (Packing.star G S).support ⊆ (T : Set V) := by
    apply support_star_subset
    · intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact he w
    · intro x y hx hxy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
      exact hN w hw y hxy
  have hBstar : B ≤ Packing.star G S := sdiff_le
  have hcost : (P B : ℝ) ≤ C * T.card := by
    simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using
      P_bipartite_le_of_support_subset hB B hbip T ((support_mono hBstar).trans hsupp)
  have hdonor : M ⊔ B ≤ G := sup_le hMG (hBstar.trans sdiff_le)
  let H := G \ (M ⊔ B)
  have hparts : P (M ⊔ B) ≤ P Q + P B :=
    (P_sup_le (show Disjoint M B from disjoint_sdiff_self_right)).trans
      (Nat.add_le_add_right (P_map_le e Q) _)
  have hglue : P G ≤ P Q + P B + P (H.induce Sᶜ) :=
    (P_le_add_induce_sdiff S hdonor le_sup_sdiff).trans (Nat.add_le_add_right hparts _)
  refine ⟨H, sdiff_le, ?_⟩
  calc
    (P G : ℝ) ≤ (P Q : ℝ) + (P B : ℝ) + (P (H.induce Sᶜ) : ℝ) := by exact_mod_cast hglue
    _ ≤ _ := add_le_add (add_le_add le_rfl hcost) le_rfl

/-- If `S` and all its neighbors lie in `T`, the entire star of `S` can instead be
paid for by single edges. No bipartite estimate or donor graph is needed. -/
theorem P_le_card_sq_add_induce_compl (G : SimpleGraph V) (S T : Finset V)
    (hST : S ⊆ T) (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ T) :
    P G ≤ T.card ^ 2 + P (G.induce ((S : Set V)ᶜ)) := by
  have hsupp : (Packing.star G (S : Set V)).support ⊆ (T : Set V) :=
    support_star_subset hST (fun {x y} hx hxy ↦ hN x hx y hxy)
  apply (P_le_star_induce_add_induce_compl G S T hsupp).trans
  apply Nat.add_le_add_right
  simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using
    (P_le_card_choose_two ((Packing.star G S).induce (T : Set V))).trans (Nat.choose_le_pow _ _)

end Erdos184.Retirement
