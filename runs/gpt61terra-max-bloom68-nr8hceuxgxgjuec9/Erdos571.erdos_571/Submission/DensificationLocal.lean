import Submission.DensificationGraph
import Submission.DensificationRectangular

/-!
# The forbidden graph inside two adjacent neighborhoods

If `F` is connected, the image of a copy of `F` in a bipartite graph has a
single, globally consistent orientation.  Thus an `F`-copy inside the two
neighborhoods of an edge extends to an `F(1)`-copy, provided the endpoints
of that edge were removed before finding the copy.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571Densification

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) (c : W → Bool)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The local old-vertex set for an edge `u-v`: the two endpoints themselves
are excluded, so a copy inside this set can be extended injectively. -/
noncomputable def patch (u v : V) : Finset V :=
  (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u

/-- A connected original copy in the local patch extends to the *exact*
universal-pair densification.  This is ordinary non-induced containment. -/
theorem densification_contained_of_patch_copy
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (d : V → Bool) (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≠ d y)
    {u v : V} (huv : G.Adj u v) (f : F.Copy (G.induce (patch G u v : Set V))) :
    (graph F c 1).IsContained G := by
  classical
  let g : W → V := fun w => (f w).val
  have g_inj : Function.Injective g := by
    intro a b hab
    apply f.injective
    exact Subtype.ext hab
  have g_adj {a b : W} (hab : F.Adj a b) : G.Adj (g a) (g b) :=
    f.toHom.map_adj hab
  have g_ne_u (w : W) : g w ≠ u := by
    have hw : g w ∈ patch G u v := (f w).property
    simp only [patch, Finset.mem_union, Finset.mem_erase, G.mem_neighborFinset] at hw
    rcases hw with hw | hw
    · exact hw.2.ne.symm
    · exact hw.1
  have g_ne_v (w : W) : g w ≠ v := by
    have hw : g w ∈ patch G u v := (f w).property
    simp only [patch, Finset.mem_union, Finset.mem_erase, G.mem_neighborFinset] at hw
    rcases hw with hw | hw
    · exact hw.1
    · exact hw.2.ne.symm
  have g_near (w : W) : G.Adj u (g w) ∨ G.Adj v (g w) := by
    have hw : g w ∈ patch G u v := (f w).property
    simp only [patch, Finset.mem_union, Finset.mem_erase, G.mem_neighborFinset] at hw
    exact hw.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hgc : ∀ ⦃x y⦄, F.Adj x y → d (g x) ≠ d (g y) := by
    intro x y hxy
    exact hd (g_adj hxy)
  obtain ⟨σ, hσ⟩ := connected_coloring_equiv F hconn c (d ∘ g) hc hgc
  change ∀ w, d (g w) = σ (c w) at hσ
  have hduv : d u ≠ d v := hd huv
  let root : Bool → V := fun b => if σ b = d u then u else v
  have root_cases (b : Bool) : root b = u ∨ root b = v := by
    dsimp [root]
    split_ifs <;> simp
  have root_side (b : Bool) : d (root b) = σ b := by
    dsimp [root]
    split_ifs with h
    · exact h.symm
    · cases hb : σ b <;> cases hu : d u <;> cases hv : d v <;> simp_all
  have root_inj : Function.Injective root := by
    intro b b' heq
    apply σ.injective
    calc
      σ b = d (root b) := (root_side b).symm
      _ = d (root b') := congrArg d heq
      _ = σ b' := root_side b'
  have root_edge (b b' : Bool) (hb : b ≠ b') : G.Adj (root b) (root b') := by
    rcases root_cases b with hbu | hbv <;>
      rcases root_cases b' with hbu' | hbv'
    · have hbb' : b = b' := root_inj (hbu.trans hbu'.symm)
      exact (hb hbb').elim
    · simpa [hbu, hbv'] using huv
    · simpa [hbv, hbu'] using huv.symm
    · have hbb' : b = b' := root_inj (hbv.trans hbv'.symm)
      exact (hb hbb').elim
  have root_adj_old (b : Bool) (w : W) (hbc : b ≠ c w) : G.Adj (root b) (g w) := by
    have hdifferent : d (root b) ≠ d (g w) := by
      rw [root_side, hσ]
      exact fun h => hbc (σ.injective h)
    rcases root_cases b with hr | hr
    · rw [hr] at hdifferent ⊢
      rcases g_near w with h | h
      · exact h
      · have hcol := hd h
        cases hu : d u <;> cases hv : d v <;> cases hw : d (g w) <;> simp_all
    · rw [hr] at hdifferent ⊢
      rcases g_near w with h | h
      · have hcol := hd h
        cases hu : d u <;> cases hv : d v <;> cases hw : d (g w) <;> simp_all
      · exact h
  let j : Vertex W 1 → V := Sum.elim g (fun z => root z.1)
  have hj : Function.Injective j := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have h : g x = g y := hxy
        exact congrArg Sum.inl (g_inj h)
      | inr y =>
        have h : g x = root y.1 := hxy
        rcases root_cases y.1 with hu | hv
        · exact (g_ne_u x (h.trans hu)).elim
        · exact (g_ne_v x (h.trans hv)).elim
    | inr x =>
      cases y with
      | inl y =>
        have h : g y = root x.1 := hxy.symm
        rcases root_cases x.1 with hu | hv
        · exact (g_ne_u y (h.trans hu)).elim
        · exact (g_ne_v y (h.trans hv)).elim
      | inr y =>
        have h : root x.1 = root y.1 := hxy
        have hb : x.1 = y.1 := root_inj h
        have hi : x.2 = y.2 := Subsingleton.elim _ _
        cases x; cases y
        simp_all
  refine ⟨⟨⟨j, ?_⟩, hj⟩⟩
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y => exact g_adj hxy
    | inr y => exact (root_adj_old y.1 x hxy.symm).symm
  | inr x =>
    cases y with
    | inl y => exact root_adj_old x.1 y hxy
    | inr y => exact root_edge x.1 y.1 hxy

/-- Consequently the entire induced local patch is `F`-free when the host is
`F(1)`-free. -/
theorem patch_free (hconn : F.Connected)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (hbip : G.IsBipartite)
    (hfree : (graph F c 1).Free G) {u v : V} (huv : G.Adj u v) :
    F.Free (G.induce (patch G u v : Set V)) := by
  obtain ⟨d, hd⟩ := exists_bool_coloring G hbip
  intro hf
  obtain ⟨f⟩ := hf
  exact hfree (densification_contained_of_patch_copy F c G hconn hc d hd huv f)

end E571Densification

namespace E571Densification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbor sets of adjacent vertices in a bipartite graph are disjoint. -/
theorem neighbors_disjoint_of_bipartite (hbip : G.IsBipartite) {u v : V}
    (huv : G.Adj u v) : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  obtain ⟨d, hd⟩ := exists_bool_coloring G hbip
  apply Finset.disjoint_left.mpr
  intro w huw hvw
  have hduv := hd huv
  have hduw := hd ((G.mem_neighborFinset u w).mp huw)
  have hdvw := hd ((G.mem_neighborFinset v w).mp hvw)
  cases hu : d u <;> cases hv : d v <;> cases hw : d w <;> simp_all

/-- On disjoint sides, every oriented interedge represents a different edge
of the graph induced on their union. -/
theorem interedges_le_edges_induce (A B : Finset V) (hdisj : Disjoint A B) :
    #(G.interedges A B) ≤ #((G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset) := by
  classical
  let S := A ∪ B
  have hcard : #(G.edgeFinset ∩ S.sym2) = #((G.induce (S : Set V)).edgeFinset) := by
    have hh := SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) S
    rw [SimpleGraph.filter_edgeFinset_toFinset_subset] at hh
    exact hh
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q : V × V => s(q.1,q.2))
  · intro q hq
    obtain ⟨hqA, hqB, hadj⟩ := G.mem_interedges_iff.mp hq
    apply Finset.mem_inter.mpr
    refine ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), ?_⟩
    exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_union_left _ hqA, Finset.mem_union_right _ hqB⟩
  · intro x hx y hy heq
    obtain ⟨hxA, hxB, _⟩ := G.mem_interedges_iff.mp hx
    obtain ⟨hyA, hyB, _⟩ := G.mem_interedges_iff.mp hy
    rcases Sym2.eq_iff.mp heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · have hxB' : x.1 ∈ B := h₁ ▸ hyB
      exact (Finset.disjoint_left.mp hdisj hxA hxB').elim

/-- Deleting the two endpoints from a neighborhood rectangle loses at most
`deg(u)+deg(v)` oriented pairs. -/
theorem localEdges_le_patch_add (u v : V) :
    E571DensificationCounting.localEdges G u v ≤
      #(G.interedges ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u)) +
        G.degree u + G.degree v := by
  classical
  let U := G.neighborFinset u
  let V' := G.neighborFinset v
  let good := G.interedges (U.erase v) (V'.erase u)
  let row := ({v} : Finset V) ×ˢ V'
  let col := U ×ˢ ({u} : Finset V)
  have hsub : G.interedges U V' ⊆ good ∪ row ∪ col := by
    intro q hq
    obtain ⟨qx, qy, hqg⟩ := G.mem_interedges_iff.mp hq
    by_cases hx : q.1 = v
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_product.mpr ⟨by simp [hx], qy⟩
    · by_cases hy : q.2 = u
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_product.mpr ⟨qx, by simp [hy]⟩
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        left
        exact G.mem_interedges_iff.mpr ⟨Finset.mem_erase.mpr ⟨hx, qx⟩,
          Finset.mem_erase.mpr ⟨hy, qy⟩, hqg⟩
  have hr : row.card = G.degree v := by simp [row, V', G.card_neighborFinset_eq_degree]
  have hc : col.card = G.degree u := by simp [col, U, G.card_neighborFinset_eq_degree]
  calc
    E571DensificationCounting.localEdges G u v = #(G.interedges U V') := rfl
    _ ≤ #(good ∪ row ∪ col) := Finset.card_le_card hsub
    _ ≤ #(good ∪ row) + #col := Finset.card_union_le _ _
    _ ≤ (#good + #row) + #col := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by rw [hr, hc]; simp only [good, U, V']; omega

end E571Densification
