import Submission.FiniteBipartite
import Submission.Obstruction

/-!
# From finite cut obstructions to hereditary edge-deletion bounds

A binary coloring after deleting edges of a subgraph bounds `beta` for every
finite graph whose edges embed in that subgraph. Isolated vertices need not lie
in the subgraph: the coloring is extended arbitrarily at those vertices.
-/

namespace E74

open SimpleGraph

universe u v

/-- Pulling a post-deletion coloring back along an injective map bounds the
finite cut invariant by the number of deleted edges. Only endpoints of edges
need belong to the subgraph. -/
theorem beta_le_deleted_of_injective
    {V : Type u} {W : Type v} [Fintype W] {G : SimpleGraph V}
    (H : SimpleGraph W) (B : G.Subgraph) (f : W → V)
    (hf : Function.Injective f)
    (hmap : ∀ v w, H.Adj v w → B.Adj (f v) (f w))
    (E : Set (Sym2 V)) (hE : E.Finite)
    (hB : (B.deleteEdges E).coe.IsBipartite) : beta H ≤ E.ncard := by
  classical
  obtain ⟨C⟩ := hB
  let c : W → Fin 2 := fun w =>
    if hw : f w ∈ B.verts then C ⟨f w, hw⟩ else 0
  have hbad : Sym2.map f '' (↑(badEdges H c) : Set (Sym2 W)) ⊆ E := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ v w =>
      obtain ⟨hvw, hc⟩ := (mem_badEdges H c v w).mp he
      have ha := hmap v w hvw
      have hv := B.edge_vert ha
      have hw := B.edge_vert ha.symm
      change s(f v, f w) ∈ E
      by_contra hnot
      have hne : C ⟨f v, hv⟩ ≠ C ⟨f w, hw⟩ :=
        C.valid (show (B.deleteEdges E).coe.Adj ⟨f v, hv⟩ ⟨f w, hw⟩ from ⟨ha, hnot⟩)
      apply hne
      simpa only [c, dif_pos hv, dif_pos hw] using hc
  calc
    beta H ≤ (badEdges H c).card := beta_le H c
    _ = (Sym2.map f '' (↑(badEdges H c) : Set (Sym2 W))).ncard := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf), Set.ncard_coe_finset]
    _ ≤ E.ncard := Set.ncard_le_ncard hbad hE

/-- Compactness turns any uniform finite supported obstruction into a
hereditary edge-deletion criterion for three-colorability. -/
theorem colorable_of_deletion_bounds_of_obstruction
    (bound budget : ℕ → ℕ)
    (obstruction : ∀ {W : Type u} [Fintype W] (F : SimpleGraph W),
      ¬ F.Colorable 3 → ∃ (H : SimpleGraph W) (T : Finset W),
        H ≤ F ∧ (∀ v w, H.Adj v w → v ∈ T ∧ w ∈ T) ∧
        2 ≤ beta H ∧ T.card ≤ bound (beta H))
    (budget_lt : ∀ {n b : ℕ}, 2 ≤ b → n ≤ bound b → budget n < b)
    {V : Type u} (G : SimpleGraph V)
    (h : ∀ A : G.Subgraph, A.verts.Finite → ∃ E : Set (Sym2 V),
      E ⊆ A.edgeSet ∧ E.Finite ∧ (A.deleteEdges E).coe.IsBipartite ∧
        E.ncard ≤ budget A.verts.ncard) : G.Colorable 3 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  have hc : A.coe.Colorable 3 := by
    let := hA.fintype
    by_contra hnot
    obtain ⟨H, T, hHA, hsupp, hbeta, hT⟩ := obstruction A.coe hnot
    let B : G.Subgraph :=
      (⊤ : G.Subgraph).induce (Subtype.val '' (T : Set A.verts))
    have hBfinite : B.verts.Finite := T.finite_toSet.image Subtype.val
    have hBcard : B.verts.ncard = T.card := by
      change (Subtype.val '' (T : Set A.verts)).ncard = T.card
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    obtain ⟨E, _, hEfinite, hBip, hEbudget⟩ := h B hBfinite
    have hbetaE : beta H ≤ E.ncard := by
      apply beta_le_deleted_of_injective H B Subtype.val Subtype.val_injective
        (E := E) (hE := hEfinite) (hB := hBip)
      intro v w hvw
      obtain ⟨hv, hw⟩ := hsupp v w hvw
      exact ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩, A.adj_sub (hHA hvw)⟩
    rw [hBcard] at hEbudget
    have hlt := budget_lt hbeta hT
    exact (not_lt_of_ge (hbetaE.trans hEbudget)) hlt
  exact Classical.choice hc

/-- The finite-subgraph deletion condition for `counterbudget` forces a
three-coloring of the whole graph, including when its vertex type is infinite. -/
theorem colorable_of_deletion_bounds {V : Type u} (G : SimpleGraph V)
    (h : ∀ A : G.Subgraph, A.verts.Finite → ∃ E : Set (Sym2 V),
      E ⊆ A.edgeSet ∧ E.Finite ∧ (A.deleteEdges E).coe.IsBipartite ∧
        E.ncard ≤ counterbudget A.verts.ncard) : G.Colorable 3 := by
  exact colorable_of_deletion_bounds_of_obstruction weakKernelBound counterbudget
    (@finite_obstruction) (@counterbudget_lt) G h

end E74
