import FormalConjecturesUtil
import Submission.Radius

/-!
# Finite-subgraph budgets and injective graph homomorphisms

These bridges are independent of the problem specification. The budget is stated
explicitly in terms of edge-deletion sets, so the specification can use this module
without an import cycle. In particular, graph homomorphisms below need only be
injective, not induced embeddings.
-/

namespace Erdos74ProfileBridge

open SimpleGraph

universe u v

/-- A coloring of an edge-deleted image subgraph pulls back along any graph
homomorphism. No injectivity assumption is needed for this coloring step. -/
theorem colorable_deleteEdges_preimage {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : H →g G)
    (E : Set (Sym2 V)) {c : ℕ}
    (hcol : (((⊤ : H.Subgraph).map φ).deleteEdges E).coe.Colorable c) :
    (H.deleteEdges (Sym2.map φ ⁻¹' E)).Colorable c := by
  let ψ : H.deleteEdges (Sym2.map φ ⁻¹' E) →g
      (((⊤ : H.Subgraph).map φ).deleteEdges E).coe :=
    { toFun := fun x => ⟨φ x, ⟨x, Set.mem_univ x, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj] at hxy
        exact ⟨⟨x, y, hxy.1, rfl, rfl⟩, hxy.2⟩ }
  exact hcol.of_hom ψ

/-- Pulling back a deletion set from an injective homomorphism's image preserves
its cardinality. The resulting finite set consists of actual edges of the source.
The statement allows any number of colors. -/
theorem exists_finset_deletion_of_image {V : Type u} {W : Type v} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : H →g G)
    (hφ : Function.Injective φ) {E : Set (Sym2 V)}
    (hE : E ⊆ ((⊤ : H.Subgraph).map φ).edgeSet) {c : ℕ}
    (hcol : (((⊤ : H.Subgraph).map φ).deleteEdges E).coe.Colorable c) :
    ∃ D : Finset (Sym2 W), (D : Set (Sym2 W)) ⊆ H.edgeSet ∧
      D.card = E.ncard ∧ (H.deleteEdges D).Colorable c := by
  classical
  let S : Set (Sym2 W) := Sym2.map φ ⁻¹' E
  let D : Finset (Sym2 W) := S.toFinite.toFinset
  have hD : (D : Set (Sym2 W)) = S := S.toFinite.coe_toFinset
  have hErange : E ⊆ Set.range (Sym2.map φ) := by
    rw [Subgraph.edgeSet_map] at hE
    exact hE.trans (Set.image_subset_range _ _)
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [hD]
    intro e he
    have hmem := hE he
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top] at hmem
    obtain ⟨e', he', heq⟩ := hmem
    exact Sym2.map.injective hφ heq ▸ he'
  · calc
      D.card = S.ncard := by rw [← hD, Set.ncard_coe_finset]
      _ = E.ncard := Set.ncard_preimage_of_injective_subset_range
        (Sym2.map.injective hφ) hErange
  · rw [hD]
    exact colorable_deleteEdges_preimage φ E hcol

/-- An explicit deletion budget on every finite subgraph of an arbitrary ambient
graph transports to every finite graph with an injective homomorphism into it.
Neither the ambient vertex type nor its edge set is assumed finite. -/
theorem exists_bounded_deletion_of_injective_hom {V : Type u} {W : Type v}
    [Fintype W] {G : SimpleGraph V} (f : ℕ → ℕ)
    (hbudget : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.Colorable 2 ∧ E.ncard ≤ f A.verts.ncard)
    (H : SimpleGraph W) (φ : H →g G) (hφ : Function.Injective φ) :
    ∃ D : Finset (Sym2 W), D.card ≤ f (Fintype.card W) ∧
      (H.deleteEdges D).Colorable 2 := by
  have hfin : ((⊤ : H.Subgraph).map φ).verts.Finite := by
    simpa only [Subgraph.map_verts, Subgraph.verts_top] using Set.finite_univ.image φ
  have hcard : ((⊤ : H.Subgraph).map φ).verts.ncard = Fintype.card W := by
    simpa only [Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
      Nat.card_eq_fintype_card] using Set.ncard_range_of_injective hφ
  obtain ⟨E, hE, hcol, hbound⟩ := hbudget ((⊤ : H.Subgraph).map φ) hfin
  obtain ⟨D, _, hDcard, hDcol⟩ := exists_finset_deletion_of_image φ hφ hE hcol
  refine ⟨D, ?_, hDcol⟩
  calc
    D.card = E.ncard := hDcard
    _ ≤ f (Fintype.card W) := by simpa only [hcard] using hbound

/-- The finite-subgraph homomorphism compactness theorem, specialized to
colorings. The ambient graph and its vertex type may be infinite. -/
theorem colorable_of_finite_subgraph_colorable {V : Type u}
    {G : SimpleGraph V} {c : ℕ}
    (h : ∀ A : G.Subgraph, A.verts.Finite → A.coe.Colorable c) :
    G.Colorable c :=
  SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (fun A hA => (h A hA).some)

/-- Failure of finite colorability already occurs on a finite subgraph. -/
theorem exists_finite_subgraph_not_colorable {V : Type u}
    {G : SimpleGraph V} {c : ℕ} (hG : ¬ G.Colorable c) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ ¬ A.coe.Colorable c := by
  by_contra! h
  exact hG (colorable_of_finite_subgraph_colorable h)

/-- A convenient compactness interface using arbitrary finite graphs and
injective homomorphisms instead of ambient subgraph objects. It suffices to test
finite vertex types in the same universe as the ambient graph. -/
theorem colorable_of_finite_injective_hom_colorable {V : Type u}
    {G : SimpleGraph V} {c : ℕ}
    (h : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (φ : H →g G),
      Function.Injective φ → H.Colorable c) :
    G.Colorable c := by
  apply colorable_of_finite_subgraph_colorable
  intro A hA
  let : Fintype A.verts := hA.fintype
  exact h A.coe A.hom Subgraph.hom_injective

/-- A generic finite-obstruction argument followed by compactness.

Assume every finite graph that is not `c`-colorable contains, via an injective
homomorphism, a finite `t`-edge-robust graph on at most `B t` vertices, for some
positive `t`. A deletion budget `f` strictly below `t` at all such sizes then
forces the ambient graph to be `c`-colorable. In particular one may take `c = 3`.
The finite obstruction statement is a hypothesis, not an asserted bound.

The witness type may live in a different universe from the ambient graph. -/
theorem colorable_of_finite_injective_hom_budget {V : Type u}
    {G : SimpleGraph V} {c : ℕ} (f B : ℕ → ℕ)
    (hbudget : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) (φ : H →g G),
      Function.Injective φ →
        ∃ D : Finset (Sym2 W), D.card ≤ f (Fintype.card W) ∧
          (H.deleteEdges D).Colorable 2)
    (hobstruction : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      ¬ H.Colorable c →
        ∃ (U : Type v) (_ : Fintype U) (K : SimpleGraph U) (ψ : K →g H) (t : ℕ),
          Function.Injective ψ ∧ Erdos74Radius.EdgeRobust K t ∧
            0 < t ∧ Fintype.card U ≤ B t)
    (hsmall : ∀ n t : ℕ, 0 < t → n ≤ B t → f n < t) :
    G.Colorable c := by
  apply colorable_of_finite_injective_hom_colorable
  intro W instW H φ hφ
  by_contra hnot
  obtain ⟨U, instU, K, ψ, t, hψ, hrobust, ht, hcard⟩ := hobstruction H hnot
  let : Fintype U := instU
  obtain ⟨D, hDcard, hDcol⟩ := hbudget K (φ.comp ψ) (hφ.comp hψ)
  exact hrobust D (hDcard.trans_lt (hsmall _ _ ht hcard)) hDcol

/-- The explicit finite-subgraph budget form of the preceding obstruction
criterion. This is the interface intended for a specification's profile bound:
first unpack that bound into `hbudget`, then supply the independent finite
obstruction theorem. No induced-embedding hypothesis is required. -/
theorem colorable_of_subgraph_budget {V : Type u}
    {G : SimpleGraph V} {c : ℕ} (f B : ℕ → ℕ)
    (hbudget : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.Colorable 2 ∧ E.ncard ≤ f A.verts.ncard)
    (hobstruction : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      ¬ H.Colorable c →
        ∃ (U : Type v) (_ : Fintype U) (K : SimpleGraph U) (ψ : K →g H) (t : ℕ),
          Function.Injective ψ ∧ Erdos74Radius.EdgeRobust K t ∧
            0 < t ∧ Fintype.card U ≤ B t)
    (hsmall : ∀ n t : ℕ, 0 < t → n ≤ B t → f n < t) :
    G.Colorable c := by
  apply colorable_of_finite_injective_hom_budget f B ?_ hobstruction hsmall
  intro W instW H φ hφ
  exact exists_bounded_deletion_of_injective_hom f hbudget H φ hφ

end Erdos74ProfileBridge
