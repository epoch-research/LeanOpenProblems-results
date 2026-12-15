import Submission.Prelims

/-!
# Compactness Reduction to Type 0

This file proves the De Bruijn–Erdős compactness theorem for 3-colorability on an arbitrary
universe `Type u`, and reduces a non-3-colorable graph `G : SimpleGraph V` satisfying the slow-growing
bipartite edge-deletion bound to a finite non-3-colorable graph `H₀ : SimpleGraph (Fin N)` in `Type 0`
inheriting the subgraph edge-deletion bound.
-/

open SimpleGraph

namespace Erdos74Disproof

/-- De Bruijn–Erdős compactness for 3-colorability: if `G` is not 3-colorable, then some finite
induced subgraph of `G` is not 3-colorable. -/
theorem exists_finset_not_colorable_three {V : Type*} {G : SimpleGraph V}
    (hnc : ¬ G.Colorable 3) :
    ∃ S : Finset V, ¬ (G.induce (S : Set V)).Colorable 3 := by
  classical
  by_contra hall
  push Not at hall
  let : TopologicalSpace (Fin 3) := ⊥
  have : DiscreteTopology (Fin 3) := ⟨rfl⟩
  have : CompactSpace (Fin 3) := Finite.compactSpace
  let t : Finset V → Set (V → Fin 3) := fun S =>
    {c : V → Fin 3 | ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v}
  have htd : Directed (fun x1 x2 : Set (V → Fin 3) => x1 ⊇ x2) t := by
    intro S₁ S₂
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · intro c hc u hu v hv hadj
      exact hc u (Finset.mem_union_left S₂ hu) v (Finset.mem_union_left S₂ hv) hadj
    · intro c hc u hu v hv hadj
      exact hc u (Finset.mem_union_right S₁ hu) v (Finset.mem_union_right S₁ hv) hadj
  have htn : ∀ S : Finset V, (t S).Nonempty := by
    intro S
    obtain ⟨cS⟩ := hall S
    refine ⟨fun x => if hx : x ∈ S then cS ⟨x, hx⟩ else 0, ?_⟩
    intro u hu v hv hadj
    simp only [dif_pos hu, dif_pos hv]
    exact cS.valid (by simpa [SimpleGraph.induce_adj] using hadj)
  have htcl : ∀ S : Finset V, IsClosed (t S) := by
    intro S
    have hteq : t S = ⋂ u ∈ S, ⋂ v ∈ S, ⋂ (_ : G.Adj u v),
        ((fun c : V → Fin 3 => (c u, c v)) ⁻¹' {p : Fin 3 × Fin 3 | p.1 ≠ p.2}) := by
      ext c
      simp [t]
    rw [hteq]
    refine isClosed_biInter fun u _ => isClosed_biInter fun v _ =>
      isClosed_iInter fun _ => ?_
    exact (isClosed_discrete _).preimage ((continuous_apply u).prodMk (continuous_apply v))
  have htc : ∀ S : Finset V, IsCompact (t S) := fun S => (htcl S).isCompact
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  apply hnc
  refine ⟨Coloring.mk c ?_⟩
  intro u v hadj
  have hcS := Set.mem_iInter.mp hc ({u, v} : Finset V)
  exact hcS u (by simp) v (by simp) hadj

/-- Reduction from a non-3-colorable graph `G : SimpleGraph V` (`V : Type u`) satisfying the
`f`-subgraph-bipartiteness bound to a finite graph `H₀ : SimpleGraph (Fin N)` in `Type 0`. -/
theorem reduce_to_fin {V : Type*} {G : SimpleGraph V} (hnc : ¬ G.Colorable 3)
    (hbound : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧
        E.ncard ≤ f A.verts.ncard) :
    ∃ (N : ℕ) (H₀ : SimpleGraph (Fin N)), ¬ H₀.Colorable 3 ∧
      ∀ A₀ : H₀.Subgraph,
        ∃ E₀ : Finset (Sym2 (Fin N)), (E₀ : Set (Sym2 (Fin N))) ⊆ A₀.edgeSet ∧
          (A₀.deleteEdges (E₀ : Set (Sym2 (Fin N)))).coe.IsBipartite ∧
          E₀.card ≤ f A₀.verts.ncard := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_not_colorable_three hnc
  let N := S.card
  let e : (S : Set V) ≃ Fin N := S.equivFin
  let H₀ : SimpleGraph (Fin N) := (G.induce (S : Set V)).comap e.symm
  let ι : H₀ ↪g G :=
    ⟨⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h)⟩, by
      intro i j
      simp [H₀]
      rfl⟩
  refine ⟨N, H₀, ?_, ?_⟩
  · intro hcol
    apply hS
    have hom : G.induce (S : Set V) →g H₀ :=
      ⟨e, by
        intro u v huv
        simpa [H₀] using huv⟩
    exact hcol.of_hom hom
  · intro A₀
    let A : G.Subgraph := A₀.map ι.toHom
    have hAfin : A.verts.Finite := (Set.toFinite A₀.verts).image ι
    have hAncard : A.verts.ncard = A₀.verts.ncard :=
      Set.ncard_image_of_injective A₀.verts ι.injective
    obtain ⟨E, hEA, hEbip, hEcard⟩ := hbound A hAfin
    have hAedgefin : A.edgeSet.Finite := by
      rw [Subgraph.edgeSet_map]
      exact (Set.toFinite A₀.edgeSet).image (Sym2.map ι)
    have hEfin : E.Finite := hAedgefin.subset hEA
    let E₀ : Finset (Sym2 (Fin N)) :=
      (Set.toFinite A₀.edgeSet).toFinset.filter (fun x => Sym2.map ι x ∈ E)
    refine ⟨E₀, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ (Set.toFinite A₀.edgeSet).toFinset := (Finset.mem_filter.mp hx).1
      simpa using hx'
    · obtain ⟨c⟩ := hEbip
      let hom : (A₀.deleteEdges (E₀ : Set (Sym2 (Fin N)))).coe →g (A.deleteEdges E).coe :=
        ⟨fun v => ⟨ι v.1, ⟨v.1, v.2, rfl⟩⟩, by
          intro u v huv
          simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj, Finset.mem_coe, E₀,
            Finset.mem_filter, Set.Finite.mem_toFinset] at huv
          obtain ⟨hA₀uv, hnE₀⟩ := huv
          refine ⟨⟨u.1, v.1, hA₀uv, rfl, rfl⟩, ?_⟩
          intro hmem
          apply hnE₀
          exact ⟨hA₀uv, by simpa using hmem⟩⟩
      exact ⟨c.comap hom⟩
    · have himg : (E₀.image (Sym2.map ι) : Set (Sym2 V)) ⊆ E := by
        intro y hy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, E₀, Finset.mem_filter] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hx.2
      have hcard_eq : (E₀.image (Sym2.map ι)).card = E₀.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective ι.injective)
      have hle_ncard : (E₀.image (Sym2.map ι)).card ≤ E.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard himg hEfin
      rw [hAncard] at hEcard
      omega

end Erdos74Disproof
