import Submission.Erdos74Independent
import Submission.Erdos74Sigma

/-!
# Finite-principle equivalence for Erdős 74

The finite local-budget principle is equivalent to the *type* of the Erdős 74
assertion in every universe. This conditional equivalence does not establish
the principle or either of the sorry-backed assertions in `Submission.Spec`;
it never invokes their proofs.
-/

open Filter SimpleGraph

namespace Research74FiniteEquiv

universe u

/-- Compactness extracts a finite non-k-colorable subgraph.  Inducing on its
vertices makes it an embedding into the ambient graph, so the local budget
can be transported to an isomorphic graph on `Fin N`. -/
theorem spec_implies_finitePrinciple
    (hspec : type_of% @Erdos74.erdos_74.{u}) : Research74Sigma.FinitePrinciple := by
  classical
  intro b _ hbtend k
  obtain ⟨W, G, hχ, hlocal⟩ := hspec b hbtend
  obtain ⟨A, hAfin, hA⟩ := Independent74.finite_witness_of_chromatic_top hχ k
  let : Finite A.verts := hAfin
  let : Fintype A.verts := Fintype.ofFinite A.verts
  let N := Fintype.card A.verts
  let e : Fin N ≃ A.verts := (Fintype.equivFin A.verts).symm
  let F : SimpleGraph (Fin N) := (G.induce A.verts).comap e
  let emb : F ↪g G := (SimpleGraph.Embedding.induce A.verts).comp
    (SimpleGraph.Embedding.comap e.toEmbedding (G.induce A.verts))
  have hnot : ¬ F.Colorable k := by
    intro hc
    have hc' : (G.induce A.verts).Colorable k :=
      hc.of_hom (SimpleGraph.Iso.comap e (G.induce A.verts)).symm.toHom
    have hm : A.coe →g G.induce A.verts :=
      { toFun := id
        map_rel' := fun hxy => A.adj_sub hxy }
    exact hA (hc'.of_hom hm)
  refine ⟨N, F, hnot, ?_⟩
  intro B hBfin
  have hFbound : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F B.verts.ncard ≤
      b B.verts.ncard :=
    Independent74.embedding_preserves_max emb B.verts.ncard (b B.verts.ncard)
      (hlocal B.verts.ncard)
  exact (Independent74.max_bound_iff F B.verts.ncard (b B.verts.ncard)).mp
    hFbound B rfl hBfin

/-- The exact finite principle is equivalent to the original proposition in
any universe.  The forward direction uses geometric sharing and countable
unions; the converse is compactness and heredity. -/
theorem finitePrinciple_iff_spec : Research74Sigma.FinitePrinciple ↔
    (type_of% @Erdos74.erdos_74.{u}) := by
  constructor
  · intro hfin f hf
    have h0 := Research74Sigma.finitePrinciple_implies_spec_type0 hfin f hf
    have hnat := (Independent74.universe_equiv_nat.{0} f).mp h0
    exact (Independent74.universe_equiv_nat.{u} f).mpr hnat
  · exact spec_implies_finitePrinciple

end Research74FiniteEquiv
