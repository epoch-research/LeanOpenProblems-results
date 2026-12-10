import Submission.RobustPath

/-! # A core-expansion routing oracle for forbidden vertices and undirected edges -/

open SimpleGraph Finset

namespace Erdos184.Routing

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Original small-cut certificate in the smaller-side-normalized format. -/
theorem expands_of_minInteredges {G : SimpleGraph V} {Q : Finset V} {k : ℕ}
    (hc : ∀ X ⊆ Q, k * min X.card (Q \ X).card ≤ (G.interedges X (Q \ X)).card) :
    Expands G Q k := by
  apply expands_iff_interedges.mpr
  intro X hX hsmall
  have he := Finset.card_sdiff_add_card_eq_card hX
  have h := hc X hX
  rwa [min_eq_left (by omega)] at h

open scoped Classical in
/-- With ≤`e` forbidden incident edges at every permitted vertex and ≤`f`
forbidden vertices in a core, find a short path avoiding both. -/
theorem path_avoiding {G : SimpleGraph V} {Q : Finset V} {k e f : ℕ} {x y : V}
    (hQ : 2 ≤ Q.card)
    (hc : ∀ X ⊆ Q, k * min X.card (Q \ X).card ≤ (G.interedges X (Q \ X)).card)
    (W : Finset V) (E : Finset (Sym2 V)) (he_f : e + f < k)
    (hW : (Q ∩ W).card ≤ f)
    (he : ∀ z ∈ Q \ W, (E.filter (fun a ↦ z ∈ a)).card ≤ e)
    (hx : x ∈ Q) (hx' : x ∉ W) (hy : y ∈ Q) (hy' : y ∉ W) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length * (k - (e+f)) ≤ 3 * Fintype.card V ∧
      (∀ z ∈ p.support, z ∈ Q ∧ z ∉ W) ∧ ∀ a ∈ p.edges, a ∉ E := by
  classical
  let H := G.deleteEdges (E : Set (Sym2 V))
  have hvs : (Q \ (Q \ W)).card ≤ f := by
    have hsub : Q \ (Q \ W) ⊆ Q ∩ W := by intro z hz; simp_all
    exact (Finset.card_le_card hsub).trans hW
  have hmiss (z) (hz : z ∈ Q \ W) : ((Q.filter (G.Adj z)) \ (Q.filter (H.Adj z))).card ≤ e := by
    apply le_trans _ (he z hz)
    apply Finset.card_le_card_of_injOn (Sym2.mkEmbedding z)
    · intro w hw
      have h := Finset.mem_sdiff.mp hw
      have hw1 := Finset.mem_filter.mp h.1
      have h2 : s(z,w) ∈ E := by
        by_contra hh
        exact h.2 (Finset.mem_filter.mpr ⟨hw1.1, SimpleGraph.deleteEdges_adj.mpr ⟨hw1.2,hh⟩⟩)
      exact Finset.mem_filter.mpr ⟨h2, by simp⟩
    · exact (Sym2.mkEmbedding z).injective.injOn
  obtain ⟨p, hp, hlen, hs⟩ := short_path_after_deletions (H := H) Finset.sdiff_subset hQ
    (expands_of_minInteredges hc) he_f hvs (fun z hz ↦ by 
      convert! hmiss z hz using 1
      congr 1; ext; simp) (Finset.mem_sdiff.mpr ⟨hx,hx'⟩)
      (Finset.mem_sdiff.mpr ⟨hy,hy'⟩)
  let hle := G.deleteEdges_le (E : Set (Sym2 V))
  refine ⟨p.mapLe hle, hp.mapLe hle, by simpa using hlen, ?_, ?_⟩
  · intro z hz
    exact Finset.mem_sdiff.mp (hs z (by simpa using hz))
  · intro a ha
    have hmem : a ∈ H.edgeSet := p.edges_subset_edgeSet (by simpa using ha)
    rw [G.edgeSet_deleteEdges] at hmem
    exact hmem.2

end Erdos184.Routing
