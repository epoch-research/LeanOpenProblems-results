import Submission.Core

/-!
# Transfer from edge-deletion distances to binary cut bounds

The set comprehensions below are the definitions used by `Erdos74` written out
explicitly.  In particular, this module does not import `Submission.Spec`, so
that the final statement can import this module without a dependency cycle.
The ambient vertex type need not be finite.
-/

open SimpleGraph

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V}

namespace Transfer

@[simp] lemma mem_badEdges [Fintype V] (H : SimpleGraph V) (c : V → Bool) (x y : V) :
    s(x, y) ∈ badEdges H c ↔ H.Adj x y ∧ c x = c y := by
  classical
  change s(x, y) ∈ (badGraph H c).edgeFinset ↔ _
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rfl

/-- A subgraph with finitely many vertices has finitely many ambient edges. -/
lemma finite_edgeSet (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- Deleting every edge is always an admissible bipartization. -/
lemma isBipartite_delete_all (A : G.Subgraph) :
    IsBipartite (A.deleteEdges A.edgeSet).coe := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y h
  exact (h.2 h.1).elim

lemma edgeDeletionCounts_nonempty (A : G.Subgraph) :
    {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : IsBipartite (A.deleteEdges E).coe)}.Nonempty :=
  ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, isBipartite_delete_all A, rfl⟩

/-- A coloring of the graph after deletion has at most that many bad edges. -/
lemma cutBound_of_bipartite_delete (A : G.Subgraph) [Fintype A.verts]
    {E : Set (Sym2 V)} (hE : E ⊆ A.edgeSet)
    (hB : IsBipartite (A.deleteEdges E).coe) : CutBound A.coe E.ncard := by
  classical
  obtain ⟨c⟩ := hB
  let d : A.verts → Bool := fun x => finTwoEquiv (c x)
  refine ⟨d, ?_⟩
  have hEf : E.Finite := (finite_edgeSet A (Set.toFinite _)).subset hE
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (Sym2.map (Subtype.val : A.verts → V))
    ?_ (Sym2.map.injective Subtype.val_injective).injOn hEf
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hxy, hcc⟩ := (mem_badEdges A.coe d x y).mp he
    by_contra hdel
    exact c.valid (show (A.deleteEdges E).coe.Adj x y from ⟨hxy, hdel⟩)
      (finTwoEquiv.injective hcc)

/-- The natural-number infimum is attained and therefore gives a cut bound. -/
lemma cutBound_sInf (A : G.Subgraph) [Fintype A.verts] :
    CutBound A.coe
      (sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
        (_ : IsBipartite (A.deleteEdges E).coe)}) := by
  obtain ⟨E, hE, hB, hmin⟩ := csInf_mem (edgeDeletionCounts_nonempty A)
  rw [← hmin]
  exact cutBound_of_bipartite_delete A hE hB

lemma sInf_le_edgeSet_ncard (A : G.Subgraph) :
    sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : IsBipartite (A.deleteEdges E).coe)} ≤ A.edgeSet.ncard :=
  csInf_le (OrderBot.bddBelow _)
    ⟨A.edgeSet, Set.Subset.rfl, isBipartite_delete_all A, rfl⟩

/-- The ambient edge set and the edge set on the vertex subtype have the same size. -/
lemma edgeSet_ncard_eq (A : G.Subgraph) : A.edgeSet.ncard = A.coe.edgeSet.ncard := by
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma edgeSet_ncard_le_sq (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [edgeSet_ncard_eq]
  calc
    A.coe.edgeSet.ncard = A.coe.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
    _ ≤ (Fintype.card A.verts) ^ 2 := Nat.choose_le_pow _ _
    _ = A.verts.ncard ^ 2 := by rw [Set.fintypeCard_eq_ncard]

/-- A uniform bound independent of the ambient graph and its cardinality. -/
lemma sInf_le_ncard_sq (A : G.Subgraph) (hA : A.verts.Finite) :
    sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : IsBipartite (A.deleteEdges E).coe)} ≤ A.verts.ncard ^ 2 :=
  (sInf_le_edgeSet_ncard A).trans (edgeSet_ncard_le_sq A hA)

/-- Boundedness is essential when using the conditionally complete order on `ℕ`. -/
lemma bddAbove_subgraph_sInf (G : SimpleGraph V) (n : ℕ) :
    BddAbove {sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
        (_ : IsBipartite (A.deleteEdges E).coe)} |
      (A : G.Subgraph) (_ : A.verts.ncard = n) (_ : A.verts.Finite)} := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hn, hA, rfl⟩
  simpa only [hn] using sInf_le_ncard_sq A hA

lemma sInf_le_sSup (A : G.Subgraph) (hA : A.verts.Finite) :
    sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : IsBipartite (A.deleteEdges E).coe)} ≤
    sSup {sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ B.edgeSet)
        (_ : IsBipartite (B.deleteEdges E).coe)} |
      (B : G.Subgraph) (_ : B.verts.ncard = A.verts.ncard) (_ : B.verts.Finite)} :=
  le_csSup (bddAbove_subgraph_sInf G A.verts.ncard) ⟨A, rfl, hA, rfl⟩

end Transfer

/-- Transfer the exact unfolded `Erdos74` maximum hypothesis to any finite
induced graph, with an arbitrary chosen `Fintype` on its vertex subtype. -/
theorem forall_finite_induce_cutBound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf : ∀ n, sSup {sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
        (_ : IsBipartite (A.deleteEdges E).coe)} |
      (A : G.Subgraph) (_ : A.verts.ncard = n) (_ : A.verts.Finite)} ≤ f n)
    (S : Set V) [Fintype S] : CutBound (G.induce S) (f S.ncard) := by
  let : Fintype ((⊤ : G.Subgraph).induce S).verts := inferInstanceAs (Fintype S)
  rw [SimpleGraph.induce_eq_coe_induce_top]
  obtain ⟨c, hc⟩ := Transfer.cutBound_sInf ((⊤ : G.Subgraph).induce S)
  refine ⟨c, hc.trans ?_⟩
  exact (Transfer.sInf_le_sSup ((⊤ : G.Subgraph).induce S) (Set.toFinite S)).trans
    (hf S.ncard)

/-- Finset interface; there is no `Fintype V` assumption. -/
theorem forall_finset_induce_cutBound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf : ∀ n, sSup {sInf {(E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
        (_ : IsBipartite (A.deleteEdges E).coe)} |
      (A : G.Subgraph) (_ : A.verts.ncard = n) (_ : A.verts.Finite)} ≤ f n)
    (S : Finset V) : CutBound (G.induce (S : Set V)) (f S.card) := by
  simpa only [Set.ncard_coe_finset] using
    forall_finite_induce_cutBound G f hf (S : Set V)

/-- Compactness for colorings of finite induced subgraphs.  In particular,
taking `n = 3` gives the compactness step for the disproof. -/
theorem colorable_of_forall_finite_induce (G : SimpleGraph V) (n : ℕ)
    (h : ∀ (S : Set V), S.Finite → (G.induce S).Colorable n) : G.Colorable n := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  let c := (h A.verts hA).some
  exact Coloring.mk c (fun hxy => c.valid (A.adj_sub hxy))

/-- The finset version of finite-induced-subgraph coloring compactness. -/
theorem colorable_of_forall_finset_induce (G : SimpleGraph V) (n : ℕ)
    (h : ∀ (S : Finset V), (G.induce (S : Set V)).Colorable n) : G.Colorable n := by
  apply colorable_of_forall_finite_induce G n
  intro S hS
  have hs : (hS.toFinset : Set V) = S := hS.coe_toFinset
  rw [← hs]
  exact h hS.toFinset

end E74
