import Submission.Erdos74InfiniteThree
import Lean.Util.CollectAxioms

/-!
# A four-chromatic countable partial result for Erdős 74

This is a bounded-chromatic partial result, not the infinite-chromatic
conjecture.  The construction adds a complete graph on four vertices to a
countable union of suitably budgeted odd cycles.
-/

open Filter SimpleGraph

namespace Research74InfiniteFour

/-- Two disjoint edges whose deletion bipartizes the complete graph on four vertices. -/
def fourCut : Set (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}

lemma fourCut_card : fourCut.ncard = 2 := by
  apply Set.ncard_pair
  simp

lemma fourCut_bipartite :
    (((⊤ : SimpleGraph (Fin 4)).deleteEdges fourCut)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < 2 then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp_all [SimpleGraph.deleteEdges_adj, fourCut]

/-- Restricting an ambient bipartizing cut to a subgraph only deletes
    those cut edges that actually occur in the subgraph. -/
lemma subgraph_min_le_inter_cut {V : Type*} (G : SimpleGraph V)
    (D : Set (Sym2 V)) (hcut : (G.deleteEdges D).IsBipartite) (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ (A.edgeSet ∩ D).ncard := by
  let E : Set (Sym2 V) := A.edgeSet ∩ D
  have hbip : (A.deleteEdges E).coe.IsBipartite := by
    apply Colorable.of_hom (G' := G.deleteEdges D) _ hcut
    refine ⟨Subtype.val, ?_⟩
    intro u v h
    change A.Adj u.val v.val ∧ s(u.val, v.val) ∉ E at h
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨A.adj_sub h.1, ?_⟩
    intro hmem
    exact h.2 ⟨Subgraph.mem_edgeSet.mpr h.1, hmem⟩
  have hmem : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨E, Set.inter_subset_left, hbip, rfl⟩
  exact Nat.sInf_le hmem

/-- Any finite subgraph on at most two vertices is bipartite. -/
lemma subgraph_bipartite_of_card_le_two {V : Type*} {G : SimpleGraph V}
    (A : G.Subgraph) (hfin : A.verts.Finite) (hcard : A.verts.ncard ≤ 2) :
    A.coe.IsBipartite := by
  classical
  let : Fintype A.verts := hfin.fintype
  apply Colorable.mono _ (colorable_of_fintype A.coe)
  simpa [Nat.card_eq_fintype_card] using hcard

lemma four_subgraph_min_le_two (A : (⊤ : SimpleGraph (Fin 4)).Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ 2 := by
  have h := subgraph_min_le_inter_cut (⊤ : SimpleGraph (Fin 4)) fourCut
    fourCut_bipartite A
  exact h.trans (by
    calc
      (A.edgeSet ∩ fourCut).ncard ≤ fourCut.ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      _ = 2 := fourCut_card)

/-- At fewer than four vertices, at least one of the two disjoint cut edges
    is absent. Thus one deletion always suffices. -/
lemma four_subgraph_min_le_one_of_lt_four (A : (⊤ : SimpleGraph (Fin 4)).Subgraph)
    (hcard : A.verts.ncard < 4) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ 1 := by
  classical
  have hmissing : s((0 : Fin 4), 1) ∉ A.edgeSet ∨ s((2 : Fin 4), 3) ∉ A.edgeSet := by
    by_contra hh
    push Not at hh
    have h01 := Subgraph.mem_edgeSet.mp hh.1
    have h23 := Subgraph.mem_edgeSet.mp hh.2
    have h0 : (0 : Fin 4) ∈ A.verts := A.edge_vert h01
    have h1 : (1 : Fin 4) ∈ A.verts := A.edge_vert h01.symm
    have h2 : (2 : Fin 4) ∈ A.verts := A.edge_vert h23
    have h3 : (3 : Fin 4) ∈ A.verts := A.edge_vert h23.symm
    have hv : A.verts = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      fin_cases x <;> assumption
    rw [hv, Set.ncard_univ, Nat.card_fin] at hcard
    omega
  have hmin := subgraph_min_le_inter_cut (⊤ : SimpleGraph (Fin 4)) fourCut
    fourCut_bipartite A
  apply hmin.trans
  rcases hmissing with h01 | h23
  · have hsub : A.edgeSet ∩ fourCut ⊆ {s((2 : Fin 4), 3)} := by
      intro e he
      have hedges : e = s((0 : Fin 4), 1) ∨ e = s((2 : Fin 4), 3) := by
        simpa [fourCut] using he.2
      rcases hedges with rfl | rfl
      · exact (h01 he.1).elim
      · simp
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton _)
  · have hsub : A.edgeSet ∩ fourCut ⊆ {s((0 : Fin 4), 1)} := by
      intro e he
      have hedges : e = s((0 : Fin 4), 1) ∨ e = s((2 : Fin 4), 3) := by
        simpa [fourCut] using he.2
      rcases hedges with rfl | rfl
      · simp
      · exact (h23 he.1).elim
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton _)

/-- A monotone envelope for the exact `K₄` profile: 0 below size 3,
    1 at size 3, and 2 from size 4 onward. -/
def fourBudget (n : ℕ) : ℕ := if n < 3 then 0 else if n < 4 then 1 else 2

lemma fourBudget_mono : Monotone fourBudget := by
  intro m n hmn
  unfold fourBudget
  split_ifs <;> omega

lemma four_subgraph_min_le_budget (A : (⊤ : SimpleGraph (Fin 4)).Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ fourBudget A.verts.ncard := by
  unfold fourBudget
  split_ifs with hsmall hmedium
  · rw [Partial74.min_eq_zero_of_bipartite A
      (subgraph_bipartite_of_card_le_two A (Set.toFinite _) (by omega))]
  · exact four_subgraph_min_le_one_of_lt_four A hmedium
  · exact four_subgraph_min_le_two A

lemma four_max_le_budget (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph (Fin 4)) n ≤
      fourBudget n := by
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  simpa [hcard] using four_subgraph_min_le_budget A

/-- The triangle is an induced subgraph of `K₄`, so its size-three profile
    gives a lower bound of one. -/
lemma four_max_at_three_lower : 1 ≤
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph (Fin 4)) 3 := by
  have h := Partial74.embedding_preserves_max
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb (by decide : 3 ≤ 4))) 3
    (Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph (Fin 4)) 3)
    (le_refl _)
  have htri : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (⊤ : SimpleGraph (Fin 3)) 3 = 1 := by
    rw [← cycleGraph_three_eq_top]
    simpa using Partial74.odd_cycle_max_eq_one 0 (by decide)
  rw [htri] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- In any two-coloring of four points there are two different monochromatic
    pairs.  The finite verification is kernel-checked. -/
lemma four_coloring_two_monochromatic_edges : ∀ c : Fin 4 → Fin 2,
    ∃ a b d e : Fin 4, a ≠ b ∧ d ≠ e ∧ s(a,b) ≠ s(d,e) ∧
      c a = c b ∧ c d = c e := by
  decide

/-- Both monochromatic pairs must have been deleted in any bipartization of
    all of `K₄`, giving the sharp size-four lower bound. -/
lemma four_max_at_four_lower : 2 ≤
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph (Fin 4)) 4 := by
  classical
  let A : (⊤ : SimpleGraph (Fin 4)).Subgraph := ⊤
  have hfin : A.verts.Finite := Set.toFinite _
  obtain ⟨E, hEfin, _, hbip, hEeq⟩ := Partial74.finite_min_attained A hfin
  obtain ⟨col⟩ := hbip
  let c : Fin 4 → Fin 2 := fun v => col ⟨v, by simp [A]⟩
  obtain ⟨a, b, d, e, hab, hde, hpair, hc1, hc2⟩ :=
    four_coloring_two_monochromatic_edges c
  have he1 : s(a,b) ∈ E := by
    by_contra hnot
    have hadj : (A.deleteEdges E).coe.Adj ⟨a, by simp [A]⟩ ⟨b, by simp [A]⟩ := by
      change A.Adj a b ∧ s(a,b) ∉ E
      exact ⟨by simpa [A] using hab, hnot⟩
    exact (col.valid hadj) hc1
  have he2 : s(d,e) ∈ E := by
    by_contra hnot
    have hadj : (A.deleteEdges E).coe.Adj ⟨d, by simp [A]⟩ ⟨e, by simp [A]⟩ := by
      change A.Adj d e ∧ s(d,e) ∉ E
      exact ⟨by simpa [A] using hde, hnot⟩
    exact (col.valid hadj) hc2
  have hsub : ({s(a,b), s(d,e)} : Set (Sym2 (Fin 4))) ⊆ E := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcardpair : 2 ≤ E.ncard := by
    simpa [Set.ncard_pair hpair] using Set.ncard_le_ncard hsub hEfin
  rw [hEeq] at hcardpair
  have hcard : A.verts.ncard = 4 := by simp [A]
  have h := hcardpair.trans (Partial74.min_le_max A hfin)
  simpa [hcard] using h

/-- The complete exact finite-subgraph deletion profile of `K₄`.  In
    particular, the specification's supremum is zero above order four,
    because there are no such subgraphs. -/
theorem four_max_profile (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph (Fin 4)) n =
      if n = 3 then 1 else if n = 4 then 2 else 0 := by
  by_cases h3 : n = 3
  · subst n
    exact le_antisymm (by simpa [fourBudget] using four_max_le_budget 3)
      four_max_at_three_lower
  · by_cases h4 : n = 4
    · subst n
      simp only [if_neg (by decide : (4 : ℕ) ≠ 3)]
      exact le_antisymm (by simpa [fourBudget] using four_max_le_budget 4)
        four_max_at_four_lower
    · simp only [if_neg h3, if_neg h4]
      apply Nat.eq_zero_of_le_zero
      by_cases hsmall : n < 3
      · simpa [fourBudget, hsmall] using four_max_le_budget n
      · have hlarge : 4 < n := by omega
        apply csSup_le'
        rintro _ ⟨A, hcard, _, rfl⟩
        have hle : A.verts.ncard ≤ 4 := by
          simpa using Set.ncard_le_ncard (Set.subset_univ A.verts)
        omega

/-- Reserve two units for `K₄` from size four onwards; the residual budget
    is zero at smaller sizes. -/
def residualBudget (f : ℕ → ℕ) (n : ℕ) : ℕ := if n < 4 then 0 else f n - 2

lemma residualBudget_mono {f : ℕ → ℕ} (hf : Monotone f) :
    Monotone (residualBudget f) := by
  intro a b hab
  unfold residualBudget
  split_ifs with ha hb
  · rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (hf hab) 2

lemma residualBudget_tendsto {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (residualBudget f) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (B + 2)
  refine ⟨max N 4, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N 4).trans hn
  have hn4 : 4 ≤ n := (le_max_right N 4).trans hn
  have hb := hN n hnN
  simp only [residualBudget, if_neg (by omega : ¬ n < 4)]
  omega

lemma fourBudget_add_residual_le {f : ℕ → ℕ} (hf : Monotone f)
    (h3 : 1 ≤ f 3) (h4 : 2 ≤ f 4) (n : ℕ) :
    fourBudget n + residualBudget f n ≤ f n := by
  by_cases hsmall : n < 3
  · simp [fourBudget, residualBudget, hsmall, show n < 4 by omega]
  · by_cases hmedium : n < 4
    · have hn : n = 3 := by omega
      subst n
      simpa [fourBudget, residualBudget] using h3
    · have hn4 : 4 ≤ n := by omega
      have htwo : 2 ≤ f n := h4.trans (hf hn4)
      simp only [fourBudget, residualBudget, if_neg hsmall, if_neg hmedium]
      omega

/-- Two nonempty fibers: a `K₄` fiber and an arbitrary graph fiber.  All
    other fibers are empty, so this is exactly a binary disjoint union. -/
def unionVertices (V : Type) : ℕ → Type
  | 0 => Fin 4
  | 1 => V
  | _ + 2 => Empty

def unionFibers {V : Type} (H : SimpleGraph V) : ∀ i, SimpleGraph (unionVertices V i)
  | 0 => ⊤
  | 1 => H
  | _ + 2 => ⊥

/-- Component budgets for the binary disjoint union. -/
def unionBudget (h : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fourBudget
  | 1 => h
  | _ + 2 => fun _ => 0

lemma unionBudget_mono {h : ℕ → ℕ} (hh : Monotone h) (i : ℕ) :
    Monotone (unionBudget h i) := by
  cases i with
  | zero => exact fourBudget_mono
  | succ i =>
    cases i with
    | zero => exact hh
    | succ i => exact monotone_const

lemma unionBudget_sum_le (h : ℕ → ℕ) (t : Finset ℕ) (n : ℕ) :
    (∑ i ∈ t, unionBudget h i n) ≤ fourBudget n + h n := by
  classical
  calc
    (∑ i ∈ t, unionBudget h i n) =
        ∑ i ∈ t ∩ ({0, 1} : Finset ℕ), unionBudget h i n := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hnot
      have hi' : i ∉ ({0, 1} : Finset ℕ) := by
        intro hs
        exact hnot (Finset.mem_inter.mpr ⟨hi, hs⟩)
      cases i with
      | zero => simp at hi'
      | succ i =>
        cases i with
        | zero => simp at hi'
        | succ i => rfl
    _ ≤ ∑ i ∈ ({0, 1} : Finset ℕ), unionBudget h i n :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = fourBudget n + h n := by simp [unionBudget]

/-- The deletion profile of the union is bounded by the sum of monotone
    component budgets, for every finite subgraph, including non-induced ones. -/
theorem union_max_le {V : Type} (H : SimpleGraph V) (h : ℕ → ℕ)
    (hh : Monotone h)
    (hH : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n) :
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (Research74Sigma.sigmaGraph (unionFibers H)) n ≤ fourBudget n + h n := by
  classical
  apply Research74Sigma.sigmaGraph_maxDist_le_of_component_budgets
    (unionFibers H) (unionBudget h) (fun n => fourBudget n + h n)
  · exact unionBudget_mono hh
  · intro i B hfin
    cases i with
    | zero =>
      exact (Partial74.max_bound_iff (⊤ : SimpleGraph (Fin 4)) B.verts.ncard
        (fourBudget B.verts.ncard)).mp (four_max_le_budget B.verts.ncard) B rfl hfin
    | succ i =>
      cases i with
      | zero =>
        exact (Partial74.max_bound_iff H B.verts.ncard (h B.verts.ncard)).mp
          (hH B.verts.ncard) B rfl hfin
      | succ i =>
        have hbip : B.coe.IsBipartite := by
          refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
          intro x y hxy
          exact Empty.elim x.1
        obtain ⟨E, hEfin, hEsub, hEbip, hEcard⟩ := Partial74.finite_min_attained B hfin
        refine ⟨E, hEfin, hEsub, hEbip, ?_⟩
        rw [hEcard, Partial74.min_eq_zero_of_bipartite B hbip]
        rfl
  · exact unionBudget_sum_le h

/-- Joining a graph that is four-colorable to `K₄` gives chromatic number four. -/
theorem union_chromatic_four {V : Type} (H : SimpleGraph V) (hH : H.Colorable 4) :
    (Research74Sigma.sigmaGraph (unionFibers H)).chromaticNumber = 4 := by
  apply le_antisymm
  · apply (Research74InfiniteThree.sigmaGraph_colorable (unionFibers H) 4 ?_).chromaticNumber_le
    intro i
    cases i with
    | zero =>
      change (⊤ : SimpleGraph (Fin 4)).Colorable 4
      simpa only [Fintype.card_fin] using
        (colorable_of_fintype (⊤ : SimpleGraph (Fin 4)))
    | succ i =>
      cases i with
      | zero => exact hH
      | succ i =>
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 4)) ?_⟩
        intro x y hxy
        exact Empty.elim x
  · have htop : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 := by
      rw [chromaticNumber_top]
      norm_num
    rw [← htop]
    exact chromaticNumber_mono_of_hom (Research74Sigma.sigmaHom (unionFibers H) 0)

/-- The second component is an induced copy of `H`; local lower bounds, and
    hence unboundedness, survive adjoining `K₄`. -/
lemma component_max_le_union_max {V : Type} (H : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph (unionFibers H)) n := by
  exact Partial74.embedding_preserves_max (Research74Sigma.sigmaEmbedding (unionFibers H) 1)
    n _ (le_refl _)

/-- Adjoin `K₄` to an arbitrary countably infinite four-colorable graph.
    The resulting graph on `ℕ` is isomorphic to the actual disjoint union;
    its local profile is bounded by the sum and inherits unboundedness. -/
theorem adjoin_four_on_nat {V : Type} [Countable V] [Infinite V]
    (H : SimpleGraph V) (h : ℕ → ℕ) (hh : Monotone h)
    (hcol : H.Colorable 4)
    (hbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n)
    (hunbounded : ∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n) :
    ∃ G : SimpleGraph ℕ,
      Nonempty (G ≃g Research74Sigma.sigmaGraph (unionFibers H)) ∧
      G.chromaticNumber = 4 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ fourBudget n + h n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let : ∀ i, Countable (unionVertices V i) := by
    intro i
    cases i with
    | zero =>
      change Countable (Fin 4)
      infer_instance
    | succ i =>
      cases i with
      | zero =>
        change Countable V
        infer_instance
      | succ i =>
        change Countable Empty
        infer_instance
  let : Infinite (Σ i, unionVertices V i) := by
    apply Infinite.of_injective (fun x : V => (⟨1, x⟩ : Σ i, unionVertices V i))
    intro x y heq
    exact (Sigma.mk.inj heq).2.eq
  let S := Research74Sigma.sigmaGraph (unionFibers H)
  let e : ℕ ≃ (Σ i, unionVertices V i) := Classical.choice inferInstance
  let G : SimpleGraph ℕ := S.comap e
  let iso : G ≃g S := SimpleGraph.Iso.comap e S
  refine ⟨G, ⟨iso⟩, (chromaticNumber_congr iso).trans (union_chromatic_four H hcol), ?_, ?_⟩
  · intro n
    exact Partial74.embedding_preserves_max iso.toEmbedding n (fourBudget n + h n)
      (union_max_le H h hh hbound n)
  · intro m
    obtain ⟨n, hn⟩ := hunbounded m
    refine ⟨n, hn.trans ((component_max_le_union_max H n).trans ?_)⟩
    exact Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)

/-- An explicit structural version: the witness is isomorphic to the disjoint
    union of `K₄` and infinitely many odd cycles whose lengths tend to infinity. -/
theorem four_chromatic_cycle_union_on_nat (f : ℕ → ℕ)
    (hfmono : Monotone f) (hf : Tendsto f atTop atTop)
    (h3 : 1 ≤ f 3) (h4 : 2 ≤ f 4) :
    ∃ k : ℕ → ℕ,
      (∀ i, Odd (k i + 3)) ∧ Tendsto (fun i => k i + 3) atTop atTop ∧
      ∃ G : SimpleGraph ℕ,
        Nonempty (G ≃g Research74Sigma.sigmaGraph
          (unionFibers (Research74Sigma.sigmaGraph (fun i => cycleGraph (k i + 3))))) ∧
        G.chromaticNumber = 4 ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
        (∀ m, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G
          (∑ i ∈ Finset.range m, (k i + 3))) ∧
        (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let h := residualBudget f
  obtain ⟨k, hodd, _, hlength, _, _, hχ, hbudget, _, hprefix, _⟩ :=
    Research74InfiniteThree.budgeted_odd_cycle_union h (residualBudget_tendsto hf)
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  let S := Research74Sigma.sigmaGraph H
  let : Infinite (Σ i, Fin (k i + 3)) := by
    apply Infinite.of_injective (fun i : ℕ => ⟨i, (⟨0, by omega⟩ : Fin (k i + 3))⟩)
    intro i j heq
    exact congrArg Sigma.fst heq
  have hcol : S.Colorable 4 := by
    apply Colorable.mono (by decide : 3 ≤ 4)
    apply chromaticNumber_le_iff_colorable.mp
    rw [hχ]
    norm_num
  have hunbounded : ∀ m, ∃ n,
      m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite S n := by
    intro m
    exact ⟨∑ i ∈ Finset.range m, (k i + 3), hprefix m⟩
  obtain ⟨G, hiso, hGχ, hGbudget, hGlarge⟩ :=
    adjoin_four_on_nat S h (residualBudget_mono hfmono) hcol hbudget hunbounded
  refine ⟨k, hodd, hlength, G, hiso, hGχ, ?_, ?_, hGlarge⟩
  · intro n
    exact (hGbudget n).trans (fourBudget_add_residual_le hfmono h3 h4 n)
  · intro m
    let n := ∑ i ∈ Finset.range m, (k i + 3)
    let iso := Classical.choice hiso
    have hback := Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)
    exact ((hprefix m).trans (component_max_le_union_max S n)).trans hback

/-- The requested four-chromatic partial result, with the vertex type fixed
    to `ℕ` and unbounded finite-subgraph deletion distances. -/
theorem four_chromatic_unbounded_distances_on_nat (f : ℕ → ℕ)
    (hfmono : Monotone f) (hf : Tendsto f atTop atTop)
    (h3 : 1 ≤ f 3) (h4 : 2 ≤ f 4) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  obtain ⟨k, _, _, G, _, hχ, hbound, _, hunbounded⟩ :=
    four_chromatic_cycle_union_on_nat f hfmono hf h3 h4
  exact ⟨G, hχ, hbound, hunbounded⟩

/-- Unbounded local distances rule out a single finite bipartizing edge set
    for the whole graph. -/
lemma unbounded_profile_no_finite_bipartization {V : Type*} (G : SimpleGraph V)
    (hunbounded : ∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n)
    (E : Set (Sym2 V)) (hE : E.Finite) : ¬ (G.deleteEdges E).IsBipartite := by
  intro hbip
  obtain ⟨n, hn⟩ := hunbounded (E.ncard + 1)
  have hupper : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ E.ncard := by
    apply csSup_le'
    rintro _ ⟨A, _, _, rfl⟩
    exact Partial74.subgraph_min_le_of_bipartite_cut G E hE hbip A
  omega

/-- Explicit finite edge sets for every finite (not necessarily induced)
    subgraph, unbounded optimal distances, and no finite global bipartization. -/
theorem four_chromatic_with_finite_bipartizations_on_nat (f : ℕ → ℕ)
    (hfmono : Monotone f) (hf : Tendsto f atTop atTop)
    (h3 : 1 ≤ f 3) (h4 : 2 ≤ f 4) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨G, hχ, hbudget, hunbounded⟩ :=
    four_chromatic_unbounded_distances_on_nat f hfmono hf h3 h4
  refine ⟨G, hχ, ?_, hunbounded, unbounded_profile_no_finite_bipartization G hunbounded⟩
  intro A hfin
  exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
    (hbudget A.verts.ncard) A rfl hfin

end Research74InfiniteFour

/- The imported specification contains conjectural declarations, but no
   declaration in this module may depend on them or any other extra axiom. -/
open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74InfiniteFour
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74InfiniteFour.four_max_profile
#print axioms Research74InfiniteFour.union_max_le
#print axioms Research74InfiniteFour.four_chromatic_cycle_union_on_nat
#print axioms Research74InfiniteFour.four_chromatic_unbounded_distances_on_nat
#print axioms Research74InfiniteFour.four_chromatic_with_finite_bipartizations_on_nat
