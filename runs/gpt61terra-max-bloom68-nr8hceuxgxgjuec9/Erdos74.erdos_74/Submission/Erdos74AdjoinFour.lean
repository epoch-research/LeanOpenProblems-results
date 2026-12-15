import Submission.Erdos74InfiniteFour
import Lean.Util.CollectAxioms

/-!
# Adjoining a four-chromatic component to a slow-cycle union

The sigma-union argument is parametric in the four-chromatic component and
its monotone local budget.  It preserves countability, chromatic number four,
the sum of component distance bounds, and an unbounded lower profile from the
other component.  The graph is explicitly a disjoint union, up to reindexing
by `ℕ`.  The module uses the specification's definitions only.
-/

open Filter SimpleGraph

namespace Research74AdjoinFour

/-- The two nonempty fibers are the chosen four-chromatic graph and the
    countable auxiliary graph. -/
def unionVertices (U V : Type) : ℕ → Type
  | 0 => U
  | 1 => V
  | _ + 2 => Empty

def unionFibers {U V : Type} (K : SimpleGraph U) (H : SimpleGraph V) :
    ∀ i, SimpleGraph (unionVertices U V i)
  | 0 => K
  | 1 => H
  | _ + 2 => ⊥

def unionBudget (b h : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => b
  | 1 => h
  | _ + 2 => fun _ => 0

lemma unionBudget_mono {b h : ℕ → ℕ} (hb : Monotone b) (hh : Monotone h) (i : ℕ) :
    Monotone (unionBudget b h i) := by
  cases i with
  | zero => exact hb
  | succ i =>
    cases i with
    | zero => exact hh
    | succ i => exact monotone_const

lemma unionBudget_sum_le (b h : ℕ → ℕ) (t : Finset ℕ) (n : ℕ) :
    (∑ i ∈ t, unionBudget b h i n) ≤ b n + h n := by
  classical
  calc
    (∑ i ∈ t, unionBudget b h i n) =
        ∑ i ∈ t ∩ ({0, 1} : Finset ℕ), unionBudget b h i n := by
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
    _ ≤ ∑ i ∈ ({0, 1} : Finset ℕ), unionBudget b h i n :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = b n + h n := by simp [unionBudget]

/-- Every finite subgraph of the union is bounded by the sum of the two
    monotone component budgets, including non-induced subgraphs. -/
theorem union_max_le {U V : Type} (K : SimpleGraph U) (H : SimpleGraph V)
    (b h : ℕ → ℕ) (hb : Monotone b) (hh : Monotone h)
    (hK : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite K n ≤ b n)
    (hH : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n) :
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (Research74Sigma.sigmaGraph (unionFibers K H)) n ≤ b n + h n := by
  classical
  apply Research74Sigma.sigmaGraph_maxDist_le_of_component_budgets
    (unionFibers K H) (unionBudget b h) (fun n => b n + h n)
  · exact unionBudget_mono hb hh
  · intro i B hfin
    cases i with
    | zero =>
      exact (Partial74.max_bound_iff K B.verts.ncard (b B.verts.ncard)).mp
        (hK B.verts.ncard) B rfl hfin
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
  · exact unionBudget_sum_le b h

lemma union_chromatic_four {U V : Type} (K : SimpleGraph U) (H : SimpleGraph V)
    (hK : K.chromaticNumber = 4) (hH : H.Colorable 4) :
    (Research74Sigma.sigmaGraph (unionFibers K H)).chromaticNumber = 4 := by
  apply le_antisymm
  · apply (Research74InfiniteThree.sigmaGraph_colorable (unionFibers K H) 4 ?_).chromaticNumber_le
    intro i
    cases i with
    | zero =>
      change K.Colorable 4
      apply chromaticNumber_le_iff_colorable.mp
      rw [hK]
      norm_num
    | succ i =>
      cases i with
      | zero => exact hH
      | succ i =>
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 4)) ?_⟩
        intro x y hxy
        exact Empty.elim x
  · rw [← hK]
    exact chromaticNumber_mono_of_hom (Research74Sigma.sigmaHom (unionFibers K H) 0)

lemma component_max_le_union_max {U V : Type} (K : SimpleGraph U) (H : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph (unionFibers K H)) n := by
  exact Partial74.embedding_preserves_max (Research74Sigma.sigmaEmbedding (unionFibers K H) 1)
    n _ (le_refl _)

/-- Reindexing the union by `ℕ` preserves its four-chromaticity, budget,
    component embeddings, and arbitrarily large local distances. -/
theorem adjoin_on_nat {U V : Type} [Countable U] [Countable V] [Infinite V]
    (K : SimpleGraph U) (H : SimpleGraph V) (b h : ℕ → ℕ)
    (hb : Monotone b) (hh : Monotone h) (hKχ : K.chromaticNumber = 4)
    (hcol : H.Colorable 4)
    (hKbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite K n ≤ b n)
    (hbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n)
    (hunbounded : ∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n) :
    ∃ G : SimpleGraph ℕ,
      Nonempty (G ≃g Research74Sigma.sigmaGraph (unionFibers K H)) ∧
      G.chromaticNumber = 4 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ b n + h n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let : ∀ i, Countable (unionVertices U V i) := by
    intro i
    cases i with
    | zero =>
      change Countable U
      infer_instance
    | succ i =>
      cases i with
      | zero =>
        change Countable V
        infer_instance
      | succ i =>
        change Countable Empty
        infer_instance
  let : Infinite (Σ i, unionVertices U V i) := by
    apply Infinite.of_injective (fun x : V => (⟨1, x⟩ : Σ i, unionVertices U V i))
    intro x y heq
    exact (Sigma.mk.inj heq).2.eq
  let S := Research74Sigma.sigmaGraph (unionFibers K H)
  let e : ℕ ≃ (Σ i, unionVertices U V i) := Classical.choice inferInstance
  let G : SimpleGraph ℕ := S.comap e
  let iso : G ≃g S := SimpleGraph.Iso.comap e S
  refine ⟨G, ⟨iso⟩, (chromaticNumber_congr iso).trans (union_chromatic_four K H hKχ hcol), ?_, ?_⟩
  · intro n
    exact Partial74.embedding_preserves_max iso.toEmbedding n (b n + h n)
      (union_max_le K H b h hb hh hKbound hbound n)
  · intro m
    obtain ⟨n, hn⟩ := hunbounded m
    refine ⟨n, hn.trans ((component_max_le_union_max K H n).trans ?_)⟩
    exact Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)

end Research74AdjoinFour

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74AdjoinFour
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

#print axioms Research74AdjoinFour.union_max_le
#print axioms Research74AdjoinFour.adjoin_on_nat
