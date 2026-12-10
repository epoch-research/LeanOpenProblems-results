import Submission.ShortWalkCertificate
import Submission.LayerColoring

/-!
# A divergent deletion budget forcing six-colorability

We use the linear scales `sᵢ = i` and `Lᵢ = 2 * (i + 1)`. The cutoff `Dᵢ`
dominates both `Lᵢ` and the bounded-roots bound for the radius-`i` odd-loop
neighborhood. A bounded short-walk certificate then has at most `Nᵢ` vertices.

The monotone majorant `Tᵢ = i + ∑ j ≤ i, Nⱼ` tends to infinity. Its least-index
inverse `budget` also tends to infinity, but satisfies `budget Nᵢ ≤ i`.
Consequently the finite-subgraph deletion hypothesis supplies an `i`-edge
transversal of the short odd closed walks at scale `i`. The neighborhood and
repair lemmas give three-colorable layers, which glue to a six-coloring.

All scale functions are computable. Only the budget is declared noncomputable.
The graph and its vertex type may be infinite. This module is independent of
`Submission.Spec`.
-/

namespace Erdos74Aux

open SimpleGraph

universe u

/-- The number of deleted edges allowed at scale `i`. -/
def scaleS (i : ℕ) : ℕ := i

/-- The odd-loop cutoff for the neighborhood at scale `i`. -/
def scaleL (i : ℕ) : ℕ := 2 * (i + 1)

/-- The cutoff needed to make the deleted odd-loop neighborhood bipartite. -/
def scaleD (i : ℕ) : ℕ :=
  boundedRootsBound (2 * i) (i + 2 * scaleL i) + scaleL i

/-- The maximum vertex count of the short-walk certificate at scale `i`. -/
def scaleN (i : ℕ) : ℕ := certificateBound (scaleD i) i

/-- A monotone, unbounded majorant of the certificate sizes. -/
def scaleT (i : ℕ) : ℕ := i + ∑ j ∈ Finset.range (i + 1), scaleN j

@[simp] theorem scaleS_eq (i : ℕ) : scaleS i = i := rfl

/-- Exactly the cutoff needed to repair the next layer. -/
theorem two_mul_scaleS_succ (i : ℕ) : 2 * scaleS (i + 1) = scaleL i := rfl

theorem scaleL_le_scaleD (i : ℕ) : scaleL i ≤ scaleD i := by
  unfold scaleD
  omega

theorem boundedRootsBound_le_scaleD (i : ℕ) :
    boundedRootsBound (2 * i) (i + 2 * scaleL i) ≤ scaleD i := by
  unfold scaleD
  omega

theorem scaleL_monotone : Monotone scaleL := by
  intro i j hij
  dsimp only [scaleL]
  omega

theorem scaleL_unbounded (n : ℕ) : ∃ i, n ≤ scaleL i := by
  exact ⟨n, by dsimp only [scaleL]; omega⟩

theorem scaleT_monotone : Monotone scaleT := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [scaleT, Finset.sum_range_succ]
  omega

theorem le_scaleT (i : ℕ) : i ≤ scaleT i := by
  unfold scaleT
  omega

theorem scaleN_le_scaleT (i : ℕ) : scaleN i ≤ scaleT i := by
  simp only [scaleT, Finset.sum_range_succ]
  omega

theorem exists_le_scaleT (n : ℕ) : ∃ i, n ≤ scaleT i :=
  ⟨n, le_scaleT n⟩

/-- The least scale whose majorant reaches `n`. -/
noncomputable def budget (n : ℕ) : ℕ := Nat.find (exists_le_scaleT n)

theorem budget_spec (n : ℕ) : n ≤ scaleT (budget n) :=
  Nat.find_spec (exists_le_scaleT n)

theorem budget_le_of_le_scaleT {n i : ℕ} (h : n ≤ scaleT i) : budget n ≤ i :=
  Nat.find_min' (exists_le_scaleT n) h

theorem budget_monotone : Monotone budget := by
  intro n m hnm
  exact budget_le_of_le_scaleT (hnm.trans (budget_spec m))

/-- Passing a fixed majorant forces the inverse index to pass that scale. -/
theorem lt_budget_of_scaleT_lt {n k : ℕ} (h : scaleT k < n) : k < budget n := by
  by_contra! hle
  exact (not_le_of_gt h) ((budget_spec n).trans (scaleT_monotone hle))

/-- The concrete deletion budget diverges, however slowly its scales grow. -/
theorem budget_tendsto : Filter.Tendsto budget Filter.atTop Filter.atTop := by
  apply budget_monotone.tendsto_atTop_atTop
  intro k
  exact ⟨scaleT k + 1, (lt_budget_of_scaleT_lt (Nat.lt_succ_self _)).le⟩

/-- The budget at a certificate size never exceeds the scale's edge allowance. -/
theorem budget_scaleN_le (i : ℕ) : budget (scaleN i) ≤ i :=
  budget_le_of_le_scaleT (scaleN_le_scaleT i)

/-- Every finite-vertex subgraph can be made bipartite within budget. The finite
set of deleted pairs need not be a subset of the subgraph's edge set. -/
def HasBudget {V : Type u} (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite →
    ∃ E : Finset (Sym2 V), E.card ≤ f A.verts.ncard ∧
      (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite

/-- Mapping a surviving walk back to the original graph preserves its edges,
which are disjoint from the finite deletion set. -/
theorem disjoint_mapLe_deleteEdges_walk
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    {x y : V} (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x y) :
    Disjoint E (p.mapLe (G.deleteEdges_le (E : Set (Sym2 V)))).edges.toFinset := by
  rw [Walk.edges_mapLe_eq_edges]
  apply Finset.disjoint_left.mpr
  intro e heE hep
  have he := p.edges_subset_edgeSet (List.mem_toFinset.mp hep)
  rw [edgeSet_deleteEdges] at he
  exact he.2 heE

/-- Contraposition of the bounded-certificate theorem: a small budget on the
certificate size gives a finite edge set destroying all short odd closed walks.
Only the certificate subgraph is finite, not the ambient graph. -/
theorem exists_short_oddWalk_transversal_of_hasBudget
    {V : Type u} (G : SimpleGraph V) {f : ℕ → ℕ}
    (hbudget : HasBudget G f) (hmono : Monotone f) (D k : ℕ)
    (hbound : f (certificateBound D k) ≤ k) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
        p.length ≤ D → ¬ Odd p.length := by
  classical
  by_contra! hmiss
  obtain ⟨A, _, hfinite, hcard, hbad⟩ :=
    exists_bounded_nonbipartizable_subgraph G D k (by
      intro E hE
      obtain ⟨x, p, hlen, hodd⟩ := hmiss E hE
      refine ⟨x, p.mapLe (G.deleteEdges_le (E : Set (Sym2 V))), ?_, ?_,
        disjoint_mapLe_deleteEdges_walk G E p⟩
      · simpa only [Walk.length_mapLe] using hodd
      · simpa only [Walk.length_mapLe] using hlen)
  obtain ⟨E, hE, hdel⟩ := hbudget A hfinite
  exact hbad E (hE.trans ((hmono hcard).trans hbound)) hdel

/-- Any monotone deletion budget with the prescribed scale bounds forces six
colors. This separates the graph argument from the concrete inverse construction. -/
theorem colorable_six_of_hasBudget_of_scale_bounds
    {V : Type u} (G : SimpleGraph V) {f : ℕ → ℕ}
    (hbudget : HasBudget G f) (hmono : Monotone f)
    (hscale : ∀ i, f (scaleN i) ≤ i) : G.Colorable 6 := by
  let X : ℕ → Set V := fun i => oddLoopNeighborhood G (scaleL i) i
  apply colorable_six_of_oddLoopNeighborhood_layers G scaleL
    scaleL_monotone scaleL_unbounded
  intro i
  obtain ⟨E, hE, hnoOdd⟩ := exists_short_oddWalk_transversal_of_hasBudget
    G hbudget hmono (scaleD i) i (hscale i)
  have hdel : ((G.deleteEdges (E : Set (Sym2 V))).induce (X i)).IsBipartite :=
    isBipartite_deleteEdges_induce_oddLoopNeighborhood G E i (scaleL i) i (scaleD i)
      hE (scaleL_le_scaleD i) (boundedRootsBound_le_scaleD i) hnoOdd
  have hdelLayer :
      ((G.deleteEdges (E : Set (Sym2 V))).induce (layer X i)).IsBipartite :=
    Colorable.of_hom
      ((G.deleteEdges (E : Set (Sym2 V))).induceHomOfLE (layer_subset X i)).toHom hdel
  change (G.induce (layer X i)).Colorable 3
  cases i with
  | zero =>
      exact colorable_add_two_induce_of_deleteEdges G (layer X 0) E 1
        (hE.trans (by decide)) hdelLayer
  | succ i =>
      apply colorable_three_induce_of_deleteEdges_of_no_short_odd_closedWalk
        G (layer X (i + 1)) E (i + 1) hE hdelLayer
      exact no_short_odd_closedWalk_oddLoopNeighborhood_layer_succ
        G scaleL i (2 * (i + 1)) le_rfl

/-- The concrete divergent budget forces six-colorability for every simple graph,
including graphs with an infinite vertex type. -/
theorem colorable_six_of_hasBudget
    {V : Type u} (G : SimpleGraph V) (h : HasBudget G budget) : G.Colorable 6 :=
  colorable_six_of_hasBudget_of_scale_bounds G h budget_monotone budget_scaleN_le

end Erdos74Aux
