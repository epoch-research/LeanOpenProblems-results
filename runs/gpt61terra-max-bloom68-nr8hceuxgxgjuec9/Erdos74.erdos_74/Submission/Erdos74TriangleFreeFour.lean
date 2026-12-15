import Submission.Erdos74Grotzsch
import Lean.Util.CollectAxioms

/-!
# A triangle-free, countable, four-chromatic startup for Erdős 74

Adjoin the explicit eleven-vertex graph from `Erdos74Grotzsch` to a disjoint
union of sufficiently slow odd cycles.  This is an unconditional
four-chromatic partial result, **not** the infinite-chromatic conjecture.
The budget assumptions below are explicit; in particular they allow a budget
which is zero through size four.  The budget need not be monotone.
-/

open Filter SimpleGraph

namespace Research74TriangleFreeFour

open Research74Grotzsch

/-- Reserve the first twelve sizes for the finite component and reserve four
    units afterwards.  Slow cycles are chosen using this residual budget. -/
def residualBudget (f : ℕ → ℕ) (n : ℕ) : ℕ := if n < 12 then 0 else f n - 4

lemma residualBudget_mono {f : ℕ → ℕ} (hf : Monotone f) :
    Monotone (residualBudget f) := by
  intro a b hab
  unfold residualBudget
  split_ifs with ha hb
  · rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (hf hab) 4

lemma residualBudget_tendsto {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (residualBudget f) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (B + 4)
  refine ⟨max N 12, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N 12).trans hn
  have hn12 : 12 ≤ n := (le_max_right N 12).trans hn
  have hb := hN n hnN
  simp only [residualBudget, if_neg (by omega : ¬ n < 12)]
  omega

/-- Pointwise domination of the monotone finite-graph budget survives taking
    the tail minorant, even when the original divergent budget is not monotone. -/
lemma startup_le_tailMinorant {f : ℕ → ℕ}
    (hf : ∀ n, startupBudget n ≤ f n) (n : ℕ) :
    startupBudget n ≤ Research74Sigma.tailMinorant f n := by
  change startupBudget n ≤ sInf (f '' Set.Ici n)
  apply le_csInf
  · exact ⟨f n, n, by simp, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact (startupBudget_mono hm).trans (hf m)

lemma startup_add_residual_le {f : ℕ → ℕ}
    (hf : ∀ n, startupBudget n ≤ f n) (n : ℕ) :
    startupBudget n + residualBudget f n ≤ f n := by
  by_cases hn : n < 12
  · simpa [residualBudget, hn] using hf n
  · have hp : startupBudget n = 4 := by
      simp [startupBudget, show ¬ n < 5 by omega, show ¬ n < 8 by omega,
        show ¬ n < 10 by omega, show ¬ n < 11 by omega]
    have hfour : 4 ≤ f n := by simpa [hp] using hf n
    simp only [residualBudget, if_neg hn, hp]
    omega

/-- Two nonempty fibers: the explicit finite graph and an arbitrary graph. -/
def unionVertices (V : Type) : ℕ → Type
  | 0 => Fin 11
  | 1 => V
  | _ + 2 => Empty

def unionFibers {V : Type} (H : SimpleGraph V) : ∀ i, SimpleGraph (unionVertices V i)
  | 0 => F
  | 1 => H
  | _ + 2 => ⊥

def unionBudget (h : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => startupBudget
  | 1 => h
  | _ + 2 => fun _ => 0

lemma unionBudget_mono {h : ℕ → ℕ} (hh : Monotone h) (i : ℕ) :
    Monotone (unionBudget h i) := by
  cases i with
  | zero => exact startupBudget_mono
  | succ i =>
    cases i with
    | zero => exact hh
    | succ i => exact monotone_const

lemma unionBudget_sum_le (h : ℕ → ℕ) (t : Finset ℕ) (n : ℕ) :
    (∑ i ∈ t, unionBudget h i n) ≤ startupBudget n + h n := by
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
    _ = startupBudget n + h n := by simp [unionBudget]

/-- The deletion-distance profile of the two-component union is bounded by
    the sum of its monotone component budgets. -/
theorem union_max_le {V : Type} (H : SimpleGraph V) (h : ℕ → ℕ)
    (hh : Monotone h)
    (hH : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n) :
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (Research74Sigma.sigmaGraph (unionFibers H)) n ≤ startupBudget n + h n := by
  classical
  apply Research74Sigma.sigmaGraph_maxDist_le_of_component_budgets
    (unionFibers H) (unionBudget h) (fun n => startupBudget n + h n)
  · exact unionBudget_mono hh
  · intro i B hfin
    cases i with
    | zero =>
      exact (Partial74.max_bound_iff F B.verts.ncard
        (startupBudget B.verts.ncard)).mp (max_le_startupBudget B.verts.ncard) B rfl hfin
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

theorem union_chromatic_four {V : Type} (H : SimpleGraph V) (hH : H.Colorable 4) :
    (Research74Sigma.sigmaGraph (unionFibers H)).chromaticNumber = 4 := by
  apply le_antisymm
  · apply (Research74InfiniteThree.sigmaGraph_colorable (unionFibers H) 4 ?_).chromaticNumber_le
    intro i
    cases i with
    | zero => exact colorable_four
    | succ i =>
      cases i with
      | zero => exact hH
      | succ i =>
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 4)) ?_⟩
        intro x y hxy
        exact Empty.elim x
  · rw [← chromatic_four]
    exact chromaticNumber_mono_of_hom (Research74Sigma.sigmaHom (unionFibers H) 0)

lemma component_max_le_union_max {V : Type} (H : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph (unionFibers H)) n := by
  exact Partial74.embedding_preserves_max (Research74Sigma.sigmaEmbedding (unionFibers H) 1)
    n _ (le_refl _)

/-- The two-component union can be reindexed by `ℕ` without changing its
    chromatic number or local distances. -/
theorem adjoin_F_on_nat {V : Type} [Countable V] [Infinite V]
    (H : SimpleGraph V) (h : ℕ → ℕ) (hh : Monotone h)
    (hcol : H.Colorable 4)
    (hbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ h n)
    (hunbounded : ∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n) :
    ∃ G : SimpleGraph ℕ,
      Nonempty (G ≃g Research74Sigma.sigmaGraph (unionFibers H)) ∧
      G.chromaticNumber = 4 ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ startupBudget n + h n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let : ∀ i, Countable (unionVertices V i) := by
    intro i
    cases i with
    | zero =>
      change Countable (Fin 11)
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
    exact Partial74.embedding_preserves_max iso.toEmbedding n (startupBudget n + h n)
      (union_max_le H h hh hbound n)
  · intro m
    obtain ⟨n, hn⟩ := hunbounded m
    refine ⟨n, hn.trans ((component_max_le_union_max H n).trans ?_)⟩
    exact Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)

/-- A structural witness: the chosen cycles are all odd, have length at least
    thirteen, and tend to infinity.  Its finite-subgraph profile is bounded by
    the original (possibly nonmonotone) budget.  Prefixes of the cycle family
    give the displayed explicit lower bounds and make the profile unbounded. -/
theorem four_chromatic_cycle_union_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, startupBudget n ≤ f n) :
    ∃ k : ℕ → ℕ,
      (∀ i, Odd (k i + 3) ∧ 13 ≤ k i + 3) ∧
      Tendsto (fun i => k i + 3) atTop atTop ∧
      ∃ G : SimpleGraph ℕ,
        Nonempty (G ≃g Research74Sigma.sigmaGraph
          (unionFibers (Research74Sigma.sigmaGraph (fun i => cycleGraph (k i + 3))))) ∧
        G.chromaticNumber = 4 ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤
          startupBudget n + residualBudget (Research74Sigma.tailMinorant f) n) ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
        (∀ m, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G
          (∑ i ∈ Finset.range m, (k i + 3))) ∧
        (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let g := Research74Sigma.tailMinorant f
  let h := residualBudget g
  have hgmono : Monotone g := Research74Sigma.tailMinorant_mono f
  have hgtend : Tendsto g atTop atTop := Research74Sigma.tailMinorant_tendsto f hf
  have hgstart : ∀ n, startupBudget n ≤ g n := startup_le_tailMinorant hstart
  obtain ⟨k, hodd, hshare, hlength, _, _, hχ, hbudget, _, hprefix, _⟩ :=
    Research74InfiniteThree.budgeted_odd_cycle_union h (residualBudget_tendsto hgtend)
  have hlong : ∀ i, 13 ≤ k i + 3 := by
    intro i
    have h12 : 12 ≤ k i + 3 := by
      by_contra hn
      have hsmall : k i + 3 < 12 := by omega
      have hzero : Research74Sigma.tailMinorant h (k i + 3) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc
          Research74Sigma.tailMinorant h (k i + 3) ≤ h (k i + 3) :=
            Research74Sigma.tailMinorant_le h (k i + 3)
          _ = 0 := by simp [h, residualBudget, hsmall]
      have hbound := hshare i (k i + 3)
      rw [Partial74.odd_cycle_max_eq_one (k i) (hodd i), hzero] at hbound
      simp at hbound
    obtain ⟨j, hj⟩ := hodd i
    omega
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
    adjoin_F_on_nat S h (residualBudget_mono hgmono) hcol hbudget hunbounded
  refine ⟨k, (fun i => ⟨hodd i, hlong i⟩), hlength, G, hiso, hGχ, hGbudget, ?_, ?_, hGlarge⟩
  · intro n
    exact ((hGbudget n).trans (startup_add_residual_le hgstart n)).trans
      (Research74Sigma.tailMinorant_le f n)
  · intro m
    let n := ∑ i ∈ Finset.range m, (k i + 3)
    let iso := Classical.choice hiso
    have hback := Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)
    exact ((hprefix m).trans (component_max_le_union_max S n)).trans hback

/-- A zero size-three profile excludes triangles. -/
lemma triangle_free_of_max_three_zero {V : Type*} (G : SimpleGraph V)
    (hz : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G 3 = 0) :
    G.CliqueFree 3 := by
  by_contra hnot
  let e := SimpleGraph.topEmbeddingOfNotCliqueFree (G := G) hnot
  have h := Partial74.embedding_preserves_max e 3 0 (by rw [hz])
  have htri : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (⊤ : SimpleGraph (Fin 3)) 3 = 1 := by
    rw [← cycleGraph_three_eq_top]
    simpa using Partial74.odd_cycle_max_eq_one 0 (by decide)
  rw [htri] at h
  omega

/-- Convenient explicit assumptions for a monotone budget: 1 from size 5,
    2 from size 8, 3 from size 10, and 4 from size 11. -/
lemma startup_le_of_thresholds {f : ℕ → ℕ} (hf : Monotone f)
    (h5 : 1 ≤ f 5) (h8 : 2 ≤ f 8) (h10 : 3 ≤ f 10) (h11 : 4 ≤ f 11) :
    ∀ n, startupBudget n ≤ f n := by
  intro n
  unfold startupBudget
  split_ifs with hs5 hs8 hs10 hs11
  · exact Nat.zero_le _
  · exact h5.trans (hf (by omega))
  · exact h8.trans (hf (by omega))
  · exact h10.trans (hf (by omega))
  · exact h11.trans (hf (by omega))

/-- The cruder but especially simple nonmonotone condition `f n ≥ 4` for
    every `n ≥ 5` also dominates the finite startup budget. -/
lemma startup_le_of_four_from_five {f : ℕ → ℕ}
    (hf : ∀ n, 5 ≤ n → 4 ≤ f n) : ∀ n, startupBudget n ≤ f n := by
  intro n
  by_cases hn : n < 5
  · simp [startupBudget, hn]
  · have hh := hf n (by omega)
    unfold startupBudget
    split_ifs <;> omega

/-- An unconditional witness theorem for a specified divergent budget.  The
    witness is triangle-free, has chromatic number exactly four, every
    subgraph on at most four vertices is bipartite, every finite subgraph has
    a finite bipartizing edge set within its budget, and the optimal local
    distances are nevertheless unbounded. -/
theorem four_chromatic_with_finite_bipartizations_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, startupBudget n ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      (∀ n, n ≤ 11 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ startupBudget n) ∧
      (∀ n, n ≤ 4 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 4 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨k, _, _, G, _, hχ, hlocal, hbudget, _, hunbounded⟩ :=
    four_chromatic_cycle_union_on_nat f hf hstart
  have hsmall : ∀ n, n ≤ 11 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ startupBudget n := by
    intro n hn
    simpa [residualBudget, show n < 12 by omega] using hlocal n
  have hzero : ∀ n, n ≤ 4 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro n hn
    apply Nat.eq_zero_of_le_zero
    simpa [startupBudget, show n < 5 by omega] using hsmall n (by omega)
  refine ⟨G, hχ, triangle_free_of_max_three_zero G (hzero 3 (by decide)), hsmall, hzero,
    ?_, hbudget, ?_, hunbounded,
    Research74InfiniteFour.unbounded_profile_no_finite_bipartization G hunbounded⟩
  · intro A hfin hcard
    apply (Partial74.finite_min_eq_zero_iff A hfin).mp
    apply Nat.eq_zero_of_le_zero
    have h := Partial74.min_le_max A hfin
    rw [hzero A.verts.ncard hcard] at h
    exact h
  · intro A hfin
    exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
      (hbudget A.verts.ncard) A rfl hfin

/-- In particular, no monotonicity assumption is needed if the budget is at
    least four from size five onward. -/
theorem four_chromatic_of_four_from_five (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (h5 : ∀ n, 5 ≤ n → 4 ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 4 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨G, hχ, htri, _, _, hsmall, hbudget, _, hunbounded, hnobip⟩ :=
    four_chromatic_with_finite_bipartizations_on_nat f hf (startup_le_of_four_from_five h5)
  exact ⟨G, hχ, htri, hsmall, hbudget, hunbounded, hnobip⟩

/-- For monotone budgets, the sharper four numerical startup thresholds
    `f 5 ≥ 1`, `f 8 ≥ 2`, `f 10 ≥ 3`, `f 11 ≥ 4` suffice. -/
theorem four_chromatic_of_monotone_thresholds (f : ℕ → ℕ) (hmono : Monotone f)
    (hf : Tendsto f atTop atTop) (h5 : 1 ≤ f 5) (h8 : 2 ≤ f 8)
    (h10 : 3 ≤ f 10) (h11 : 4 ≤ f 11) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 4 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  obtain ⟨G, hχ, htri, _, _, hsmall, hbudget, _, hunbounded, _⟩ :=
    four_chromatic_with_finite_bipartizations_on_nat f hf
      (startup_le_of_thresholds hmono h5 h8 h10 h11)
  exact ⟨G, hχ, htri, hsmall, hbudget, hunbounded⟩

/-- A concrete admissible budget with the requested four initial zeros and a
    genuine downward jump (`f 5 = 2`, `f 6 = 1`). -/
def nonmonotoneExample (n : ℕ) : ℕ :=
  if n < 5 then 0 else if n = 5 then 2 else if n = 6 then 1 else n

lemma nonmonotoneExample_initial_zero (n : ℕ) (hn : n ≤ 4) :
    nonmonotoneExample n = 0 := by
  simp [nonmonotoneExample, show n < 5 by omega]

lemma nonmonotoneExample_not_mono : ¬ Monotone nonmonotoneExample := by
  intro h
  have hh := h (show 5 ≤ 6 by decide)
  norm_num [nonmonotoneExample] at hh

lemma nonmonotoneExample_startup : ∀ n, startupBudget n ≤ nonmonotoneExample n := by
  intro n
  unfold startupBudget nonmonotoneExample
  split_ifs <;> omega

lemma nonmonotoneExample_tendsto : Tendsto nonmonotoneExample atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  refine ⟨max B 7, ?_⟩
  intro n hn
  have hnB : B ≤ n := (le_max_left B 7).trans hn
  have hn7 : 7 ≤ n := (le_max_right B 7).trans hn
  simpa [nonmonotoneExample, show ¬ n < 5 by omega,
    show n ≠ 5 by omega, show n ≠ 6 by omega] using hnB

end Research74TriangleFreeFour

/- The module imports the specification only for its definitions. -/
open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74TriangleFreeFour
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

#print axioms Research74TriangleFreeFour.four_chromatic_cycle_union_on_nat
#print axioms Research74TriangleFreeFour.four_chromatic_with_finite_bipartizations_on_nat
