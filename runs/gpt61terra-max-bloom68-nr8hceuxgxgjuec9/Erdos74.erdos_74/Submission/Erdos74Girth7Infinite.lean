import Submission.Erdos74Girth7
import Submission.Erdos74AdjoinFour
import Submission.Erdos74TriangleFreeFour
import Lean.Util.CollectAxioms

/-!
# Four-chromatic countable witnesses of odd girth seven

We adjoin the 22-vertex layered Mycielski graph to a disjoint union of slow
odd cycles.  For a divergent, possibly nonmonotone budget which is at least
six from size seven onward, the resulting graph has chromatic number four,
odd girth exactly seven, a zero local deletion profile through size six,
finite-subgraph deletion bounds, and an unbounded profile.  This is a partial
result, not the infinite-chromatic conjecture or an arbitrary-odd-girth result.
-/

open Filter SimpleGraph Research74Girth7 Research74AdjoinFour

namespace Research74Girth7Infinite

/-- Reserve all sizes through 22 for the finite component, and six units
    thereafter for its global bipartization. -/
def residualBudget (f : ℕ → ℕ) (n : ℕ) : ℕ := if n < 23 then 0 else f n - 6

lemma residualBudget_mono {f : ℕ → ℕ} (hf : Monotone f) :
    Monotone (residualBudget f) := by
  intro a b hab
  unfold residualBudget
  split_ifs with ha hb
  · rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (hf hab) 6

lemma residualBudget_tendsto {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (residualBudget f) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (B + 6)
  refine ⟨max N 23, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N 23).trans hn
  have hn23 : 23 ≤ n := (le_max_right N 23).trans hn
  have hb := hN n hnN
  simp only [residualBudget, if_neg (by omega : ¬ n < 23)]
  omega

/-- A monotone pointwise lower bound survives taking the tail minorant. -/
lemma budget7_le_tailMinorant {f : ℕ → ℕ}
    (hf : ∀ n, budget7 n ≤ f n) (n : ℕ) :
    budget7 n ≤ Research74Sigma.tailMinorant f n := by
  change budget7 n ≤ sInf (f '' Set.Ici n)
  apply le_csInf
  · exact ⟨f n, n, by simp, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact (budget7_mono hm).trans (hf m)

lemma budget7_add_residual_le {f : ℕ → ℕ}
    (hf : ∀ n, budget7 n ≤ f n) (n : ℕ) :
    budget7 n + residualBudget f n ≤ f n := by
  by_cases hn : n < 23
  · simpa [residualBudget, hn] using hf n
  · have hp : budget7 n = 6 := by
      simp [budget7, show ¬ n < 7 by omega]
    have hsix : 6 ≤ f n := by simpa [hp] using hf n
    simp only [residualBudget, if_neg hn, hp]
    omega

/-- A structural witness: the auxiliary cycles are all odd, have lengths at
    least 23, and tend to infinity.  The explicit lower bounds arise from
    finite prefixes of these cycles. -/
theorem four_chromatic_cycle_union_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, budget7 n ≤ f n) :
    ∃ k : ℕ → ℕ,
      (∀ i, Odd (k i + 3) ∧ 23 ≤ k i + 3) ∧
      Tendsto (fun i => k i + 3) atTop atTop ∧
      ∃ G : SimpleGraph ℕ,
        Nonempty (G ≃g Research74Sigma.sigmaGraph
          (unionFibers F7 (Research74Sigma.sigmaGraph (fun i => cycleGraph (k i + 3))))) ∧
        G.chromaticNumber = 4 ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤
          budget7 n + residualBudget (Research74Sigma.tailMinorant f) n) ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
        (∀ m, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G
          (∑ i ∈ Finset.range m, (k i + 3))) ∧
        (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  let g := Research74Sigma.tailMinorant f
  let h := residualBudget g
  have hgmono : Monotone g := Research74Sigma.tailMinorant_mono f
  have hgtend : Tendsto g atTop atTop := Research74Sigma.tailMinorant_tendsto f hf
  have hgstart : ∀ n, budget7 n ≤ g n := budget7_le_tailMinorant hstart
  obtain ⟨k, hodd, hshare, hlength, _, _, hχ, hbudget, _, hprefix, _⟩ :=
    Research74InfiniteThree.budgeted_odd_cycle_union h (residualBudget_tendsto hgtend)
  have hlong : ∀ i, 23 ≤ k i + 3 := by
    intro i
    by_contra hn
    have hsmall : k i + 3 < 23 := by omega
    have hzero : Research74Sigma.tailMinorant h (k i + 3) = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        Research74Sigma.tailMinorant h (k i + 3) ≤ h (k i + 3) :=
          Research74Sigma.tailMinorant_le h (k i + 3)
        _ = 0 := by simp [h, residualBudget, hsmall]
    have hbound := hshare i (k i + 3)
    rw [Partial74.odd_cycle_max_eq_one (k i) (hodd i), hzero] at hbound
    simp at hbound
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
    adjoin_on_nat F7 S budget7 h budget7_mono (residualBudget_mono hgmono)
      chromatic_four hcol max_le_budget hbudget hunbounded
  refine ⟨k, (fun i => ⟨hodd i, hlong i⟩), hlength, G, hiso, hGχ, hGbudget, ?_, ?_, hGlarge⟩
  · intro n
    exact ((hGbudget n).trans (budget7_add_residual_le hgstart n)).trans
      (Research74Sigma.tailMinorant_le f n)
  · intro m
    let n := ∑ i ∈ Finset.range m, (k i + 3)
    let iso := Classical.choice hiso
    have hback := Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)
    exact ((hprefix m).trans (component_max_le_union_max F7 S n)).trans hback

/-- A countable graph of chromatic number four and odd girth exactly seven,
    with bounded finite-subgraph bipartizations and unbounded local distances.
    The quantified closed-walk condition is stronger than just forbidding
    odd cycles of length three or five. -/
theorem odd_girth_seven_with_finite_bipartizations_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, budget7 n ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      Nonempty (F7 ↪g G) ∧ Nonempty (cycleGraph 7 ↪g G) ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 7 ≤ w.length) ∧
      (∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 7) ∧
      (∀ n, n ≤ 22 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ budget7 n) ∧
      (∀ n, n ≤ 6 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 6 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  classical
  obtain ⟨k, _, _, G, hiso, hχ, hlocal, hbudget, _, hunbounded⟩ :=
    four_chromatic_cycle_union_on_nat f hf hstart
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  let S := Research74Sigma.sigmaGraph H
  let iso := Classical.choice hiso
  let emb : F7 ↪g G := iso.symm.toEmbedding.comp
    (Research74Sigma.sigmaEmbedding (unionFibers F7 S) 0)
  let e : cycleGraph 7 ↪g G := emb.comp heptagonEmbedding
  have hsmall : ∀ n, n ≤ 22 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ budget7 n := by
    intro n hn
    simpa [residualBudget, show n < 23 by omega] using hlocal n
  have hzero : ∀ n, n ≤ 6 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro n hn
    apply Nat.eq_zero_of_le_zero
    simpa [budget7, show n < 7 by omega] using hsmall n (by omega)
  have hsmallgraph : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 6 →
      A.coe.IsBipartite := by
    intro A hfin hcard
    apply (Partial74.finite_min_eq_zero_iff A hfin).mp
    apply Nat.eq_zero_of_le_zero
    have h := Partial74.min_le_max A hfin
    rw [hzero A.verts.ncard hcard] at h
    exact h
  have hshort : ∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 7 ≤ w.length := by
    intro v w ho
    exact no_short_odd_walk_of_small_subgraphs G hsmallgraph v w ho
  have hcycle : ∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 7 := by
    refine ⟨e.toHom (0 : Fin 7), (cycleGraph.cycle 4).map e.toHom, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective e.injective).mpr
        cycleGraph.isCycle_cycle
    · rw [SimpleGraph.Walk.length_map, cycleGraph.length_cycle]
  refine ⟨G, hχ, Research74TriangleFreeFour.triangle_free_of_max_three_zero G
    (hzero 3 (by decide)), ⟨emb⟩, ⟨e⟩, hshort, hcycle, hsmall, hzero,
    hsmallgraph, hbudget, ?_, hunbounded,
    Research74InfiniteFour.unbounded_profile_no_finite_bipartization G hunbounded⟩
  intro A hfin
  exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
    (hbudget A.verts.ncard) A rfl hfin

/-- A simple condition, allowing arbitrary values before seven and no
    monotonicity: every budget value from size seven onward is at least six. -/
lemma budget7_le_of_six_from_seven {f : ℕ → ℕ}
    (hf : ∀ n, 7 ≤ n → 6 ≤ f n) : ∀ n, budget7 n ≤ f n := by
  intro n
  by_cases hn : n < 7
  · simp [budget7, hn]
  · simpa [budget7, hn] using hf n (by omega)

/-- In particular, the zero-through-six startup is compatible with the
    countable construction for every divergent budget bounded below by six
    from size seven. -/
theorem odd_girth_seven_of_six_from_seven (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (h7 : ∀ n, 7 ≤ n → 6 ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 7 ≤ w.length) ∧
      (∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 7) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 6 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨G, hχ, _, _, _, hshort, hcycle, _, _, hsmall, hbudget, _, hunbounded, hnobip⟩ :=
    odd_girth_seven_with_finite_bipartizations_on_nat f hf
      (budget7_le_of_six_from_seven h7)
  exact ⟨G, hχ, hshort, hcycle, hsmall, hbudget, hunbounded, hnobip⟩

/-- A concrete divergent nonmonotone budget with six initial zeros. -/
def nonmonotoneExample (n : ℕ) : ℕ :=
  if n < 7 then 0 else if n = 7 then 7 else if n = 8 then 6 else n

lemma nonmonotoneExample_initial_zero (n : ℕ) (hn : n ≤ 6) :
    nonmonotoneExample n = 0 := by
  simp [nonmonotoneExample, show n < 7 by omega]

lemma nonmonotoneExample_not_mono : ¬ Monotone nonmonotoneExample := by
  intro h
  have hh := h (show 7 ≤ 8 by decide)
  norm_num [nonmonotoneExample] at hh

lemma nonmonotoneExample_startup : ∀ n, budget7 n ≤ nonmonotoneExample n := by
  intro n
  unfold budget7 nonmonotoneExample
  split_ifs <;> omega

lemma nonmonotoneExample_tendsto : Tendsto nonmonotoneExample atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  refine ⟨max B 9, ?_⟩
  intro n hn
  have hnB : B ≤ n := (le_max_left B 9).trans hn
  have hn9 : 9 ≤ n := (le_max_right B 9).trans hn
  simpa [nonmonotoneExample, show ¬ n < 7 by omega,
    show n ≠ 7 by omega, show n ≠ 8 by omega] using hnB

end Research74Girth7Infinite

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74Girth7Infinite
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

#print axioms Research74Girth7Infinite.four_chromatic_cycle_union_on_nat
#print axioms Research74Girth7Infinite.odd_girth_seven_with_finite_bipartizations_on_nat
#print axioms Research74Girth7Infinite.odd_girth_seven_of_six_from_seven
