import Submission.Erdos74ShiftFour
import Submission.Erdos74TriangleFreeFour
import Lean.Util.CollectAxioms

/-!
# Countable four-chromatic witnesses with arbitrary finite zero startup

For every `r`, a finite shift-graph component has chromatic number four and
all subgraphs on at most `r` vertices bipartite.  We adjoin a disjoint union
of slow odd cycles and reserve the explicit constant `explicitBound r` for
the finite component.  Thus any divergent budget at least that constant at
every size greater than `r` admits a countable four-chromatic witness whose
local deletion profile is zero through `r`, yet unbounded.  No monotonicity
of the original budget is assumed.

The explicit constant is enormous; this is not a sharp startup bound and is
not the infinite-chromatic conjecture.  The small concrete cases in the
Grötzsch and odd-girth-seven modules give far better numerical bounds.
-/

open Filter SimpleGraph Research74ShiftFour Research74AdjoinFour

namespace Research74ArbitraryStartup

/-- Slow cycles use zero budget through `r`; afterwards the finite component
    is allotted its explicit uniform deletion bound. -/
def residualBudget (r : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n ≤ r then 0 else f n - explicitBound r

lemma residualBudget_mono {r : ℕ} {f : ℕ → ℕ} (hf : Monotone f) :
    Monotone (residualBudget r f) := by
  intro a b hab
  unfold residualBudget
  split_ifs with ha hb
  · rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (hf hab) (explicitBound r)

lemma residualBudget_tendsto {r : ℕ} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (residualBudget r f) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (B + explicitBound r)
  refine ⟨max N (r+1), ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N (r+1)).trans hn
  have hnr : r < n := by have := (le_max_right N (r+1)).trans hn; omega
  have hb := hN n hnN
  simp only [residualBudget, if_neg (by omega : ¬ n ≤ r)]
  omega

lemma startup_le_tailMinorant {r : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, startup r n ≤ f n) (n : ℕ) :
    startup r n ≤ Research74Sigma.tailMinorant f n := by
  change startup r n ≤ sInf (f '' Set.Ici n)
  apply le_csInf
  · exact ⟨f n, n, by simp, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact (startup_mono r hm).trans (hf m)

lemma startup_add_residual_le {r : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, startup r n ≤ f n) (n : ℕ) :
    startup r n + residualBudget r f n ≤ f n := by
  by_cases hn : n ≤ r
  · simp [startup, residualBudget, hn]
  · have hB : explicitBound r ≤ f n := by simpa [startup, hn] using hf n
    simp only [startup, residualBudget, if_neg hn]
    omega

/-- A structural witness with a finite four-chromatic component and a family
    of odd cycles whose lengths exceed `r` and tend to infinity.  The prefix
    inequalities exhibit finite subgraphs of arbitrarily large distance. -/
theorem cycle_union_on_nat (r : ℕ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, startup r n ≤ f n) :
    ∃ (V : Type) (F : SimpleGraph V) (k : ℕ → ℕ),
      Finite V ∧ F.chromaticNumber = 4 ∧
      (∀ v : V, ∀ w : F.Walk v v, Odd w.length → 2*r+1 ≤ w.length) ∧
      (∀ A : F.Subgraph, A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n ≤ startup r n) ∧
      (∀ i, Odd (k i + 3) ∧ r < k i + 3) ∧
      Tendsto (fun i => k i + 3) atTop atTop ∧
      ∃ G : SimpleGraph ℕ,
        Nonempty (G ≃g Research74Sigma.sigmaGraph
          (unionFibers F (Research74Sigma.sigmaGraph (fun i => cycleGraph (k i + 3))))) ∧
        G.chromaticNumber = 4 ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤
          startup r n + residualBudget r (Research74Sigma.tailMinorant f) n) ∧
        (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
        (∀ m, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G
          (∑ i ∈ Finset.range m, (k i + 3))) ∧
        (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) := by
  classical
  obtain ⟨V, F, hfin, hFχ, hFodd, hFsmall, hFbudget⟩ := finite_four_with_explicit_startup r
  let : Finite V := hfin
  let g := Research74Sigma.tailMinorant f
  let h := residualBudget r g
  have hgmono : Monotone g := Research74Sigma.tailMinorant_mono f
  have hgtend : Tendsto g atTop atTop := Research74Sigma.tailMinorant_tendsto f hf
  have hgstart : ∀ n, startup r n ≤ g n := startup_le_tailMinorant hstart
  obtain ⟨k, hodd, hshare, hlength, _, _, hχ, hbudget, _, hprefix, _⟩ :=
    Research74InfiniteThree.budgeted_odd_cycle_union h (residualBudget_tendsto hgtend)
  have hlong : ∀ i, r < k i + 3 := by
    intro i
    by_contra hn
    have hsmall : k i + 3 ≤ r := by omega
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
    adjoin_on_nat F S (startup r) h (startup_mono r) (residualBudget_mono hgmono)
      hFχ hcol hFbudget hbudget hunbounded
  refine ⟨V, F, k, hfin, hFχ, hFodd, hFsmall, hFbudget,
    (fun i => ⟨hodd i, hlong i⟩), hlength, G, hiso, hGχ, hGbudget, ?_, ?_, hGlarge⟩
  · intro n
    exact ((hGbudget n).trans (startup_add_residual_le hgstart n)).trans
      (Research74Sigma.tailMinorant_le f n)
  · intro m
    let n := ∑ i ∈ Finset.range m, (k i + 3)
    let iso := Classical.choice hiso
    have hback := Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)
    exact ((hprefix m).trans (component_max_le_union_max F S n)).trans hback

/-- In any graph with all finite subgraphs of size at most `r` bipartite,
    every odd closed walk has length greater than `r`.  For a nonempty closed
    walk, its repeated start/end vertex shows that its support has at most
    `length` distinct vertices. -/
theorem odd_walk_gt_of_small_bipartite {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (hsmall : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite)
    (v : V) (w : G.Walk v v) (hodd : Odd w.length) : r < w.length := by
  classical
  by_contra hn
  have hlen : w.length ≤ r := by omega
  have hnotnil : ¬ w.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hend : v ∈ w.support.tail := w.end_mem_tail_support hnotnil
  have hsupp : v :: w.support.tail = w.support := by
    simpa using List.cons_head_tail w.support_ne_nil
  have hset : w.support.toFinset = w.support.tail.toFinset := by
    rw [← hsupp, List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr hend)
  have htail : w.support.tail.length = w.length := by
    have h := w.length_support
    rw [← hsupp, List.length_cons] at h
    omega
  have hv : w.toSubgraph.verts = (w.support.toFinset : Set V) := by
    ext x
    simp
  have hfin : w.toSubgraph.verts.Finite := by
    rw [hv]
    exact Finset.finite_toSet _
  have hcard : w.toSubgraph.verts.ncard ≤ r := by
    rw [hv, Set.ncard_coe_finset, hset]
    calc
      _ ≤ w.support.tail.length := List.toFinset_card_le w.support.tail
      _ = w.length := htail
      _ ≤ r := hlen
  have hbip := hsmall w.toSubgraph hfin hcard
  have heven : Even w.mapToSubgraph.length :=
    SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip
      ⟨v, w.start_mem_verts_toSubgraph⟩ w.mapToSubgraph
  have hlength : w.mapToSubgraph.length = w.length := by
    have h := congrArg SimpleGraph.Walk.length w.map_mapToSubgraph_hom
    rw [SimpleGraph.Walk.length_map] at h
    exact h
  rw [hlength] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- For any prescribed finite zero startup, construct a countable graph with
    chromatic number exactly four, no odd closed walk of length at most `r`,
    finite-subgraph deletion bounds, and unbounded local distances. -/
theorem four_chromatic_with_arbitrary_startup_on_nat (r : ℕ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, startup r n ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → r < w.length) ∧
      (3 ≤ r → G.CliqueFree 3) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨V, F, k, _, _, _, _, _, _, _, G, _, hχ, hlocal, hbudget, _, hunbounded⟩ :=
    cycle_union_on_nat r f hf hstart
  have hzero : ∀ n, n ≤ r →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro n hn
    apply Nat.eq_zero_of_le_zero
    simpa [startup, residualBudget, hn] using hlocal n
  have hsmall : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite := by
    intro A hfin hcard
    apply (Partial74.finite_min_eq_zero_iff A hfin).mp
    apply Nat.eq_zero_of_le_zero
    have h := Partial74.min_le_max A hfin
    rw [hzero A.verts.ncard hcard] at h
    exact h
  refine ⟨G, hχ, ?_, ?_, hzero, hsmall, hbudget, ?_, hunbounded,
    Research74InfiniteFour.unbounded_profile_no_finite_bipartization G hunbounded⟩
  · intro v w hodd
    exact odd_walk_gt_of_small_bipartite G r hsmall v w hodd
  · intro hr
    exact Research74TriangleFreeFour.triangle_free_of_max_three_zero G (hzero 3 hr)
  · intro A hfin
    exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
      (hbudget A.verts.ncard) A rfl hfin

/-- A simple sufficient condition on the original, possibly nonmonotone
    budget: it is at least the explicit constant beyond `r`. -/
lemma startup_le_of_explicit_bound (r : ℕ) {f : ℕ → ℕ}
    (hf : ∀ n, r < n → explicitBound r ≤ f n) : ∀ n, startup r n ≤ f n := by
  intro n
  by_cases hn : n ≤ r
  · simp [startup, hn]
  · simpa [startup, hn] using hf n (by omega)

/-- The explicit-threshold version of the arbitrary-startup theorem. -/
theorem four_chromatic_of_explicit_bound (r : ℕ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hbound : ∀ n, r < n → explicitBound r ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → r < w.length) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨G, hχ, hodd, _, hzero, _, hbudget, _, hunbounded, hnobip⟩ :=
    four_chromatic_with_arbitrary_startup_on_nat r f hf (startup_le_of_explicit_bound r hbound)
  exact ⟨G, hχ, hodd, hzero, hbudget, hunbounded, hnobip⟩

end Research74ArbitraryStartup

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74ArbitraryStartup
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

#print axioms Research74ArbitraryStartup.cycle_union_on_nat
#print axioms Research74ArbitraryStartup.odd_walk_gt_of_small_bipartite
#print axioms Research74ArbitraryStartup.four_chromatic_with_arbitrary_startup_on_nat
#print axioms Research74ArbitraryStartup.four_chromatic_of_explicit_bound
