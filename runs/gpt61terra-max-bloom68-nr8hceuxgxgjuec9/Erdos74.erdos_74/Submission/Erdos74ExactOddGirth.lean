import Submission.Erdos74ArbitraryStartup
import Lean.Util.CollectAxioms

/-!
# Exact prescribed odd girth for countable four-chromatic witnesses

The shift-graph construction gives a four-chromatic witness with no odd closed
walk through a specified finite size.  Adjoin one explicit odd cycle of the
next odd length, reserving one extra deletion in the budget.  This proves
exact odd girth `2*k+3` for every `k`, with zero local deletion distance
through `2*k+2` and an unbounded profile.  The sufficient threshold is
explicit but extremely large; the result remains four-chromatic, not
infinite-chromatic.
-/

open Filter SimpleGraph Research74AdjoinFour Research74ShiftFour Research74ArbitraryStartup

namespace Research74ExactOddGirth

/-- The two-fiber union has chromatic number four when its second fiber does
    and its first fiber is four-colorable. -/
lemma union_chromatic_four_right {U V : Type} (K : SimpleGraph U) (H : SimpleGraph V)
    (hK : K.Colorable 4) (hH : H.chromaticNumber = 4) :
    (Research74Sigma.sigmaGraph (unionFibers K H)).chromaticNumber = 4 := by
  apply le_antisymm
  · apply (Research74InfiniteThree.sigmaGraph_colorable (unionFibers K H) 4 ?_).chromaticNumber_le
    intro i
    cases i with
    | zero => exact hK
    | succ i =>
      cases i with
      | zero =>
        change H.Colorable 4
        apply chromaticNumber_le_iff_colorable.mp
        rw [hH]
        norm_num
      | succ i =>
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 4)) ?_⟩
        intro x y hxy
        exact Empty.elim x
  · rw [← hH]
    exact chromaticNumber_mono_of_hom (Research74Sigma.sigmaHom (unionFibers K H) 1)

/-- Reindex the union while the four-chromatic, infinite, unbounded-profile
    component is the second fiber. -/
theorem adjoin_right_on_nat {U V : Type} [Countable U] [Countable V] [Infinite V]
    (K : SimpleGraph U) (H : SimpleGraph V) (b h : ℕ → ℕ)
    (hb : Monotone b) (hh : Monotone h) (hKcol : K.Colorable 4)
    (hHχ : H.chromaticNumber = 4)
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
  refine ⟨G, ⟨iso⟩, (chromaticNumber_congr iso).trans (union_chromatic_four_right K H hKcol hHχ),
    ?_, ?_⟩
  · intro n
    exact Partial74.embedding_preserves_max iso.toEmbedding n (b n + h n)
      (union_max_le K H b h hb hh hKbound hbound n)
  · intro m
    obtain ⟨n, hn⟩ := hunbounded m
    refine ⟨n, hn.trans ((component_max_le_union_max K H n).trans ?_)⟩
    exact Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)

/-- Reserve one unit for the prescribed cycle, but retain zero budget at the
    small sizes. -/
def removeOne (r : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := if n ≤ r then 0 else f n - 1

def oneStep (r n : ℕ) : ℕ := if n ≤ r then 0 else 1

lemma oneStep_mono (r : ℕ) : Monotone (oneStep r) := by
  intro a b hab
  unfold oneStep
  split_ifs <;> omega

lemma removeOne_tendsto {r : ℕ} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (removeOne r f) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (B + 1)
  refine ⟨max N (r+1), ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N (r+1)).trans hn
  have hnr : r < n := by have := (le_max_right N (r+1)).trans hn; omega
  have hb := hN n hnN
  simp only [removeOne, if_neg (by omega : ¬ n ≤ r)]
  omega

/-- Every odd length at least three occurs as the exact odd girth of such a
    countable four-chromatic witness.  This theorem also bounds every finite
    subgraph's deletion distance by the given (possibly nonmonotone) budget. -/
theorem exact_odd_girth_on_nat (k : ℕ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop)
    (hbound : ∀ n, 2*k+3 ≤ n → explicitBound (2*k+2) + 1 ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      Nonempty (cycleGraph (2*k+3) ↪g G) ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 2*k+3 ≤ w.length) ∧
      (∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 2*k+3) ∧
      (∀ n, n ≤ 2*k+2 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 2*k+2 → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  classical
  let r := 2*k+2
  let f0 := removeOne r f
  let t := Research74Sigma.tailMinorant f0
  have hodd : Odd (2*k+3) := by
    apply Nat.odd_iff.mpr
    omega
  have hstart : ∀ n, startup r n ≤ f0 n := by
    intro n
    by_cases hn : n ≤ r
    · simp [startup, f0, removeOne, hn]
    · have hb : explicitBound r + 1 ≤ f n := hbound n (by dsimp [r] at hn; omega)
      simp only [startup, f0, removeOne, if_neg hn]
      omega
  have htend : Tendsto t atTop atTop :=
    Research74Sigma.tailMinorant_tendsto f0 (removeOne_tendsto hf)
  have htmono : Monotone t := Research74Sigma.tailMinorant_mono f0
  have htstart : ∀ n, startup r n ≤ t n := startup_le_tailMinorant hstart
  obtain ⟨H, hHχ, _, _, _, _, hHbudget, _, hHlarge, _⟩ :=
    four_chromatic_with_arbitrary_startup_on_nat r t htend htstart
  let C : SimpleGraph (Fin (2*k+3)) := cycleGraph (2*k+3)
  have hCcol : C.Colorable 4 := by
    apply Colorable.mono (by decide : 3 ≤ 4)
    apply chromaticNumber_le_iff_colorable.mp
    rw [show C.chromaticNumber = 3 from chromaticNumber_cycleGraph_of_odd _ (by omega) hodd]
    norm_num
  have hCbound : ∀ n,
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite C n ≤ oneStep r n := by
    intro n
    rw [show C = cycleGraph (2*k+3) from rfl, Partial74.odd_cycle_max_profile (2*k) n hodd]
    by_cases hn : n ≤ r
    · have hne : n ≠ 2*k+3 := by dsimp [r] at hn; omega
      simp [oneStep, hn, hne]
    · simp only [oneStep, if_neg hn]
      split_ifs <;> omega
  obtain ⟨G, hiso, hGχ, hGlocal, hGlarge⟩ :=
    adjoin_right_on_nat C H (oneStep r) t (oneStep_mono r) htmono hCcol hHχ
      hCbound hHbudget hHlarge
  let iso := Classical.choice hiso
  let emb : C ↪g G := iso.symm.toEmbedding.comp
    (Research74Sigma.sigmaEmbedding (unionFibers C H) 0)
  have ht_le (n : ℕ) : t n ≤ f0 n := Research74Sigma.tailMinorant_le f0 n
  have hzero : ∀ n, n ≤ r →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro n hn
    have htn : t n = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [f0, removeOne, hn] using ht_le n
    apply Nat.eq_zero_of_le_zero
    simpa [oneStep, hn, htn] using hGlocal n
  have hsmall : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite := by
    intro A hfin hcard
    apply (Partial74.finite_min_eq_zero_iff A hfin).mp
    apply Nat.eq_zero_of_le_zero
    have h := Partial74.min_le_max A hfin
    rw [hzero A.verts.ncard hcard] at h
    exact h
  have hshort : ∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 2*k+3 ≤ w.length := by
    intro v w hw
    have h := odd_walk_gt_of_small_bipartite G r hsmall v w hw
    dsimp [r] at h
    omega
  have hcycle : ∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 2*k+3 := by
    refine ⟨emb.toHom (0 : Fin (2*k+3)), (cycleGraph.cycle (2*k)).map emb.toHom, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective emb.injective).mpr
        cycleGraph.isCycle_cycle
    · rw [SimpleGraph.Walk.length_map, cycleGraph.length_cycle]
  have hGbudget : ∀ n,
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
    intro n
    have ht := ht_le n
    by_cases hn : n ≤ r
    · rw [hzero n hn]
      exact Nat.zero_le _
    · have hfpos : 1 ≤ f n := by
        have hb := hbound n (by dsimp [r] at hn; omega)
        omega
      have hh : oneStep r n + t n ≤ f n := by
        simp only [oneStep, if_neg hn]
        simp only [f0, removeOne, if_neg hn] at ht
        omega
      exact (hGlocal n).trans hh
  refine ⟨G, hGχ, ⟨emb⟩, hshort, hcycle, ?_, ?_, hGbudget, ?_, hGlarge,
    Research74InfiniteFour.unbounded_profile_no_finite_bipartization G hGlarge⟩
  · intro n hn
    exact hzero n hn
  · intro A hfin hcard
    exact hsmall A hfin hcard
  · intro A hfin
    exact (Partial74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
      (hGbudget A.verts.ncard) A rfl hfin

/-- An explicitly divergent budget, zero through r and with a downward jump. -/
def exampleBudget (r n : ℕ) : ℕ :=
  if n ≤ r then 0 else if n = r+1 then explicitBound r + 2
  else if n = r+2 then explicitBound r + 1 else explicitBound r + 1 + n

lemma example_initial_zero (r n : ℕ) (hn : n ≤ r) : exampleBudget r n = 0 := by
  simp [exampleBudget, hn]

lemma example_threshold (r n : ℕ) (hn : r < n) :
    explicitBound r + 1 ≤ exampleBudget r n := by
  unfold exampleBudget
  split_ifs <;> omega

lemma example_not_monotone (r : ℕ) : ¬ Monotone (exampleBudget r) := by
  intro h
  have hh := h (show r+1 ≤ r+2 by omega)
  have h1 : exampleBudget r (r+1) = explicitBound r + 2 := by
    simp [exampleBudget, show ¬ r+1 ≤ r by omega]
  have h2 : exampleBudget r (r+2) = explicitBound r + 1 := by
    simp [exampleBudget, show ¬ r+2 ≤ r by omega]
  rw [h1, h2] at hh
  omega

lemma example_tendsto (r : ℕ) : Tendsto (exampleBudget r) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  refine ⟨max B (r+3), ?_⟩
  intro n hn
  have hnB : B ≤ n := (le_max_left B (r+3)).trans hn
  have hnr : r+3 ≤ n := (le_max_right B (r+3)).trans hn
  simp only [exampleBudget, if_neg (by omega : ¬ n ≤ r),
    if_neg (by omega : n ≠ r+1), if_neg (by omega : n ≠ r+2)]
  omega

/-- Even without a prescribed budget, every odd length at least three is
    realized, and the local deletion profile is unbounded. -/
theorem exact_odd_girth_exists (k : ℕ) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → 2*k+3 ≤ w.length) ∧
      (∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 2*k+3) ∧
      (∀ n, n ≤ 2*k+2 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  obtain ⟨G, hχ, _, hlong, hcycle, hzero, _, _, _, hunbounded, hnobip⟩ :=
    exact_odd_girth_on_nat k (exampleBudget (2*k+2)) (example_tendsto _) (by
      intro n hn
      exact example_threshold _ _ (by omega))
  exact ⟨G, hχ, hlong, hcycle, hzero, hunbounded, hnobip⟩

/-- Direct form for an arbitrary specified odd girth `q ≥ 3`.  The graph
    contains an induced `q`-cycle, has no shorter odd closed walk, has zero
    local profile for every size below `q`, and positive profile at `q`. -/
theorem exact_odd_girth_for_odd (q : ℕ) (hq : 3 ≤ q) (hodd : Odd q)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hbound : ∀ n, q ≤ n → explicitBound (q-1) + 1 ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧
      Nonempty (cycleGraph q ↪g G) ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → q ≤ w.length) ∧
      (∃ v : ℕ, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = q) ∧
      (∀ n, n < q → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      1 ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G q ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard < q → A.coe.IsBipartite) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  have hdecomp : ∃ k, q = 2*k+3 := by
    obtain ⟨m, hm⟩ := hodd
    refine ⟨m-1, ?_⟩
    omega
  obtain ⟨k, rfl⟩ := hdecomp
  have hbound' : ∀ n, 2*k+3 ≤ n → explicitBound (2*k+2) + 1 ≤ f n := by
    intro n hn
    have heq : 2*k+3-1 = 2*k+2 := by omega
    simpa [heq] using hbound n hn
  obtain ⟨G, hχ, he, hlong, hcycle, hzero, hsmall, hGbudget, hdel, hlarge, hnobip⟩ :=
    exact_odd_girth_on_nat k f hf hbound'
  have hlower := Partial74.embedding_preserves_max (Classical.choice he) (2*k+3) _ (le_refl _)
  rw [Partial74.odd_cycle_max_eq_one (2*k) hodd] at hlower
  refine ⟨G, hχ, he, hlong, hcycle, ?_, hlower, ?_, hGbudget, hdel, hlarge, hnobip⟩
  · intro n hn
    exact hzero n (by omega)
  · intro A hfin hcard
    exact hsmall A hfin (by omega)

end Research74ExactOddGirth

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74ExactOddGirth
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

#print axioms Research74ExactOddGirth.adjoin_right_on_nat
#print axioms Research74ExactOddGirth.exact_odd_girth_on_nat
#print axioms Research74ExactOddGirth.exact_odd_girth_exists
#print axioms Research74ExactOddGirth.exact_odd_girth_for_odd
