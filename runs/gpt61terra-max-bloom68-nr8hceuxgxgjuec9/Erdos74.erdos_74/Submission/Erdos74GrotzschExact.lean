import Submission.Erdos74GrotzschCertificate
import Submission.Erdos74TriangleFreeFour
import Lean.Util.CollectAxioms

/-!
# Sharp startup profile for the triangle-free four-chromatic witness

We prove that the displayed edge table is exactly the Mycielskian of the
pentagon, and that the finite deletion-distance bound is sharp at each size.
We then transfer the exact initial profile to the countable slow-cycle union.
The finite certificates are kernel-reduced `decide` proofs from the imported
certificate module; none of the conjectural statements in Spec is invoked.
-/

open Filter SimpleGraph Research74Grotzsch Research74GrotzschCertificate

namespace Research74GrotzschExact

/-- Base vertices of the pentagon. -/
def base (i : Fin 5) : Fin 11 := ⟨i.val, by omega⟩
def shadow (i : Fin 5) : Fin 11 := ⟨i.val + 5, by omega⟩
def apex : Fin 11 := 10

lemma base_edges : ∀ i j : Fin 5,
    F.Adj (base i) (base j) ↔ (cycleGraph 5).Adj i j := by decide
lemma cross_edges : ∀ i j : Fin 5,
    F.Adj (base i) (shadow j) ↔ (cycleGraph 5).Adj i j := by decide
lemma shadow_independent : ∀ i j : Fin 5, ¬ F.Adj (shadow i) (shadow j) := by decide
lemma apex_edges : ∀ i : Fin 5, F.Adj apex (shadow i) ∧ ¬ F.Adj apex (base i) := by decide
lemma vertices_exhausted : ∀ v : Fin 11,
    (∃ i : Fin 5, base i = v) ∨ (∃ i : Fin 5, shadow i = v) ∨ apex = v := by decide

/-- The base vertices form an induced five-cycle, so this particular graph
    has odd girth exactly five; it does not solve arbitrary odd-girth startup. -/
def pentagonEmbedding : cycleGraph 5 ↪g F where
  toFun := base
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 11 => x.val) h
  map_rel_iff' := base_edges _ _

def allEdges : Finset (Sym2 (Fin 11)) :=
  edgeTable.toFinset.image (fun p => s(p.1, p.2))

lemma edgeSet_eq : F.edgeSet = (allEdges : Set (Sym2 (Fin 11))) := by
  apply Set.Subset.antisymm
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hadj : F.Adj a b := (F.mem_edgeSet).mp he
      change a ≠ b ∧ ((a, b) ∈ edgeTable ∨ (b, a) ∈ edgeTable) at hadj
      rcases hadj.2 with hab | hba
      · exact Finset.mem_image.mpr ⟨(a,b), List.mem_toFinset.mpr hab, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a), List.mem_toFinset.mpr hba, Sym2.eq_swap⟩
  · intro e he
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp he
    have hp' : s(p.1,p.2) ∈ F.edgeSet := (F.mem_edgeSet).mpr (edgeTable_adjacent p hp)
    rw [heq] at hp'
    exact hp'

theorem edgeSet_ncard : F.edgeSet.ncard = 20 := by
  rw [edgeSet_eq, Set.ncard_coe_finset]
  unfold allEdges
  rw [Finset.card_image_of_injOn]
  · decide
  · intro p hp q hq heq
    exact edgeTable_injective p q hp hq heq


def induced (S : Finset (Fin 11)) : F.Subgraph :=
  (⊤ : F.Subgraph).induce (S : Set (Fin 11))

lemma eq_of_same_side : ∀ x y z : Fin 2, (x ≠ z ↔ y ≠ z) → x = y := by decide

lemma witness_min_lower (i : Fin 7) :
    startupBudget (witnessSet i).card ≤
      Erdos74.SimpleGraph.minEdgeDistToBipartite (induced (witnessSet i)) := by
  classical
  let S := witnessSet i
  let A := induced S
  have hA : A.verts.Finite := Set.toFinite _
  obtain ⟨E, hEfin, _, hbip, hEeq⟩ := Partial74.finite_min_attained A hA
  obtain ⟨col⟩ := hbip
  let c : Fin 11 → Fin 2 := fun v =>
    if hv : v ∈ (A.deleteEdges E).verts then col ⟨v, hv⟩ else 0
  let C : Finset (Fin 11) := S.filter (fun v => c v ≠ c 0)
  have hCsub : C ⊆ S := Finset.filter_subset _ _
  have hC0 : 0 ∉ C := by simp [C]
  have hlower := witness_monochromatic_lower i C hCsub hC0
  let img : Finset (Sym2 (Fin 11)) :=
    (monoPairs S C).image (fun p => s(p.1, p.2))
  have hinj : Set.InjOn (fun p : Fin 11 × Fin 11 => s(p.1,p.2)) (monoPairs S C) := by
    intro p hp q hq heq
    apply edgeTable_injective p q _ _ heq
    · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_filter.mp hq).1
  have himg : img.card = (monoPairs S C).card := Finset.card_image_of_injOn hinj
  have hsub : (img : Set (Sym2 (Fin 11))) ⊆ E := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpedge, hpS1, hpS2, hsame⟩ := Finset.mem_filter.mp hp
    have hsame' : c p.1 ≠ c 0 ↔ c p.2 ≠ c 0 := by
      simpa [C, hpS1, hpS2] using hsame
    have heq : c p.1 = c p.2 := eq_of_same_side _ _ _ hsame'
    have hv1 : p.1 ∈ (A.deleteEdges E).verts := by simpa [A, induced] using hpS1
    have hv2 : p.2 ∈ (A.deleteEdges E).verts := by simpa [A, induced] using hpS2
    have hcol : col ⟨p.1, hv1⟩ = col ⟨p.2, hv2⟩ := by simpa only [c, dif_pos hv1, dif_pos hv2] using heq
    by_contra hnot
    have hadj : (A.deleteEdges E).coe.Adj ⟨p.1, hv1⟩ ⟨p.2, hv2⟩ := by
      change A.Adj p.1 p.2 ∧ s(p.1,p.2) ∉ E
      refine ⟨?_, hnot⟩
      change p.1 ∈ (S : Set (Fin 11)) ∧ p.2 ∈ (S : Set (Fin 11)) ∧
        (⊤ : F.Subgraph).Adj p.1 p.2
      exact ⟨hpS1, hpS2, edgeTable_adjacent p hpedge⟩
    exact (col.valid hadj) hcol
  have hcard := Set.ncard_le_ncard hsub hEfin
  rw [Set.ncard_coe_finset, himg, hEeq] at hcard
  exact hlower.trans hcard

lemma witness_max_lower (i : Fin 7) :
    startupBudget (witnessSet i).card ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F (witnessSet i).card := by
  have h := (witness_min_lower i).trans (Partial74.min_le_max (induced (witnessSet i)) (Set.toFinite _))
  have hc : (induced (witnessSet i)).verts.ncard = (witnessSet i).card := by
    change ((witnessSet i : Finset (Fin 11)) : Set (Fin 11)).ncard = _
    exact Set.ncard_coe_finset _
  simpa [hc] using h

theorem max_profile (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n =
      if n ≤ 11 then startupBudget n else 0 := by
  by_cases hlarge : 11 < n
  · simp only [if_neg (by omega : ¬ n ≤ 11)]
    apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro _ ⟨A, hcard, _, rfl⟩
    have hle : A.verts.ncard ≤ 11 := by
      simpa using Set.ncard_le_ncard (Set.subset_univ A.verts)
    omega
  · simp only [if_pos (by omega : n ≤ 11)]
    apply le_antisymm (max_le_startupBudget n)
    by_cases hsmall : n < 5
    · simp [startupBudget, hsmall]
    · let i : Fin 7 := ⟨n - 5, by omega⟩
      have hc : (witnessSet i).card = n := by
        rw [witnessSet_card]
        dsimp [i]
        omega
      simpa [hc] using witness_max_lower i


theorem full_distance :
    Erdos74.SimpleGraph.minEdgeDistToBipartite (⊤ : F.Subgraph) = 4 := by
  have hs : ((witnessSet (6 : Fin 7)) : Set (Fin 11)) = Set.univ := by
    have h : witnessSet (6 : Fin 7) = Finset.univ := by decide
    simp [h]
  have htop : induced (witnessSet (6 : Fin 7)) = (⊤ : F.Subgraph) := by
    unfold induced
    rw [hs]
    exact Subgraph.induce_self_verts
  have hlow := witness_min_lower (6 : Fin 7)
  rw [htop] at hlow
  have hb : startupBudget (witnessSet (6 : Fin 7)).card = 4 := by decide
  rw [hb] at hlow
  have hhigh := subgraph_min_le_startupBudget (⊤ : F.Subgraph)
  have hu : (⊤ : F.Subgraph).verts.ncard = 11 := by simp
  rw [hu] at hhigh
  have hp : startupBudget 11 = 4 := by decide
  rw [hp] at hhigh
  exact le_antisymm hhigh hlow


end Research74GrotzschExact

namespace Research74TriangleFreeFourExact

open Research74TriangleFreeFour Research74GrotzschExact

/-- The finite component embeds as an induced subgraph of the union. -/
lemma finite_max_le_union_max {V : Type} (H : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (Research74Sigma.sigmaGraph (unionFibers H)) n := by
  exact Partial74.embedding_preserves_max (Research74Sigma.sigmaEmbedding (unionFibers H) 0)
    n _ (le_refl _)

/-- A subgraph cannot require more deletions than a finite-vertex supergraph. -/
lemma min_mono_of_le {V : Type*} {G : SimpleGraph V} (A B : G.Subgraph)
    (hAB : A ≤ B) (hfinB : B.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.minEdgeDistToBipartite B := by
  classical
  obtain ⟨E, hEfin, _, hbip, heq⟩ := Partial74.finite_min_attained B hfinB
  let E' : Set (Sym2 V) := E ∩ A.edgeSet
  have hbipA : (A.deleteEdges E').coe.IsBipartite := by
    apply Colorable.of_hom (G' := (B.deleteEdges E).coe) _ hbip
    refine ⟨fun x => ⟨x.1, hAB.1 x.2⟩, ?_⟩
    intro u v h
    change A.Adj u.1 v.1 ∧ s(u.1,v.1) ∉ E' at h
    change B.Adj u.1 v.1 ∧ s(u.1,v.1) ∉ E
    refine ⟨hAB.2 h.1, ?_⟩
    intro he
    exact h.2 ⟨he, Subgraph.mem_edgeSet.mpr h.1⟩
  have hmem : E'.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨E', Set.inter_subset_right, hbipA, rfl⟩
  exact (Nat.sInf_le hmem).trans ((Set.ncard_le_ncard Set.inter_subset_left hEfin).trans_eq heq)

/-- For an infinite vertex set, finite subgraphs can be padded, so the
    specification's size profile is monotone. -/
theorem max_mono_of_infinite {V : Type*} [Infinite V] (G : SimpleGraph V) :
    Monotone (Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G) := by
  classical
  intro n m hnm
  apply csSup_le'
  rintro _ ⟨A, hAcard, hAfinite, rfl⟩
  let S : Finset V := hAfinite.toFinset
  have hS : S.card = n := by
    change hAfinite.toFinset.card = n
    rw [← Set.ncard_eq_toFinset_card A.verts hAfinite, hAcard]
  obtain ⟨T, hST, hTcard⟩ := Infinite.exists_superset_card_eq S m (by omega)
  let B : G.Subgraph := (⊤ : G.Subgraph).induce (T : Set V)
  have hBfin : B.verts.Finite := by
    change (T : Set V).Finite
    exact T.finite_toSet
  have hBcard : B.verts.ncard = m := by simpa [B] using hTcard
  have hAB : A ≤ B := by
    constructor
    · intro v hv
      change v ∈ T
      exact hST (hAfinite.mem_toFinset.mpr hv)
    · intro v w hvw
      change v ∈ (T : Set V) ∧ w ∈ (T : Set V) ∧ G.Adj v w
      exact ⟨hST (hAfinite.mem_toFinset.mpr (A.edge_vert hvw)),
        hST (hAfinite.mem_toFinset.mpr (A.edge_vert hvw.symm)), A.adj_sub hvw⟩
  have h := (min_mono_of_le A B hAB hBfin).trans (Partial74.min_le_max B hBfin)
  simpa [hBcard] using h

/-- An infinite graph containing an induced copy of `F` necessarily has at
    least this startup profile at every size, even beyond eleven vertices. -/
theorem startup_le_of_F_embedding {V : Type*} [Infinite V] (G : SimpleGraph V)
    (emb : F ↪g G) (n : ℕ) :
    startupBudget n ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n := by
  by_cases hn : n ≤ 11
  · have h := Partial74.embedding_preserves_max emb n _ (le_refl _)
    simpa [max_profile, hn] using h
  · have h11 := Partial74.embedding_preserves_max emb 11 _ (le_refl _)
    have hmono := max_mono_of_infinite G (show 11 ≤ n by omega)
    have hp : startupBudget n = 4 := by
      simp [startupBudget, show ¬ n < 5 by omega, show ¬ n < 8 by omega,
        show ¬ n < 10 by omega, show ¬ n < 11 by omega]
    have hf : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F 11 = 4 := by
      rw [max_profile]
      decide
    rw [hf] at h11
    rw [hp]
    exact h11.trans hmono


/-- The countable witness has exactly the finite graph's sharp startup profile
    through eleven vertices.  In addition it contains the finite graph as an
    induced subgraph and has unbounded local deletion distances. -/
theorem four_chromatic_with_exact_startup_on_nat (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hstart : ∀ n, startupBudget n ≤ f n) :
    ∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      Nonempty (F ↪g G) ∧
      (∀ n, n ≤ 11 → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = startupBudget n) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n) ∧
      (∀ E : Set (Sym2 ℕ), E.Finite → ¬ (G.deleteEdges E).IsBipartite) := by
  classical
  obtain ⟨k, _, _, G, hiso, hχ, hlocal, hbudget, _, hunbounded⟩ :=
    four_chromatic_cycle_union_on_nat f hf hstart
  let H : ∀ i, SimpleGraph (Fin (k i + 3)) := fun i => cycleGraph (k i + 3)
  let S := Research74Sigma.sigmaGraph H
  let iso := Classical.choice hiso
  let emb : F ↪g G := iso.symm.toEmbedding.comp (Research74Sigma.sigmaEmbedding (unionFibers S) 0)
  have hsmall : ∀ n, n ≤ 11 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ startupBudget n := by
    intro n hn
    simpa [residualBudget, show n < 12 by omega] using hlocal n
  have hexact : ∀ n, n ≤ 11 →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = startupBudget n := by
    intro n hn
    apply le_antisymm (hsmall n hn)
    have hback := Partial74.embedding_preserves_max iso.symm.toEmbedding n _ (le_refl _)
    have hlower := (finite_max_le_union_max S n).trans hback
    have hfinite : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n = startupBudget n := by
      simpa [hn] using max_profile n
    rwa [hfinite] at hlower
  have htri : G.CliqueFree 3 := by
    apply triangle_free_of_max_three_zero G
    simpa [startupBudget] using hexact 3 (by decide)
  exact ⟨G, hχ, htri, ⟨emb⟩, hexact, hbudget, hunbounded,
    Research74InfiniteFour.unbounded_profile_no_finite_bipartization G hunbounded⟩


/-- For divergent budgets, the startup condition is necessary and sufficient
    for this particular `F`-containing, triangle-free four-chromatic method.
    This makes no necessity claim for witnesses that do not contain `F`. -/
theorem finite_component_budget_iff (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    (∃ G : SimpleGraph ℕ, G.chromaticNumber = 4 ∧ G.CliqueFree 3 ∧
      Nonempty (F ↪g G) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ m, ∃ n, m ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n)) ↔
      ∀ n, startupBudget n ≤ f n := by
  constructor
  · rintro ⟨G, _, _, ⟨emb⟩, hbound, _⟩ n
    exact (startup_le_of_F_embedding G emb n).trans (hbound n)
  · intro hstart
    obtain ⟨G, hχ, htri, hemb, _, hbound, hunbounded, _⟩ :=
      four_chromatic_with_exact_startup_on_nat f hf hstart
    exact ⟨G, hχ, htri, hemb, hbound, hunbounded⟩

/-- Every graph containing the finite component also contains an induced
    five-cycle; consequently this construction cannot have odd girth above 5. -/
lemma pentagon_embeds_of_F_embeds {V : Type*} (G : SimpleGraph V)
    (h : Nonempty (F ↪g G)) : Nonempty (cycleGraph 5 ↪g G) := by
  obtain ⟨e⟩ := h
  exact ⟨e.comp pentagonEmbedding⟩

end Research74TriangleFreeFourExact

/- The audit checks every new declaration, including finite certificates and
   any compiler-generated auxiliary declarations, against the standard axioms. -/
open Lean Elab Command in
run_cmd do
  let prefixes : Array Name := #[`Research74GrotzschExact, `Research74TriangleFreeFourExact]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if prefixes.any (fun ns => ns.isPrefixOf name) then names.push name else names
  for ns in prefixes do
    unless declarations.any (fun name => ns.isPrefixOf name) do
      throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74GrotzschExact.edgeSet_ncard
#print axioms Research74GrotzschExact.max_profile
#print axioms Research74GrotzschExact.full_distance
#print axioms Research74TriangleFreeFourExact.max_mono_of_infinite
#print axioms Research74TriangleFreeFourExact.startup_le_of_F_embedding
#print axioms Research74TriangleFreeFourExact.four_chromatic_with_exact_startup_on_nat
#print axioms Research74TriangleFreeFourExact.finite_component_budget_iff
