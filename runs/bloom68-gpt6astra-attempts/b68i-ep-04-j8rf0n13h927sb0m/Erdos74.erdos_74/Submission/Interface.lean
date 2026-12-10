import Submission.Basic

/-!
# Interface from finite obstructions to the original edge-distance formulation

This file deliberately does not import `Submission.Spec`. The two abbreviations below
are definitionally equal to its minimum and maximum edge-distance definitions, so the
results can be applied after unfolding those definitions, without an import cycle.
-/

namespace Erdos74Proof

open SimpleGraph Filter

universe u v

/-- The literal infimum expression used by the original minimum edge distance. -/
noncomputable abbrev deletionMinimum {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) : ℕ :=
  sInf { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
    (_ : IsBipartite (A.deleteEdges E).coe) }

/-- The literal supremum expression used by the original maximum edge distance. -/
noncomputable abbrev deletionMaximum {V : Type u} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup { deletionMinimum A | (A : G.Subgraph) (_ : A.verts.ncard = n)
    (_ : A.verts.Finite) }

/-- A finite vertex set gives a finite edge set, even in an infinite ambient graph. -/
theorem subgraph_edgeSet_finite {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- The uniform cardinality bound needed to use the conditional supremum on `ℕ`. -/
theorem subgraph_edgeSet_ncard_le {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using
    (SimpleGraph.card_edgeFinset_le_card_choose_two (G := A.coe))

/-- Deleting every edge is a bipartization; the vertex set need not be finite. -/
theorem subgraph_delete_all_bipartite {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) : (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨⟨fun _ => 0, ?_⟩⟩
  intro x y hxy
  exact False.elim (hxy.2 hxy.1)

/-- The defining set of possible deletion distances is nonempty. -/
theorem deletionValues_nonempty {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) :
    ({ (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet)
      (_ : IsBipartite (A.deleteEdges E).coe) } : Set ℕ).Nonempty :=
  ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, subgraph_delete_all_bipartite A, rfl⟩

/-- For a finite subgraph the infimum is attained by an actual finite deletion set. -/
theorem deletionMinimum_attained {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ A.edgeSet ∧
      (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite ∧
      E.card = deletionMinimum A := by
  classical
  obtain ⟨E, hE, hB, hcard⟩ := csInf_mem (deletionValues_nonempty A)
  have hfin : E.Finite := (subgraph_edgeSet_finite A hA).subset hE
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hE
  · exact (congrArg (fun F : Set (Sym2 V) => (A.deleteEdges F).coe.IsBipartite)
      hfin.coe_toFinset).mpr hB
  · simpa only [← Set.ncard_eq_toFinset_card E hfin] using hcard

/-- A minimum deletion distance is at most the number of edges. -/
theorem deletionMinimum_le_edgeSet_ncard {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) : deletionMinimum A ≤ A.edgeSet.ncard := by
  exact csInf_le' ⟨A.edgeSet, Set.Subset.rfl, subgraph_delete_all_bipartite A, rfl⟩

/-- The values in the original `sSup` are bounded uniformly by `n.choose 2`. -/
theorem deletionValues_bddAbove {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    BddAbove { deletionMinimum A | (A : G.Subgraph) (_ : A.verts.ncard = n)
      (_ : A.verts.Finite) } := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨A, hcard, hA, rfl⟩
  calc
    deletionMinimum A ≤ A.edgeSet.ncard := deletionMinimum_le_edgeSet_ncard A
    _ ≤ A.verts.ncard.choose 2 := subgraph_edgeSet_ncard_le A hA
    _ = n.choose 2 := by rw [hcard]

/-- Each finite subgraph contributes a value below the original supremum. -/
theorem deletionMinimum_le_maximum {V : Type u} {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    deletionMinimum A ≤ deletionMaximum G A.verts.ncard := by
  exact le_csSup (deletionValues_bddAbove G _) ⟨A, rfl, hA, rfl⟩

/-- A concrete finite-edge version of the finite-subgraph budget condition. -/
def FiniteDeletionBudget {V : Type u} (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite →
    ∃ E : Finset (Sym2 V), E.card ≤ f A.verts.ncard ∧
      (E : Set (Sym2 V)) ⊆ A.edgeSet ∧
      (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite

/-- The original maximum-distance hypothesis supplies a finite deletion set for
 every eligible subgraph, with the same budget and with only genuine edges deleted. -/
theorem finiteDeletionBudget_of_maximum_le {V : Type u} {G : SimpleGraph V}
    {f : ℕ → ℕ} (h : ∀ n, deletionMaximum G n ≤ f n) :
    FiniteDeletionBudget G f := by
  intro A hA
  obtain ⟨E, hE, hB, hcard⟩ := deletionMinimum_attained A hA
  refine ⟨E, ?_, hE, hB⟩
  rw [hcard]
  exact (deletionMinimum_le_maximum A hA).trans (h _)

/-- Concrete finite deletion budgets pull back along injective graph homomorphisms.
In particular they pass to each finite subgraph viewed on its own vertex type. -/
theorem FiniteDeletionBudget.of_injective_hom
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : ℕ → ℕ} (h : FiniteDeletionBudget H f)
    (φ : G →g H) (hφ : Function.Injective φ) : FiniteDeletionBudget G f := by
  classical
  intro A hA
  obtain ⟨E, hcard, hsub, hbip⟩ := h (A.map φ) (hA.image φ)
  let E' := E.preimage (Sym2.map φ) (Sym2.map.injective hφ).injOn
  refine ⟨E', ?_, ?_, ?_⟩
  · have hle : E'.card ≤ E.card := by
      dsimp [E']
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    apply hle.trans
    simpa only [Subgraph.map_verts, Set.ncard_image_of_injective _ hφ] using hcard
  · intro e he
    have himg : Sym2.map φ e ∈ (A.map φ).edgeSet :=
      hsub (by simpa only [E', Finset.mem_coe, Finset.mem_preimage] using he)
    rw [Subgraph.edgeSet_map] at himg
    obtain ⟨e', he', heq⟩ := himg
    have heq' : e' = e := Sym2.map.injective hφ heq
    exact heq' ▸ he'
  · apply Colorable.of_hom (G' := ((A.map φ).deleteEdges (E : Set (Sym2 W))).coe) ?_ hbip
    refine ⟨fun x => ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩, ?_⟩
    intro x y hxy
    change A.Adj x.val y.val ∧ s(x.val, y.val) ∉ (E' : Set (Sym2 V)) at hxy
    change (A.map φ).Adj (φ x.val) (φ y.val) ∧
      s(φ x.val, φ y.val) ∉ (E : Set (Sym2 W))
    refine ⟨⟨x.val, y.val, hxy.1, rfl, rfl⟩, ?_⟩
    intro hedge
    apply hxy.2
    simpa only [E', Finset.mem_coe, Finset.mem_preimage, Sym2.map_mk] using hedge

/-- The finite obstruction theorem needed by the interface. This quantifies over
all finite graph vertex types in the same arbitrary universe as the ambient graph. -/
def HasFiniteObstructions (M : ℕ → ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), ¬ G.Colorable 3 →
    ∃ t ≥ 1, ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard ≤ M t ∧
      ∀ E : Finset (Sym2 V), E.card < t →
        ¬ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite

/-- Compactness upgrades the finite obstruction theorem to global 3-colorability
whenever the deletion budget is smaller than each applicable obstruction threshold. -/
theorem colorable_of_finite_obstructions
    {M f : ℕ → ℕ} (hobs : HasFiniteObstructions.{u} M)
    (hf : ∀ n t, 1 ≤ t → n ≤ M t → f n < t)
    {V : Type u} {G : SimpleGraph V} (hbudget : FiniteDeletionBudget G f) :
    G.Colorable 3 := by
  classical
  apply nonempty_hom_of_forall_finite_subgraph_hom (F := completeGraph (Fin 3))
  intro A hA
  letI := hA.fintype
  have hbudget' : FiniteDeletionBudget A.coe f :=
    hbudget.of_injective_hom A.hom Subgraph.hom_injective
  have hcolor : A.coe.Colorable 3 := by
    by_contra hnot
    obtain ⟨t, ht, B, hBfin, hBcard, hBrobust⟩ := hobs A.verts A.coe hnot
    obtain ⟨E, hEcard, _, hEbip⟩ := hbudget' B hBfin
    exact hBrobust E (hEcard.trans_lt (hf _ _ ht hBcard)) hEbip
  exact hcolor.some

/-- A generalized inverse of a (not necessarily monotone) obstruction bound. -/
noncomputable def obstructionInverse (M : ℕ → ℕ)
    (hM : ∀ n, n ≤ M (n + 1)) (n : ℕ) : ℕ :=
  Nat.find (show ∃ r, n ≤ M (r + 1) from ⟨n, hM n⟩)

theorem obstructionInverse_spec (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1)) (n : ℕ) :
    n ≤ M (obstructionInverse M hM n + 1) :=
  Nat.find_spec (show ∃ r, n ≤ M (r + 1) from ⟨n, hM n⟩)

/-- The generalized inverse is strictly below any positive applicable threshold. -/
theorem obstructionInverse_lt (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1))
    {n t : ℕ} (ht : 1 ≤ t) (hn : n ≤ M t) : obstructionInverse M hM n < t := by
  cases t with
  | zero => omega
  | succ t =>
      exact Nat.lt_succ_of_le (Nat.find_min' _ hn)

/-- The generalized inverse tends to infinity. Only finitely many values of `M`
are involved in each prefix, so no monotonicity assumption on `M` is needed. -/
theorem obstructionInverse_tendsto (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1)) :
    Tendsto (obstructionInverse M hM) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  let K := (Finset.range b).sup (fun r => M (r + 1))
  refine ⟨K + 1, fun n hn => ?_⟩
  by_contra h
  have hlt : obstructionInverse M hM n < b := Nat.lt_of_not_ge h
  have hmax : M (obstructionInverse M hM n + 1) ≤ K :=
    Finset.le_sup (f := fun r => M (r + 1)) (Finset.mem_range.mpr hlt)
  have hspec := obstructionInverse_spec M hM n
  omega

/-- Finite obstructions furnish a divergent budget for which every graph
satisfying the original maximum-distance bounds is 3-colorable. -/
theorem exists_divergent_bound_forcing_three_colorable
    (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1)) (hobs : HasFiniteObstructions.{u} M) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ (V : Type u) (G : SimpleGraph V),
        (∀ n, deletionMaximum G n ≤ f n) → G.Colorable 3 := by
  refine ⟨obstructionInverse M hM, obstructionInverse_tendsto M hM, ?_⟩
  intro V G hbound
  exact colorable_of_finite_obstructions hobs
    (fun _ _ ht hn => obstructionInverse_lt M hM ht hn)
    (finiteDeletionBudget_of_maximum_le hbound)

/-- The existential negative formulation requested by the original question. -/
theorem exists_divergent_bound_no_infinite_chromatic_graph
    (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1)) (hobs : HasFiniteObstructions.{u} M) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ¬ ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, deletionMaximum G n ≤ f n := by
  obtain ⟨f, hf, hcolor⟩ := exists_divergent_bound_forcing_three_colorable M hM hobs
  refine ⟨f, hf, ?_⟩
  rintro ⟨V, G, hchi, hbound⟩
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor V G hbound⟩) hchi

/-- A direct wrapper with the logical shape of the negated original conjecture. -/
theorem not_all_divergent_bounds_of_finite_obstructions
    (M : ℕ → ℕ) (hM : ∀ n, n ≤ M (n + 1)) (hobs : HasFiniteObstructions.{u} M) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, deletionMaximum G n ≤ f n) := by
  obtain ⟨f, hf, hno⟩ := exists_divergent_bound_no_infinite_chromatic_graph M hM hobs
  intro hall
  exact hno (hall f hf)

/-- The concrete bound from `Submission.Basic` satisfies the mild cofinality
hypothesis used to define the generalized inverse. -/
theorem le_obstructionBound_succ (n : ℕ) : n ≤ obstructionBound (n + 1) := by
  have hpos : 0 < shortBound (n + 1) := by
    unfold shortBound scale
    positivity
  have hbase : 2 ≤ shortBound (n + 1) + 1 := by omega
  have hpow := Nat.pow_le_pow_left hbase (n + 1 + 1)
  have hn : n + 1 + 1 < 2 ^ (n + 1 + 1) := Nat.lt_two_pow_self
  unfold obstructionBound
  omega

/-- Specialization to the obstruction bound used in the finite combinatorial proof. -/
theorem not_all_divergent_bounds
    (hobs : HasFiniteObstructions.{u} obstructionBound) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, deletionMaximum G n ≤ f n) :=
  not_all_divergent_bounds_of_finite_obstructions obstructionBound
    le_obstructionBound_succ hobs

end Erdos74Proof
