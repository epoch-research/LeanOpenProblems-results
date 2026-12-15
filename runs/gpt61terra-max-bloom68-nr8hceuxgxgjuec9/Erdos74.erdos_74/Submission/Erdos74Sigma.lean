import Submission.Spec

/-!
# Indexed graph sums and local budget sharing for Erdős 74

This module constructs a graph sum indexed by `ℕ`, glues fiberwise
bipartizations, and bounds their finite total using geometric shares. Applying
the construction to finite fibers gives a countable witness conditional on
`FinitePrinciple`. The finite principle is stated here, not proved here.
Neither sorry-backed assertion in the specification is invoked.
-/

open SimpleGraph Filter

namespace Research74Sigma

universe u
variable {V : ℕ → Type u}

/-- Graph-theoretic disjoint union of a countable indexed family. -/
noncomputable def sigmaGraph (H : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) :=
  ⨆ i, (H i).map (Function.Embedding.sigmaMk i)

lemma sigmaGraph_adj_iff (H : ∀ i, SimpleGraph (V i)) (x y : Σ i, V i) :
    (sigmaGraph H).Adj x y ↔
      ∃ (i : ℕ) (a b : V i), (H i).Adj a b ∧ Sigma.mk i a = x ∧ Sigma.mk i b = y := by
  simp only [sigmaGraph, SimpleGraph.iSup_adj, SimpleGraph.map_adj, Function.Embedding.sigmaMk_apply]

/-- Different index fibers have no edges between them. -/
lemma sigmaGraph_fst_eq_of_adj (H : ∀ i, SimpleGraph (V i)) {x y : Σ i, V i}
    (hxy : (sigmaGraph H).Adj x y) : x.1 = y.1 := by
  obtain ⟨i, a, b, _, hax, hby⟩ := (sigmaGraph_adj_iff H x y).mp hxy
  rw [← hax, ← hby]

/-- The canonical injection of a component into the indexed disjoint union. -/
def sigmaHom (H : ∀ i, SimpleGraph (V i)) (i : ℕ) : H i →g sigmaGraph H where
  toFun := Sigma.mk i
  map_rel' := by
    intro a b hab
    exact (sigmaGraph_adj_iff H ⟨i, a⟩ ⟨i, b⟩).mpr ⟨i, a, b, hab, rfl, rfl⟩

/-- Each component is induced in the indexed disjoint union. -/
lemma sigmaGraph_adj_mk (H : ∀ i, SimpleGraph (V i)) (i : ℕ) (a b : V i) :
    (sigmaGraph H).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (H i).Adj a b := by
  constructor
  · intro h
    obtain ⟨j, u, v, huv, hu, hv⟩ := (sigmaGraph_adj_iff H _ _).mp h
    have hij : j = i := congrArg Sigma.fst hu
    subst j
    have hua : u = a := (Sigma.mk.inj hu).2.eq
    have hvb : v = b := (Sigma.mk.inj hv).2.eq
    simpa [hua, hvb] using huv
  · intro hab
    exact (sigmaHom H i).map_adj hab

/-- The component injection also reflects adjacency. -/
def sigmaEmbedding (H : ∀ i, SimpleGraph (V i)) (i : ℕ) : H i ↪g sigmaGraph H where
  toFun := Sigma.mk i
  inj' := (Function.Embedding.sigmaMk i).injective
  map_rel_iff' := sigmaGraph_adj_mk H i _ _

/-- Bipartite colorings on all components glue to a coloring of the sum. -/
theorem sigmaGraph_bipartite (H : ∀ i, SimpleGraph (V i))
    (hb : ∀ i, (H i).IsBipartite) : (sigmaGraph H).IsBipartite := by
  classical
  let c : ∀ i, (H i).Coloring (Fin 2) := fun i => (hb i).some
  refine ⟨SimpleGraph.Coloring.mk (fun x => c x.1 x.2) ?_⟩
  intro x y hxy
  obtain ⟨i, a, b, hab, rfl, rfl⟩ := (sigmaGraph_adj_iff H x y).mp hxy
  exact (c i).valid hab

/-- Lift a family of deleted component edges into the ambient sigma graph. -/
def liftedDeletions (Es : ∀ i, Set (Sym2 (V i))) : Set (Sym2 (Σ i, V i)) :=
  ⋃ i, Sym2.map (Sigma.mk i) '' Es i

/-- Independent bipartizations of the fiber restrictions glue to an actual
    bipartization of an arbitrary (not necessarily induced) subgraph. -/
theorem bipartite_of_fiber_bipartizations (H : ∀ i, SimpleGraph (V i))
    (A : (sigmaGraph H).Subgraph) (Es : ∀ i, Set (Sym2 (V i)))
    (hb : ∀ i, (((A.comap (sigmaHom H i)).deleteEdges (Es i)).coe).IsBipartite) :
    ((A.deleteEdges (liftedDeletions Es)).coe).IsBipartite := by
  classical
  let P : ∀ i, (H i).Subgraph := fun i => A.comap (sigmaHom H i)
  let c : ∀ i, ((P i).deleteEdges (Es i)).coe.Coloring (Fin 2) := fun i => (hb i).some
  refine ⟨SimpleGraph.Coloring.mk (fun x => c x.1.1 ⟨x.1.2, x.2⟩) ?_⟩
  rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb'⟩ hxy
  have hadjA : A.Adj ⟨i, a⟩ ⟨j, b⟩ := hxy.1
  have hindex : i = j := sigmaGraph_fst_eq_of_adj H (A.adj_sub hadjA)
  subst j
  have hadjH : (H i).Adj a b := (sigmaGraph_adj_mk H i a b).mp (A.adj_sub hadjA)
  have hadjP : (P i).Adj a b := ⟨hadjH, hadjA⟩
  have hnot : s(a,b) ∉ Es i := by
    intro he
    apply hxy.2
    exact Set.mem_iUnion.mpr ⟨i, s(a,b), he, rfl⟩
  have hlocal : ((P i).deleteEdges (Es i)).coe.Adj ⟨a, ha⟩ ⟨b, hb'⟩ :=
    ⟨hadjP, hnot⟩
  exact (c i).valid hlocal

/-- Lifted deletions from actual fiber restrictions are edges of the subgraph. -/
lemma liftedDeletions_subset (H : ∀ i, SimpleGraph (V i))
    (A : (sigmaGraph H).Subgraph) (Es : ∀ i, Set (Sym2 (V i)))
    (hsub : ∀ i, Es i ⊆ (A.comap (sigmaHom H i)).edgeSet) :
    liftedDeletions Es ⊆ A.edgeSet := by
  intro e he
  obtain ⟨i, d, hd, rfl⟩ := Set.mem_iUnion.mp he
  induction d using Sym2.ind with
  | h a b =>
    have hab : (A.comap (sigmaHom H i)).Adj a b := Subgraph.mem_edgeSet.mp (hsub i hd)
    exact Subgraph.mem_edgeSet.mpr hab.2

/-- A finitely supported family of finite deletions has finite union, with the
    expected upper bound on the number of edges. -/
lemma liftedDeletions_finite_card_le (Es : ∀ i, Set (Sym2 (V i))) (s : Finset ℕ)
    (hfin : ∀ i ∈ s, (Es i).Finite) (hout : ∀ i ∉ s, Es i = ∅) :
    (liftedDeletions Es).Finite ∧
      (liftedDeletions Es).ncard ≤ ∑ i ∈ s, (Es i).ncard := by
  classical
  let E : ℕ → Set (Sym2 (Σ i, V i)) := fun i => Sym2.map (Sigma.mk i) '' Es i
  have heq : liftedDeletions Es = ⋃ i ∈ s, E i := by
    ext e
    simp only [liftedDeletions, Set.mem_iUnion, E]
    constructor
    · rintro ⟨i, d, hd, he⟩
      have hi : i ∈ s := by
        by_contra hi
        rw [hout i hi] at hd
        exact hd
      exact ⟨i, hi, d, hd, he⟩
    · rintro ⟨i, _, d, hd, he⟩
      exact ⟨i, d, hd, he⟩
  rw [heq]
  refine ⟨s.finite_toSet.biUnion (fun i hi => (hfin i hi).image _), ?_⟩
  calc
    (⋃ i ∈ s, E i).ncard ≤ ∑ i ∈ s, (E i).ncard := s.set_ncard_biUnion_le E
    _ = ∑ i ∈ s, (Es i).ncard := by
      apply Finset.sum_congr rfl
      intro i _
      exact Set.ncard_image_of_injective _ (Sym2.map.injective (Function.Embedding.sigmaMk i).injective)

/-- Fibers of a finite subgraph have finite vertex sets. -/
lemma fiber_verts_finite (H : ∀ i, SimpleGraph (V i)) (A : (sigmaGraph H).Subgraph)
    (hfin : A.verts.Finite) (i : ℕ) : (A.comap (sigmaHom H i)).verts.Finite := by
  change ((Sigma.mk i) ⁻¹' A.verts).Finite
  exact Set.Finite.preimage (Function.Embedding.sigmaMk i).injective.injOn hfin

/-- A fiber contains no more vertices than the whole finite subgraph. -/
lemma fiber_verts_ncard_le (H : ∀ i, SimpleGraph (V i)) (A : (sigmaGraph H).Subgraph)
    (hfin : A.verts.Finite) (i : ℕ) :
    (A.comap (sigmaHom H i)).verts.ncard ≤ A.verts.ncard := by
  apply Set.ncard_le_ncard_of_injOn (Sigma.mk i) _
    (Function.Embedding.sigmaMk i).injective.injOn hfin
  intro a ha
  exact ha

/-- A finite subgraph only intersects these finitely many index fibers. -/
noncomputable def activeIndices (H : ∀ i, SimpleGraph (V i))
    (A : (sigmaGraph H).Subgraph) (hfin : A.verts.Finite) : Finset ℕ :=
  hfin.toFinset.image Sigma.fst

lemma fiber_edgeSet_empty_of_not_active (H : ∀ i, SimpleGraph (V i))
    (A : (sigmaGraph H).Subgraph) (hfin : A.verts.Finite) (i : ℕ)
    (hi : i ∉ activeIndices H A hfin) : (A.comap (sigmaHom H i)).edgeSet = ∅ := by
  classical
  have hv : (A.comap (sigmaHom H i)).verts = ∅ := by
    ext a
    constructor
    · intro ha
      exfalso
      apply hi
      apply Finset.mem_image.mpr
      refine ⟨⟨i, a⟩, ?_, rfl⟩
      exact hfin.mem_toFinset.mpr ha
    · simp
  have hbot := (Subgraph.eq_bot_iff_verts_eq_empty _).mpr hv
  simp [hbot]

/-- Abstract disjoint-union assembly: any family of monotone component
    budgets whose finite sums fit `f` yields the exact `sSup` bound in Spec. -/
theorem sigmaGraph_maxDist_le_of_component_budgets
    (H : ∀ i, SimpleGraph (V i)) (b : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    (hmono : ∀ i, Monotone (b i))
    (hcomp : ∀ i (B : (H i).Subgraph), B.verts.Finite →
      ∃ E : Set (Sym2 (V i)), E.Finite ∧ E ⊆ B.edgeSet ∧
        (B.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ b i B.verts.ncard)
    (hsum : ∀ (t : Finset ℕ) (n : ℕ), (∑ i ∈ t, b i n) ≤ f n) :
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (sigmaGraph H) n ≤ f n := by
  classical
  intro n
  apply csSup_le'
  rintro _ ⟨A, hcard, hfin, rfl⟩
  let P : ∀ i, (H i).Subgraph := fun i => A.comap (sigmaHom H i)
  have hlocal : ∀ i, ∃ E : Set (Sym2 (V i)), E.Finite ∧ E ⊆ (P i).edgeSet ∧
      ((P i).deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ b i (P i).verts.ncard :=
    fun i => hcomp i (P i) (fiber_verts_finite H A hfin i)
  choose Es hfinite hsub hbip hbound using hlocal
  let t : Finset ℕ := activeIndices H A hfin
  have hzero : ∀ i ∉ t, Es i = ∅ := by
    intro i hi
    have hs := hsub i
    rw [fiber_edgeSet_empty_of_not_active H A hfin i hi] at hs
    exact Set.eq_empty_of_subset_empty hs
  have hcardE := (liftedDeletions_finite_card_le Es t (fun i _ => hfinite i) hzero).2
  have he : (liftedDeletions Es).ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨liftedDeletions Es, liftedDeletions_subset H A Es hsub,
      bipartite_of_fiber_bipartizations H A Es hbip, rfl⟩
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ (liftedDeletions Es).ncard := Nat.sInf_le he
    _ ≤ ∑ i ∈ t, (Es i).ncard := hcardE
    _ ≤ ∑ i ∈ t, b i n := by
      apply Finset.sum_le_sum
      intro i _
      apply (hbound i).trans
      apply hmono i
      simpa [P, hcard] using fiber_verts_ncard_le H A hfin i
    _ ≤ f n := hsum t n

/-- Sharing a budget geometrically, indexed from zero. -/
lemma geometric_shares_le (m : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, m / 2 ^ (i + 1)) ≤ m := by
  have hsub : s.image Nat.succ ⊆ Finset.Ico 1 (s.sup id + 2) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have h : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    (∑ i ∈ s, m / 2 ^ (i + 1)) =
        ∑ j ∈ s.image Nat.succ, m / 2 ^ j := by
      symm
      exact Finset.sum_image Nat.succ_injective.injOn
    _ ≤ ∑ j ∈ Finset.Ico 1 (s.sup id + 2), m / 2 ^ j :=
      Finset.sum_le_sum_of_subset hsub
    _ ≤ m := by simpa using Nat.geom_sum_Ico_le (b := 2) (by decide) m (s.sup id + 2)

/-- Geometric-budget specialization of the full disjoint-union assembly. -/
theorem sigmaGraph_maxDist_le_of_geometric_shares
    (H : ∀ i, SimpleGraph (V i)) (g : ℕ → ℕ) (hg : Monotone g)
    (hcomp : ∀ i (B : (H i).Subgraph), B.verts.Finite →
      ∃ E : Set (Sym2 (V i)), E.Finite ∧ E ⊆ B.edgeSet ∧
        (B.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ g B.verts.ncard / 2 ^ (i + 1)) :
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (sigmaGraph H) n ≤ g n := by
  apply sigmaGraph_maxDist_le_of_component_budgets H (fun i n => g n / 2 ^ (i + 1)) g
  · intro i n m hnm
    exact Nat.div_le_div_right (hg hnm)
  · exact hcomp
  · intro t n
    exact geometric_shares_le (g n) t

/-- If component i needs more than i colors, the full disjoint union has no
    finite coloring. -/
theorem sigmaGraph_chromatic_top (H : ∀ i, SimpleGraph (V i))
    (hn : ∀ i, ¬ (H i).Colorable i) : (sigmaGraph H).chromaticNumber = ⊤ := by
  apply not_ne_iff.mp
  rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
  rintro ⟨i, hc⟩
  exact hn i (hc.of_hom (sigmaHom H i))

/-- The monotone tail minorant used to handle non-monotone divergent budgets. -/
noncomputable def tailMinorant (f : ℕ → ℕ) (n : ℕ) : ℕ := sInf (f '' Set.Ici n)

lemma tailMinorant_le (f : ℕ → ℕ) (n : ℕ) : tailMinorant f n ≤ f n :=
  Nat.sInf_le ⟨n, by simp, rfl⟩

lemma tailMinorant_mono (f : ℕ → ℕ) : Monotone (tailMinorant f) := by
  intro a b hab
  have hn : (f '' Set.Ici b).Nonempty := ⟨f b, b, by simp, rfl⟩
  obtain ⟨m, hm, heq⟩ := Nat.sInf_mem hn
  apply Nat.sInf_le
  exact ⟨m, hab.trans hm, heq⟩

lemma tailMinorant_tendsto (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    Tendsto (tailMinorant f) atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hf B
  refine ⟨N, ?_⟩
  intro n hn
  have hs : (f '' Set.Ici n).Nonempty := ⟨f n, n, by simp, rfl⟩
  obtain ⟨m, hm, heq⟩ := Nat.sInf_mem hs
  have h := hN m (hn.trans hm)
  rw [heq] at h
  exact h

lemma share_tendsto (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) (i : ℕ) :
    Tendsto (fun n => g n / 2 ^ (i + 1)) atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hg (B * 2 ^ (i + 1))
  refine ⟨N, fun n hn => ?_⟩
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (i + 1))).2
  exact hN n hn

/-- The genuinely missing mathematical ingredient, stated entirely for finite
    graphs: every divergent monotone budget admits arbitrarily high chromatic
    number while controlling the deletion distance of *every* subgraph. -/
def FinitePrinciple : Prop :=
  ∀ (b : ℕ → ℕ), Monotone b → Tendsto b atTop atTop → ∀ k,
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)), ¬ F.Colorable k ∧
      ∀ B : F.Subgraph, B.verts.Finite →
        ∃ E : Set (Sym2 (Fin N)), E.Finite ∧ E ⊆ B.edgeSet ∧
          (B.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ b B.verts.ncard

/-- With the finite principle as hypothesis, the Erdős 74 graph exists in
    the ordinary universe. No random-graph or finite principle is assumed here
    implicitly: the only remaining mathematical input is named above. -/
theorem finitePrinciple_implies_spec_type0 (hfin : FinitePrinciple) :
    ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (W : Type) (G : SimpleGraph W), G.chromaticNumber = ⊤ ∧
        ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  classical
  intro f hf
  let g := tailMinorant f
  have hgmono : Monotone g := tailMinorant_mono f
  have hgtend : Tendsto g atTop atTop := tailMinorant_tendsto f hf
  have hlocal : ∀ i,
      ∃ (N : ℕ) (F : SimpleGraph (Fin N)), ¬ F.Colorable i ∧
        ∀ B : F.Subgraph, B.verts.Finite →
          ∃ E : Set (Sym2 (Fin N)), E.Finite ∧ E ⊆ B.edgeSet ∧
            (B.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ g B.verts.ncard / 2 ^ (i + 1) := by
    intro i
    apply hfin (fun n => g n / 2 ^ (i + 1))
    · intro a b hab
      exact Nat.div_le_div_right (hgmono hab)
    · exact share_tendsto g hgtend i
  choose N H hnot hcomp using hlocal
  refine ⟨Σ i, Fin (N i), sigmaGraph H, sigmaGraph_chromatic_top H hnot, ?_⟩
  intro n
  exact (sigmaGraph_maxDist_le_of_geometric_shares H g hgmono hcomp n).trans (tailMinorant_le f n)

end Research74Sigma
