import Submission.LogDecomposition

/-!
# Exact decomposition transport along injective vertex maps

Isolated ambient vertices do not need to be transported. Edge surjectivity,
together with vertex injectivity, is enough to transport an exact finite
cycle-and-edge decomposition and its cardinal bound.
-/

namespace ColoredLift

open SimpleGraph

variable {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}

open scoped Classical in
/-- The allowed pieces in this local supporting theorem. -/
def GoodPiece [Fintype V] (K : H.Subgraph) : Prop :=
  (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨ K.coe.edgeFinset.card = 1

open scoped Classical in
/-- An exact finite decomposition into cycles and single edges, with a bound. -/
def HasDecomposition [Fintype V] (H : SimpleGraph V) (bound : ℕ) : Prop :=
  ∃ D : Finset H.Subgraph,
    (∀ K ∈ D, GoodPiece K) ∧ IsDecomposition H D ∧ D.card ≤ bound

lemma HasDecomposition.mono [Fintype V] {a b : ℕ}
    (h : HasDecomposition H a) (hab : a ≤ b) : HasDecomposition H b := by
  obtain ⟨D, hp, hd, hc⟩ := h
  exact ⟨D, hp, hd, hc.trans hab⟩

/-- A subgraph and its image under an injective homomorphism are isomorphic. -/
noncomputable def mappedSubgraphIso (f : H →g G) (hf : Function.Injective f)
    (K : H.Subgraph) : K.coe ≃g (K.map f).coe where
  toEquiv := Equiv.ofBijective
    (fun v => ⟨f v.val, Set.mem_image_of_mem f v.property⟩) (by
      constructor
      · intro u v h
        exact Subtype.ext (hf (congrArg Subtype.val h))
      · rintro ⟨v, hv⟩
        obtain ⟨u, hu, rfl⟩ := hv
        exact ⟨⟨u, hu⟩, rfl⟩)
  map_rel_iff' := by
    intro u v
    change (∃ a b, K.Adj a b ∧ f a = f u.val ∧ f b = f v.val) ↔ K.Adj u.val v.val
    constructor
    · rintro ⟨a, b, hab, hau, hbv⟩
      simpa only [hf hau, hf hbv] using hab
    · intro huv
      exact ⟨u.val, v.val, huv, rfl, rfl⟩

open scoped Classical in
lemma GoodPiece.map [Fintype V] [Fintype W] (f : H →g G) (hf : Function.Injective f)
    {K : H.Subgraph} (hK : GoodPiece K) : GoodPiece (K.map f) := by
  classical
  rcases hK with hK | hK
  · let e := mappedSubgraphIso f hf K
    refine Or.inl ⟨e.connected_iff.mp hK.1, ?_⟩
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [e.degree_eq]
    exact hK.2 u
  · right
    rw [Subgraph.coe_edgeFinset_card_eq_ncard] at hK ⊢
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hf)]
    exact hK

open scoped Classical in
/-- Map an exact decomposition, provided the homomorphism covers every edge. -/
lemma map_isDecomposition [Fintype V] [Fintype W] (f : H →g G)
    (hf : Function.Injective f) (he : Sym2.map f '' H.edgeSet = G.edgeSet)
    {D : Finset H.Subgraph} (hd : IsDecomposition H D) :
    IsDecomposition G (D.image (Subgraph.map f)) := by
  classical
  constructor
  · intro K hK L hL hne
    obtain ⟨K, hK0, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨L, hL0, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint (K.map f).edgeSet (L.map f).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective hf)
      (hd.1 hK0 hL0 (fun h => hne (congrArg (Subgraph.map f) h)))
  · ext e
    constructor
    · intro h
      obtain ⟨K, _, heK⟩ := Set.mem_iUnion₂.mp h
      exact K.edgeSet_subset heK
    · intro h
      rw [← he] at h
      obtain ⟨a, ha, rfl⟩ := h
      rw [← hd.2] at ha
      obtain ⟨K, hK, haK⟩ := Set.mem_iUnion₂.mp ha
      exact Set.mem_iUnion₂.mpr ⟨K.map f, Finset.mem_image.mpr ⟨K, hK, rfl⟩,
        by rw [Subgraph.edgeSet_map]; exact Set.mem_image_of_mem _ haK⟩

lemma HasDecomposition.map [Fintype V] [Fintype W] {bound : ℕ}
    (h : HasDecomposition H bound) (f : H →g G) (hf : Function.Injective f)
    (he : Sym2.map f '' H.edgeSet = G.edgeSet) : HasDecomposition G bound := by
  classical
  obtain ⟨D, hp, hd, hc⟩ := h
  refine ⟨D.image (Subgraph.map f), ?_, map_isDecomposition f hf he hd,
    Finset.card_image_le.trans hc⟩
  intro K hK
  obtain ⟨K, hK0, rfl⟩ := Finset.mem_image.mp hK
  exact (hp K hK0).map f hf

/-- A graph supported on the range of a vertex map is edge-surjectively covered
by its pullback to the smaller vertex type. -/
lemma image_edgeSet_comap (G : SimpleGraph W) (f : V → W)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f) :
    Sym2.map f '' (G.comap f).edgeSet = G.edgeSet := by
  ext e
  constructor
  · rintro ⟨d, hd, rfl⟩
    induction d using Sym2.ind with
    | _ a b => exact hd
  · induction e using Sym2.ind with
    | _ u v =>
      intro huv
      obtain ⟨a, rfl⟩ := hs u v huv
      obtain ⟨b, rfl⟩ := hs v (f a) huv.symm
      exact ⟨s(a, b), huv, rfl⟩

/-- Apply the uncolored logarithmic helper on any smaller support type. -/
lemma hasDecomposition_of_support [Fintype V] [Fintype W] (G : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f)
    (hs : ∀ u v, G.Adj u v → u ∈ Set.range f) :
    HasDecomposition G ((2 * Nat.log 2 (Fintype.card V) + 3) * Fintype.card V) := by
  have h : HasDecomposition (G.comap f)
      ((2 * Nat.log 2 (Fintype.card V) + 3) * Fintype.card V) :=
    (G.comap f).exists_cycle_edge_decomposition_card_le_log
  exact h.map (Hom.comap f G) hf (image_edgeSet_comap G f hs)

/-- The logarithmic helper expressed using the local decomposition package. -/
lemma hasDecomposition_log [Fintype V] (H : SimpleGraph V) :
    HasDecomposition H ((2 * Nat.log 2 (Fintype.card V) + 3) * Fintype.card V) :=
  H.exists_cycle_edge_decomposition_card_le_log

open scoped Classical in
lemma hasDecomposition_singleEdges [Fintype V] (H : SimpleGraph V) :
    HasDecomposition H H.edgeFinset.card := by
  obtain ⟨D, hp, hd, hc⟩ := H.exists_single_edge_decomposition
  exact ⟨D, fun K hK => Or.inr (hp K hK), hd, hc.le⟩

end ColoredLift
