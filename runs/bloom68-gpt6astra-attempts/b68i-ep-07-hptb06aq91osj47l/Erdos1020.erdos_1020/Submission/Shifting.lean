import Submission.ExtremalBasics

/-!
# Singleton shifting for the Erdős matching problem

Singleton `UV.compression` preserves cardinality, uniformity, and the absence
of a matching of any specified size. Iterating downward singleton compressions
therefore gives a shifted family of the same size. No statement here asserts
matching preservation for general `UV.compression`.

This file does not import `Submission.Spec` or use its unfinished theorems.
-/

namespace Erdos1020.Shifting

variable {n r k : ℕ}

/-- Every edge has exactly `r` vertices. -/
def Uniform (r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ s ∈ F, s.card = r

/-- The family contains no `k` distinct pairwise-disjoint edges. -/
def MatchingFree (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Replacing a vertex by any smaller missing vertex stays in the family. -/
def Shifted (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ s ∈ F, j ∈ s → i ∉ s → insert i (s.erase j) ∈ F

/-- Singleton compression keeps the number of edges. -/
theorem card_singleton_compression (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (UV.compression {i} {j} F).card = F.card :=
  UV.card_compression _ _ _

/-- Singleton compression keeps the size of every edge. -/
theorem Uniform.singleton_compression {F : Finset (Finset (Fin n))}
    (hF : Uniform r F) (i j : Fin n) : Uniform r (UV.compression {i} {j} F) := by
  intro s hs
  rcases UV.mem_compression.mp hs with h | ⟨_, t, ht, rfl⟩
  · exact hF s h.1
  · rw [UV.card_compress (by simp)]
    exact hF t ht

private lemma image_swap_of_mem_notMem {s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ s) (hj : j ∉ s) :
    s.image (Equiv.swap i j) = (s ∪ {j}) \ {i} := by
  apply Finset.coe_injective
  simpa only [Finset.union_singleton, Finset.coe_image, Finset.coe_sdiff,
    Finset.coe_insert, Finset.coe_singleton] using
    (Equiv.image_swap_of_mem_of_notMem (s := (s : Set (Fin n))) hi hj)

private lemma image_swap_of_notMem {s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ s) (hj : j ∉ s) : s.image (Equiv.swap i j) = s := by
  calc
    s.image (Equiv.swap i j) = s.image id := Finset.image_congr fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi) (ne_of_mem_of_not_mem hx hj)
    _ = s := Finset.image_id

/-- Every matching in a singleton-compressed family pulls back to a matching
of the same size in the original family. No uniformity or positivity is needed.
If an edge is new, transpose `i,j` on *all* edges of the matching. -/
theorem exists_matching_of_singleton_compression
    {F M : Finset (Finset (Fin n))} (i j : Fin n)
    (hM : M ⊆ UV.compression {i} {j} F)
    (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∃ M' ⊆ F, M'.card = M.card ∧
      (M' : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  by_cases hMF : M ⊆ F
  · exact ⟨M, hMF, rfl, hd⟩
  obtain ⟨e, heM, heF⟩ := Finset.not_subset.mp hMF
  have hie : i ∈ e := Finset.singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem (hM heM) heF)
  have hje : j ∉ e := Finset.disjoint_singleton_left.mp
    (UV.disjoint_of_mem_compression_of_notMem (hM heM) heF)
  let τ : Finset (Fin n) → Finset (Fin n) := fun s ↦ s.image (Equiv.swap i j)
  refine ⟨M.image τ, ?_, Finset.card_image_of_injective M
    (Finset.image_injective (Equiv.swap i j).injective), ?_⟩
  · intro t ht
    obtain ⟨s, hsM, rfl⟩ := Finset.mem_image.mp ht
    change s.image (Equiv.swap i j) ∈ F
    by_cases hse : s = e
    · subst s
      rw [image_swap_of_mem_notMem hie hje]
      exact UV.sup_sdiff_mem_of_mem_compression_of_notMem (hM heM) heF
    · have his : i ∉ s := fun his ↦
        Finset.disjoint_left.mp (hd heM hsM (Ne.symm hse)) hie his
      have hsF : s ∈ F := by
        by_contra hsF
        exact his (Finset.singleton_subset_iff.mp
          (UV.le_of_mem_compression_of_notMem (hM hsM) hsF))
      by_cases hjs : j ∈ s
      · rw [Equiv.swap_comm i j, image_swap_of_mem_notMem hjs his]
        exact UV.sup_sdiff_mem_of_mem_compression (hM hsM)
          (Finset.singleton_subset_iff.mpr hjs) (Finset.disjoint_singleton_left.mpr his)
      · rw [image_swap_of_notMem his hjs]
        exact hsF
  · intro a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.disjoint_image (Equiv.swap i j).injective).mpr
      (hd hs ht (fun h ↦ hab (congrArg τ h)))

/-- Singleton compression cannot create a matching of size `k`.
This holds for arbitrary `i,j`, hence in particular for `i < j`. -/
theorem MatchingFree.singleton_compression {F : Finset (Finset (Fin n))}
    (hF : MatchingFree k F) (i j : Fin n) :
    MatchingFree k (UV.compression {i} {j} F) := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨M', hM', hc', hd'⟩ := exists_matching_of_singleton_compression i j hM hd
  exact hF ⟨M', hM', hc'.trans hc, hd'⟩

/-- The edge-level form of a nontrivial singleton shift. -/
lemma compress_singleton_of_mem_notMem {i j : Fin n} {s : Finset (Fin n)}
    (hij : i ≠ j) (hj : j ∈ s) (hi : i ∉ s) :
    UV.compress {i} {j} s = insert i (s.erase j) := by
  rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hi)
    (Finset.singleton_subset_iff.mpr hj), Finset.sup_eq_union, Finset.union_singleton,
    Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hij]

/-- Being shifted is exactly being fixed by all downward singleton compressions. -/
theorem shifted_iff_singleton_compression_eq {F : Finset (Finset (Fin n))} :
    Shifted F ↔ ∀ i j : Fin n, i < j → UV.compression {i} {j} F = F := by
  constructor
  · intro h i j hij
    have hc : ∀ s ∈ F, UV.compress {i} {j} s ∈ F := by
      intro s hs
      by_cases hcond : i ∉ s ∧ j ∈ s
      · rw [compress_singleton_of_mem_notMem (ne_of_lt hij) hcond.2 hcond.1]
        exact h i j hij s hs hcond.2 hcond.1
      · simpa only [UV.compress, Finset.disjoint_singleton_left,
          Finset.singleton_subset_iff, if_neg hcond] using hs
    ext s
    constructor
    · intro hs
      rcases UV.mem_compression.mp hs with hs | ⟨_, t, ht, rfl⟩
      · exact hs.1
      · exact hc t ht
    · intro hs
      exact UV.mem_compression.mpr (Or.inl ⟨hs, hc s hs⟩)
  · intro h i j hij s hs hj hi
    have hc := UV.compress_mem_compression (u := ({i} : Finset (Fin n))) (v := {j}) hs
    rwa [h i j hij, compress_singleton_of_mem_notMem (ne_of_lt hij) hj hi] at hc

/-- A natural-number potential for downward singleton compression. -/
def weight (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ s ∈ F, ∑ x ∈ s, x.val

private lemma edge_weight_compress_lt {i j : Fin n} (hij : i < j)
    {s : Finset (Fin n)} (hs : UV.compress {i} {j} s ≠ s) :
    (∑ x ∈ UV.compress {i} {j} s, x.val) < ∑ x ∈ s, x.val := by
  rw [UV.compress, ite_ne_right_iff] at hs
  have hi : i ∉ s := Finset.disjoint_singleton_left.mp hs.1.1
  have hj : j ∈ s := Finset.singleton_subset_iff.mp hs.1.2
  rw [compress_singleton_of_mem_notMem (ne_of_lt hij) hj hi,
    Finset.sum_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
  have hsum := Finset.sum_erase_add s (fun x : Fin n ↦ x.val) hj
  have hv : i.val < j.val := hij
  omega

/-- Any downward singleton compression which changes the family strictly lowers
its weight. This is the termination measure used below. -/
theorem weight_singleton_compression_lt {F : Finset (Finset (Fin n))}
    {i j : Fin n} (hij : i < j) (h : UV.compression {i} {j} F ≠ F) :
    weight (UV.compression {i} {j} F) < weight F := by
  classical
  rw [UV.compression] at h ⊢
  have hmove : ∀ s ∈ {s ∈ F | UV.compress {i} {j} s ∉ F},
      UV.compress {i} {j} s ≠ s := by
    intro s hs heq
    have hs' := Finset.mem_filter.mp hs
    exact hs'.2 (heq.symm ▸ hs'.1)
  have hpart : {s ∈ F | UV.compress {i} {j} s ∈ F} ∪
      {s ∈ F | UV.compress {i} {j} s ∉ F} = F :=
    Finset.filter_union_filter_not_eq _ _
  have hnon : {s ∈ F | UV.compress {i} {j} s ∉ F}.Nonempty := by
    contrapose! h
    rw [Finset.filter_image, h, Finset.image_empty, Finset.union_empty]
    rwa [h, Finset.union_empty] at hpart
  rw [weight, weight, Finset.sum_union UV.compress_disjoint]
  conv_rhs => rw [← hpart]
  rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
    add_lt_add_iff_left, Finset.filter_image, Finset.sum_image UV.compress_injOn]
  exact Finset.sum_lt_sum_of_nonempty hnon fun s hs ↦
    edge_weight_compress_lt hij (hmove s hs)

/-- Every uniform matching-free family can be shifted without changing its
cardinality, its uniformity, or its matching-free property. -/
theorem exists_shifted (F : Finset (Finset (Fin n)))
    (hu : Uniform r F) (hm : MatchingFree k F) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      Uniform r G ∧ MatchingFree k G ∧ Shifted G := by
  classical
  let C : Finset (Finset (Finset (Fin n))) := Finset.univ.filter
    (fun G ↦ G.card = F.card ∧ Uniform r G ∧ MatchingFree k G)
  have hFC : F ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu, hm⟩
  obtain ⟨G, hGC, hmin⟩ := Finset.exists_min_image C weight ⟨F, hFC⟩
  have hG := (Finset.mem_filter.mp hGC).2
  refine ⟨G, hG.1, hG.2.1, hG.2.2, ?_⟩
  apply shifted_iff_singleton_compression_eq.mpr
  intro i j hij
  by_contra hne
  have hc : UV.compression {i} {j} G ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (card_singleton_compression i j G).trans hG.1,
      hG.2.1.singleton_compression i j, hG.2.2.singleton_compression i j⟩
  exact (weight_singleton_compression_lt hij hne).not_ge (hmin _ hc)

/-! ## Hypergraph interface -/

/-- A hypergraph's set-valued edges, represented as finsets of vertices. -/
noncomputable def edgeFamily (H : Hypergraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun s ↦ (s : Set (Fin n)) ∈ H.edgeSet)

@[simp]
lemma mem_edgeFamily {H : Hypergraph (Fin n)} {s : Finset (Fin n)} :
    s ∈ edgeFamily H ↔ (s : Set (Fin n)) ∈ H.edgeSet := by
  classical
  simp [edgeFamily]

/-- Converting the finite edges back to sets recovers precisely the edge set. -/
lemma coe_image_edgeFamily (H : Hypergraph (Fin n)) :
    (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
      (edgeFamily H : Set (Finset (Fin n))) = H.edgeSet := by
  ext e
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact mem_edgeFamily.mp hs
  · intro he
    refine ⟨(Set.toFinite e).toFinset, ?_, (Set.toFinite e).coe_toFinset⟩
    apply mem_edgeFamily.mpr
    simpa only [Set.Finite.coe_toFinset] using he

@[simp]
theorem card_edgeFamily (H : Hypergraph (Fin n)) :
    (edgeFamily H).card = H.edgeSet.ncard := by
  calc
    (edgeFamily H).card = ((fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
        (edgeFamily H : Set (Finset (Fin n)))).ncard := by
      rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    _ = H.edgeSet.ncard := by rw [coe_image_edgeFamily]

theorem uniform_edgeFamily {H : Hypergraph (Fin n)}
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : Uniform r (edgeFamily H) := by
  intro s hs
  simpa only [Set.ncard_coe_finset] using hu _ (mem_edgeFamily.mp hs)

/-- A finset matching gives a set matching of exactly the same size. -/
theorem matchingFree_edgeFamily {H : Hypergraph (Fin n)}
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    MatchingFree k (edgeFamily H) := by
  rintro ⟨M, hM, hc, hd⟩
  apply hm
  refine ⟨(fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
    (M : Set (Finset (Fin n))), ?_, ?_, ?_⟩
  · rintro e ⟨s, hs, rfl⟩
    exact mem_edgeFamily.mp (hM hs)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hc]
  · intro a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact Finset.disjoint_coe.mpr (hd hs ht (fun h ↦
      hab (congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) h)))

/-- The shifting reduction for an arbitrary admissible hypergraph on `Fin n`.
No condition on `H.vertexSet` is needed for this direction. -/
theorem exists_shifted_of_hypergraph (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ∃ G : Finset (Finset (Fin n)), G.card = H.edgeSet.ncard ∧
      Uniform r G ∧ MatchingFree k G ∧ Shifted G := by
  obtain ⟨G, hc, huG, hmG, hsG⟩ := exists_shifted (edgeFamily H)
    (uniform_edgeFamily hu) (matchingFree_edgeFamily hm)
  exact ⟨G, hc.trans (card_edgeFamily H), huG, hmG, hsG⟩

/-- Every count in the existing EMC admissibility predicate has a shifted
finset-family witness with exactly that count. -/
theorem exists_shifted_of_admissibleEdgeCounts {m : ℕ}
    (hm : m ∈ Erdos1020.admissibleEdgeCounts n r k) :
    ∃ G : Finset (Finset (Fin n)), G.card = m ∧
      Uniform r G ∧ MatchingFree k G ∧ Shifted G := by
  obtain ⟨H, _, hu, hM, hc⟩ := hm
  obtain ⟨G, hG, huG, hmG, hsG⟩ := exists_shifted_of_hypergraph H hu hM
  exact ⟨G, hG.trans hc, huG, hmG, hsG⟩

end Erdos1020.Shifting
