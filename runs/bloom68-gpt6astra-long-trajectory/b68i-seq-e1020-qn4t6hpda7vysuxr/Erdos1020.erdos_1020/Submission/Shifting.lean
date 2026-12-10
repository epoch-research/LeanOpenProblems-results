import Submission.SpecialCases

/-!
# Shifting families without creating matchings

Singleton `UV.compression` preserves cardinality and uniformity and cannot create
matchings, even for nonuniform families or families containing the empty edge.
The matching pullback uses the transposition of the two vertices: if a matching
contains a new edge, this transposition moves it back and simultaneously repairs
the (possible) other edge through the removed vertex.
-/

namespace Erdos1020.Shifting

/-- A matching of exactly `k` distinct, pairwise disjoint edges. -/
def HasMatching {α : Type*} (A : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = k ∧
    (M : Set (Finset α)).PairwiseDisjoint id

/-- The family contains no matching of size `k`. -/
def NoMatching {α : Type*} (A : Finset (Finset α)) (k : ℕ) : Prop :=
  ¬ HasMatching A k

section SingleShift

variable {α : Type*} [DecidableEq α]

/-- The usual singleton shift. An edge is moved only if its replacement is not
already in the family. The order restriction `i < j` is imposed when needed. -/
abbrev shift (i j : α) (A : Finset (Finset α)) : Finset (Finset α) :=
  UV.compression {i} {j} A

/-- Singleton compression on an individual edge is vertex replacement. -/
theorem compress_singleton (i j : α) (e : Finset α) :
    UV.compress {i} {j} e =
      if i ∉ e ∧ j ∈ e then insert i (e.erase j) else e := by
  rw [UV.compress]
  simp only [Finset.disjoint_singleton_left, Finset.singleton_subset_iff]
  split_ifs with h
  · have hji : j ≠ i := ne_of_mem_of_not_mem h.2 h.1
    simp [Finset.sup_eq_union, Finset.union_singleton,
      Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hji.symm]
  · rfl

@[simp]
theorem card_shift (i j : α) (A : Finset (Finset α)) :
    (shift i j A).card = A.card :=
  UV.card_compression _ _ _

/-- Singleton shifts preserve every edge size, including size zero. -/
theorem sized_shift (i j : α) {A : Finset (Finset α)} {r : ℕ}
    (hu : (A : Set (Finset α)).Sized r) :
    (shift i j A : Set (Finset α)).Sized r :=
  Set.Sized.uvCompression (by simp) hu

/-- Transposing a present and an absent vertex is the reverse replacement. -/
theorem map_swap_of_mem_of_notMem {i j : α} {e : Finset α}
    (hi : i ∈ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = (e ∪ {j}) \ {i} := by
  apply Finset.coe_injective
  simpa only [Finset.coe_map, Finset.coe_sdiff, Finset.coe_union,
    Finset.coe_singleton, Equiv.coe_toEmbedding, Set.union_singleton] using
    (Equiv.image_swap_of_mem_of_notMem (s := (e : Set α)) hi hj)

/-- A transposition fixes an edge avoiding both vertices. -/
theorem map_swap_of_notMem_of_notMem {i j : α} {e : Finset α}
    (hi : i ∉ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finset.mem_map_equiv, hi, hj]
  by_cases hxj : x = j
  · subst x
    simp [Finset.mem_map_equiv, hi, hj]
  simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- **Single-shift matching pullback.** Every matching in a singleton compression
comes from a matching of the same size in the original family.

If all its edges are original, there is nothing to do. Otherwise choose a new
edge `e`, which contains `i` and avoids `j`. Disjointness makes every other edge
avoid `i`. Transpose `i` and `j` throughout the matching. The new edge moves back
to an original edge; an edge containing `j` moves to its compressed edge, which
is also original because that edge survived compression. All other edges stay
fixed. The transposition preserves distinctness and disjointness.

No uniformity, nonemptiness, ordering, or inequality of `i` and `j` is required. -/
theorem hasMatching_of_shift (i j : α) {A : Finset (Finset α)} {k : ℕ}
    (hm : HasMatching (shift i j A) k) : HasMatching A k := by
  classical
  obtain ⟨M, hM, hcard, hd⟩ := hm
  by_cases hMA : M ⊆ A
  · exact ⟨M, hMA, hcard, hd⟩
  obtain ⟨e, heM, heA⟩ := Finset.not_subset.mp hMA
  have heC := hM heM
  have hie : i ∈ e := Finset.singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem heC heA)
  have hje : j ∉ e := Finset.disjoint_singleton_left.mp
    (UV.disjoint_of_mem_compression_of_notMem heC heA)
  have heBack : e.map (Equiv.swap i j).toEmbedding ∈ A := by
    rw [map_swap_of_mem_of_notMem hie hje]
    exact UV.sup_sdiff_mem_of_mem_compression_of_notMem heC heA
  let f : Finset α → Finset α := fun t => t.map (Equiv.swap i j).toEmbedding
  refine ⟨M.image f, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp ht
    by_cases hte : t = e
    · simpa [f, hte] using heBack
    have hit : i ∉ t := Finset.disjoint_left.mp (hd heM htM (Ne.symm hte)) hie
    by_cases hjt : j ∈ t
    · change t.map (Equiv.swap i j).toEmbedding ∈ A
      rw [Equiv.swap_comm i j, map_swap_of_mem_of_notMem hjt hit]
      exact UV.sup_sdiff_mem_of_mem_compression (hM htM)
        (Finset.singleton_subset_iff.mpr hjt) (Finset.disjoint_singleton_left.mpr hit)
    · have htA : t ∈ A := by
        by_contra htA
        exact hit (Finset.singleton_subset_iff.mp
          (UV.le_of_mem_compression_of_notMem (hM htM) htA))
      simpa [f, map_swap_of_notMem_of_notMem hit hjt] using htA
  · rw [Finset.card_image_of_injective _ (Finset.map_injective _)]
    exact hcard
  · intro a ha b hb hab
    obtain ⟨a, haM, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbM, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.disjoint_map _).mpr
      (hd haM hbM (fun h => hab (congrArg f h)))

/-- A single shift never creates a forbidden matching. -/
theorem noMatching_shift (i j : α) {A : Finset (Finset α)} {k : ℕ}
    (hm : NoMatching A k) : NoMatching (shift i j A) k :=
  fun h => hm (hasMatching_of_shift i j h)

end SingleShift

section Ordered

variable {α : Type*} [LinearOrder α]

/-- A family is shifted if replacing a present vertex by any smaller absent
vertex gives another edge of the family. -/
def Shifted (A : Finset (Finset α)) : Prop :=
  ∀ ⦃e⦄, e ∈ A → ∀ ⦃i j : α⦄, i < j → j ∈ e → i ∉ e →
    insert i (e.erase j) ∈ A

/-- Closure under downward replacement is equivalent to being fixed by every
downward singleton compression. -/
theorem shifted_iff_shift_eq (A : Finset (Finset α)) :
    Shifted A ↔ ∀ i j, i < j → shift i j A = A := by
  constructor
  · intro hs i j hij
    apply Finset.eq_of_subset_of_card_le ?_ (card_shift i j A).ge
    intro e he
    obtain ⟨he, _⟩ | ⟨_, f, hf, rfl⟩ := UV.mem_compression.mp he
    · exact he
    by_cases h : i ∉ f ∧ j ∈ f
    · rw [compress_singleton, if_pos h]
      exact hs hf hij h.2 h.1
    · rwa [compress_singleton, if_neg h]
  · intro h e he i j hij hj hi
    have hx : UV.compress {i} {j} e ∈ shift i j A := UV.compress_mem_compression he
    rw [h i j hij, compress_singleton, if_pos ⟨hi, hj⟩] at hx
    exact hx

end Ordered

section FiniteGroundSet

variable {n : ℕ}

/-- The sum of the vertex labels over all edges. A nontrivial downward singleton
shift strictly decreases this natural-number potential. -/
def potential (A : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ A, ∑ v ∈ e, v.val

/-- Every edge that moves in a downward singleton shift has smaller weight. -/
theorem edge_potential_compress_lt {i j : Fin n} (hij : i < j) {e : Finset (Fin n)}
    (he : UV.compress {i} {j} e ≠ e) :
    (∑ v ∈ UV.compress {i} {j} e, v.val) < ∑ v ∈ e, v.val := by
  rw [compress_singleton, ite_ne_right_iff] at he
  rw [compress_singleton, if_pos he.1,
    Finset.sum_insert (fun h => he.1.1 (Finset.mem_of_mem_erase h))]
  rw [← Finset.add_sum_erase e (fun v : Fin n => v.val) he.1.2]
  exact Nat.add_lt_add_right hij _

/-- A nontrivial downward singleton shift strictly decreases the family
potential. The stationary and moving edges form disjoint parts of the family,
and compression is injective on the moving part. -/
theorem potential_shift_lt {i j : Fin n} (hij : i < j)
    {A : Finset (Finset (Fin n))} (hne : shift i j A ≠ A) :
    potential (shift i j A) < potential A := by
  classical
  rw [shift, UV.compression] at hne ⊢
  have hmoves : ∀ e ∈ A.filter (fun e => UV.compress {i} {j} e ∉ A),
      UV.compress {i} {j} e ≠ e := by
    intro e he heq
    have h := Finset.mem_filter.mp he
    exact h.2 (heq.symm ▸ h.1)
  have hparts : A.filter (fun e => UV.compress {i} {j} e ∈ A) ∪
      A.filter (fun e => UV.compress {i} {j} e ∉ A) = A :=
    Finset.filter_union_filter_not_eq _ _
  have hnonempty : (A.filter (fun e => UV.compress {i} {j} e ∉ A)).Nonempty := by
    contrapose! hne
    rw [Finset.filter_image, hne, Finset.image_empty, Finset.union_empty]
    rwa [hne, Finset.union_empty] at hparts
  rw [potential, potential, Finset.sum_union UV.compress_disjoint]
  conv_rhs => rw [← hparts]
  rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
    add_lt_add_iff_left, Finset.filter_image, Finset.sum_image UV.compress_injOn]
  exact Finset.sum_lt_sum_of_nonempty hnonempty
    (fun e he => edge_potential_compress_lt hij (hmoves e he))

/-- **Shifting theorem for families without a `k`-matching.** Every finite
`r`-uniform family on `Fin n` has a shifted family of the same size and uniformity
with no `k`-matching, provided the original family has no `k`-matching.

Choose a minimum-potential family among all families with the required
cardinality, uniformity, and matching restriction. A nontrivial downward shift
would remain admissible and have smaller potential, a contradiction.

There are no positivity assumptions on `n`, `r`, or `k`. -/
theorem exists_shifted {r k : ℕ} (A : Finset (Finset (Fin n)))
    (hu : (A : Set (Finset (Fin n))).Sized r) (hm : NoMatching A k) :
    ∃ B : Finset (Finset (Fin n)), Shifted B ∧ B.card = A.card ∧
      (B : Set (Finset (Fin n))).Sized r ∧ NoMatching B k := by
  classical
  let candidates : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun B => B.card = A.card ∧
      (B : Set (Finset (Fin n))).Sized r ∧ NoMatching B k
  have hAcand : A ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu, hm⟩
  obtain ⟨B, hBcand, hmin⟩ := candidates.exists_min_image potential ⟨A, hAcand⟩
  have hB : B.card = A.card ∧ (B : Set (Finset (Fin n))).Sized r ∧ NoMatching B k :=
    (Finset.mem_filter.mp hBcand).2
  refine ⟨B, (shifted_iff_shift_eq B).mpr ?_, hB⟩
  intro i j hij
  by_contra hne
  have hcand : shift i j B ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(card_shift i j B).trans hB.1, sized_shift i j hB.2.1,
      noMatching_shift i j hB.2.2⟩
  exact (hmin _ hcand).not_gt (potential_shift_lt hij hne)

/-- To bound an arbitrary uniform family without a `k`-matching, it suffices to
prove the same bound for shifted families. -/
theorem card_le_of_shifted_bound {r k L : ℕ}
    (hbound : ∀ B : Finset (Finset (Fin n)), Shifted B →
      (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L)
    (A : Finset (Finset (Fin n)))
    (hu : (A : Set (Finset (Fin n))).Sized r) (hm : NoMatching A k) :
    A.card ≤ L := by
  obtain ⟨B, hB, hcard, huB, hmB⟩ := exists_shifted A hu hm
  rw [← hcard]
  exact hbound B hB huB hmB

/-- The unrestricted and shifted versions of any cardinality upper bound are
equivalent. -/
theorem forall_card_le_iff_shifted {r k L : ℕ} :
    (∀ A : Finset (Finset (Fin n)),
      (A : Set (Finset (Fin n))).Sized r → NoMatching A k → A.card ≤ L) ↔
    (∀ B : Finset (Finset (Fin n)), Shifted B →
      (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L) := by
  constructor
  · intro h B _ hu hm
    exact h B hu hm
  · intro h A hu hm
    exact card_le_of_shifted_bound h A hu hm

end FiniteGroundSet

section SetFamilyAndExtremal

variable {n r k L : ℕ}

/-- The shifting theorem for set-valued edge families, using the cardinality- and
matching-preserving conversion in `Submission.SpecialCases`. -/
theorem exists_shifted_of_setFamily (E : Set (Set (Fin n)))
    (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ∃ B : Finset (Finset (Fin n)), Shifted B ∧ B.card = E.ncard ∧
      (B : Set (Finset (Fin n))).Sized r ∧ NoMatching B k := by
  have hm' : NoMatching (Bounds.toFinsetFamily E) k :=
    fun h => hm ((Bounds.matching_toFinsetFamily_iff E k).mp h)
  obtain ⟨B, hB, hcard, huB, hmB⟩ := exists_shifted (Bounds.toFinsetFamily E)
    (Bounds.toFinsetFamily_sized E r hu) hm'
  exact ⟨B, hB, hcard.trans (Bounds.card_toFinsetFamily E), huB, hmB⟩

/-- A shifted-family upper bound applies to every set-valued edge family. -/
theorem set_card_le_of_shifted_bound
    (hbound : ∀ B : Finset (Finset (Fin n)), Shifted B →
      (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L)
    (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) : E.ncard ≤ L := by
  obtain ⟨B, hB, hcard, huB, hmB⟩ := exists_shifted_of_setFamily E hu hm
  rw [← hcard]
  exact hbound B hB huB hmB

/-- In particular, a shifted-family upper bound applies to hypergraphs. -/
theorem edge_bound_of_shifted_bound
    (hbound : ∀ B : Finset (Finset (Fin n)), Shifted B →
      (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L)
    (H : Hypergraph (Fin n)) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ L :=
  set_card_le_of_shifted_bound hbound H.edgeSet hu hm

/-- To bound the extremal number, it suffices to bound shifted finite families.
This theorem depends only on the verified definitions and results in `Bounds`,
not on `Submission.Spec` or the matching conjecture. -/
theorem extremal_le_of_shifted_bound
    (hbound : ∀ B : Finset (Finset (Fin n)), Shifted B →
      (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L) :
    Bounds.extremal n r k ≤ L := by
  apply (Bounds.extremal_le_iff n r k L).mpr
  intro H _ hu hm
  exact edge_bound_of_shifted_bound hbound H hu hm

/-- Every admissible finset family is represented by a hypergraph in the
extremal definition, so its cardinality is at most the extremal number. -/
theorem card_le_extremal (A : Finset (Finset (Fin n)))
    (hu : (A : Set (Finset (Fin n))).Sized r) (hm : NoMatching A k) :
    A.card ≤ Bounds.extremal n r k := by
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := ((↑) : Finset (Fin n) → Set (Fin n)) '' (A : Set (Finset (Fin n)))
      subset_vertexSet_of_mem_edgeSet' := by intros; exact Set.subset_univ _ }
  have hA : Bounds.toFinsetFamily H.edgeSet = A := by
    ext e
    rw [Bounds.mem_toFinsetFamily]
    change (∃ f ∈ A, (f : Set (Fin n)) = (e : Set (Fin n))) ↔ e ∈ A
    simp only [Finset.coe_inj, exists_eq_right]
  have huH : ∀ e ∈ H.edgeSet, e.ncard = r := by
    rintro _ ⟨e, he, rfl⟩
    simpa using hu he
  have hmH : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
    intro h
    apply hm
    have h' := (Bounds.matching_toFinsetFamily_iff H.edgeSet k).mpr h
    rwa [hA] at h'
  have hcard : A.card = H.edgeSet.ncard := by
    rw [← Bounds.card_toFinsetFamily H.edgeSet, hA]
  rw [hcard]
  exact Bounds.edge_count_le_extremal n r k H rfl huH hmH

/-- An exact upper-bound criterion: the extremal number is at most `L` if and
only if all shifted admissible finset families have at most `L` edges. -/
theorem extremal_le_iff_shifted :
    Bounds.extremal n r k ≤ L ↔
      ∀ B : Finset (Finset (Fin n)), Shifted B →
        (B : Set (Finset (Fin n))).Sized r → NoMatching B k → B.card ≤ L := by
  constructor
  · intro h B _ hu hm
    exact (card_le_extremal B hu hm).trans h
  · exact extremal_le_of_shifted_bound

end SetFamilyAndExtremal

end Erdos1020.Shifting
