import FormalConjecturesUtil

/-!
# Finite left shifting

Singleton UV compression preserves the size and uniformity of a family, and cannot
create a matching. These are foundational reductions only, not an extremal upper
bound for the Erdős matching conjecture.
-/

namespace EMCBasics

open Finset

variable {n r k : ℕ}

/-- The standard left shift, retaining an edge when its shifted copy already exists. -/
def leftShift (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  UV.compression {i} {j} F

/-- Closure under replacing a vertex by any missing smaller vertex. -/
def IsShifted (F : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ F, ∀ i j : Fin n, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

/-- A matching is a subfamily of distinct, pairwise disjoint edges. -/
def HasMatching (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

@[simp] theorem card_leftShift (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (leftShift i j F).card = F.card :=
  UV.card_compression _ _ _

/-- Singleton compression preserves uniformity, including the zero-uniform case. -/
theorem leftShift_uniform (i j : Fin n) (F : Finset (Finset (Fin n)))
    (hu : ∀ e ∈ F, e.card = r) : ∀ e ∈ leftShift i j F, e.card = r := by
  intro e he
  rcases UV.mem_compression.mp he with h | ⟨_, b, hb, rfl⟩
  · exact hu e h.1
  · rw [UV.card_compress (by simp), hu b hb]

private theorem map_swap_of_mem_of_notMem {i j : Fin n} {e : Finset (Fin n)}
    (hi : i ∈ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = (e ⊔ {j}) \ {i} := by
  have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finset.mem_map_equiv, hj]
  · by_cases hxj : x = j
    · subst x
      simp [Finset.mem_map_equiv, hi, hij.symm]
    · simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

private theorem map_swap_of_notMem_notMem {i j : Fin n} {e : Finset (Fin n)}
    (hi : i ∉ e) (hj : j ∉ e) : e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finset.mem_map_equiv, hi, hj]
  · by_cases hxj : x = j
    · subst x
      simp [Finset.mem_map_equiv, hi, hj]
    · simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- A newly created edge contains the left vertex, avoids the right vertex,
and its inverse shift belongs to the original family. -/
theorem leftShift_new_edge {i j : Fin n} {F : Finset (Finset (Fin n))}
    {e : Finset (Fin n)} (he : e ∈ leftShift i j F) (hne : e ∉ F) :
    i ∈ e ∧ j ∉ e ∧ e.map (Equiv.swap i j).toEmbedding ∈ F := by
  have hi : i ∈ e := singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem he hne)
  have hj : j ∉ e := disjoint_singleton_left.mp
    (UV.disjoint_of_mem_compression_of_notMem he hne)
  refine ⟨hi, hj, ?_⟩
  rw [map_swap_of_mem_of_notMem hi hj]
  exact UV.sup_sdiff_mem_of_mem_compression_of_notMem he hne

/-- Every matching in a shifted family pulls back to one of the same size.
If an edge is new, swap the two vertices in *all* matching edges. -/
theorem leftShift_matching_pullback (i j : Fin n) (F M : Finset (Finset (Fin n)))
    (hM : M ⊆ leftShift i j F)
    (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∃ N ⊆ F, N.card = M.card ∧ (N : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  by_cases hsub : M ⊆ F
  · exact ⟨M, hsub, rfl, hd⟩
  obtain ⟨a, ha, haf⟩ := Finset.not_subset.mp hsub
  obtain ⟨hia, _, hswap⟩ := leftShift_new_edge (hM ha) haf
  let f : Finset (Fin n) → Finset (Fin n) :=
    Finset.map (Equiv.swap i j).toEmbedding
  have hf : Function.Injective f := Finset.map_injective _
  refine ⟨M.image f, ?_, Finset.card_image_of_injective M hf, ?_⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    change e.map (Equiv.swap i j).toEmbedding ∈ F
    by_cases hie : i ∈ e
    · have hea : e = a := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hd he ha hne)) hie hia
      simpa only [hea] using hswap
    · by_cases hje : j ∈ e
      · rw [Equiv.swap_comm, map_swap_of_mem_of_notMem hje hie]
        exact UV.sup_sdiff_mem_of_mem_compression (hM he)
          (singleton_subset_iff.mpr hje) (disjoint_singleton_left.mpr hie)
      · rw [map_swap_of_notMem_notMem hie hje]
        by_contra hef
        exact hie (leftShift_new_edge (hM he) hef).1
  · intro b hb c hc hbc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d, hdM, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.disjoint_map _).mpr (hd he hdM (fun h ↦ hbc (congrArg f h)))

/-- Left shifting cannot create a matching of any prescribed size. -/
theorem leftShift_no_matching (i j : Fin n) (F : Finset (Finset (Fin n)))
    (hm : ¬ HasMatching F k) : ¬ HasMatching (leftShift i j F) k := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨N, hN, hcard, hdisj⟩ := leftShift_matching_pullback i j F M hM hd
  exact hm ⟨N, hN, hcard.trans hc, hdisj⟩

/-- The edge operation underlying a nontrivial left shift. -/
theorem compress_singletons_of_mem_of_notMem {i j : Fin n} {e : Finset (Fin n)}
    (hj : j ∈ e) (hi : i ∉ e) :
    UV.compress {i} {j} e = insert i (e.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi)
    (singleton_subset_iff.mpr hj)]
  have hij : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  ext x
  simp only [mem_sdiff, mem_singleton, mem_insert, mem_erase]
  aesop

/-- A family is unchanged exactly when every edge compression is already present. -/
theorem leftShift_eq_self_iff (i j : Fin n) (F : Finset (Finset (Fin n))) :
    leftShift i j F = F ↔ ∀ e ∈ F, UV.compress {i} {j} e ∈ F := by
  constructor
  · intro h e he
    rw [← h]
    exact UV.compress_mem_compression he
  · intro h
    ext e
    constructor
    · intro he
      rcases UV.mem_compression.mp he with he | ⟨_, b, hb, rfl⟩
      · exact he.1
      · exact h b hb
    · intro he
      exact UV.mem_compression.mpr (Or.inl ⟨he, h e he⟩)

/-- The closure definition of shiftedness is equivalent to being fixed by all left shifts. -/
theorem isShifted_iff_leftShift_eq (F : Finset (Finset (Fin n))) :
    IsShifted F ↔ ∀ i j, i < j → leftShift i j F = F := by
  constructor
  · intro h i j hij
    apply (leftShift_eq_self_iff i j F).mpr
    intro e he
    by_cases hc : j ∈ e ∧ i ∉ e
    · rw [compress_singletons_of_mem_of_notMem hc.1 hc.2]
      exact h e he i j hij hc.1 hc.2
    · have hc' : ¬ (Disjoint ({i} : Finset (Fin n)) e ∧ {j} ⊆ e) := by
        simpa only [disjoint_singleton_left, singleton_subset_iff, and_comm] using hc
      simpa only [UV.compress, if_neg hc'] using he
  · intro h e he i j hij hj hi
    have hm := (leftShift_eq_self_iff i j F).mp (h i j hij) e he
    simpa only [compress_singletons_of_mem_of_notMem hj hi] using hm

/-- A natural-valued termination measure: sum of all vertex indices in all edges. -/
def shiftWeight (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, x.val

private theorem edgeWeight_compress_lt {i j : Fin n} (hij : i < j)
    {e : Finset (Fin n)} (hne : UV.compress {i} {j} e ≠ e) :
    (UV.compress {i} {j} e).sum Fin.val < e.sum Fin.val := by
  have hc : Disjoint ({i} : Finset (Fin n)) e ∧ {j} ⊆ e := by
    by_contra hc
    exact hne (by simp only [UV.compress, if_neg hc])
  have hi : i ∉ e := disjoint_singleton_left.mp hc.1
  have hj : j ∈ e := singleton_subset_iff.mp hc.2
  rw [compress_singletons_of_mem_of_notMem hj hi,
    sum_insert (notMem_mono (erase_subset _ _) hi)]
  calc
    i.val + (e.erase j).sum Fin.val < j.val + (e.erase j).sum Fin.val :=
      Nat.add_lt_add_right hij _
    _ = e.sum Fin.val := by simpa only [Nat.add_comm] using sum_erase_add e Fin.val hj

/-- Every left shift which changes the family strictly decreases `shiftWeight`. -/
theorem leftShift_weight_lt {i j : Fin n} (hij : i < j)
    (F : Finset (Finset (Fin n))) (hchange : leftShift i j F ≠ F) :
    shiftWeight (leftShift i j F) < shiftWeight F := by
  classical
  have hnonempty : (F.filter (fun e ↦ UV.compress {i} {j} e ∉ F)).Nonempty := by
    rw [filter_nonempty_iff]
    by_contra h
    push Not at h
    exact hchange ((leftShift_eq_self_iff i j F).mpr h)
  unfold shiftWeight leftShift UV.compression
  rw [sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn]
  rw [← sum_filter_add_sum_filter_not F (fun e ↦ UV.compress {i} {j} e ∈ F)
    (fun e ↦ e.sum Fin.val)]
  apply Nat.add_lt_add_left
  apply sum_lt_sum_of_nonempty hnonempty
  intro e he
  apply edgeWeight_compress_lt hij
  intro heq
  exact (mem_filter.mp he).2 (heq.symm ▸ (mem_filter.mp he).1)

/-- Finite shifting reduction: an equally large shifted uniform family without a
`k`-matching exists whenever the original uniform family has no `k`-matching.
The proof minimizes `shiftWeight` over the finite class of eligible families. -/
theorem exists_shifted_family (F : Finset (Finset (Fin n)))
    (hu : ∀ e ∈ F, e.card = r) (hm : ¬ HasMatching F k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      (∀ e ∈ G, e.card = r) ∧ ¬ HasMatching G k ∧ IsShifted G := by
  classical
  let C : Set (Finset (Finset (Fin n))) :=
    {G | G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧ ¬ HasMatching G k}
  obtain ⟨G, hG, hmin⟩ := Set.exists_min_image C shiftWeight (Set.toFinite C)
    ⟨F, rfl, hu, hm⟩
  refine ⟨G, hG.1, hG.2.1, hG.2.2, (isShifted_iff_leftShift_eq G).mpr ?_⟩
  intro i j hij
  by_contra hchange
  have hC : leftShift i j G ∈ C :=
    ⟨(card_leftShift i j G).trans hG.1, leftShift_uniform i j G hG.2.1,
      leftShift_no_matching i j G hG.2.2⟩
  exact (not_lt_of_ge (hmin _ hC)) (leftShift_weight_lt hij G hchange)

end EMCBasics
