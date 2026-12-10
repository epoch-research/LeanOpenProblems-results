import FormalConjecturesUtil

/-! Compression preserves matching-freeness and produces shifted finite families. -/

namespace Erdos1020
open Finset
variable {α : Type*} [DecidableEq α]

def HasMatching (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id

lemma map_swap_of_mem_notMem {i j : α} {s : Finset α}
    (hi : i ∈ s) (hj : j ∉ s) :
    s.map (Equiv.swap i j).toEmbedding = (s ∪ {j}) \ {i} := by
  have hij : i ≠ j := by rintro rfl; exact hj hi
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finset.mem_map_equiv, Equiv.symm_swap, hj]
  by_cases hxj : x = j
  · subst x
    simp [Finset.mem_map_equiv, Equiv.symm_swap, hi, hij.symm]
  simp [Finset.mem_map_equiv, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

lemma map_swap_of_notMem_notMem {i j : α} {s : Finset α}
    (hi : i ∉ s) (hj : j ∉ s) :
    s.map (Equiv.swap i j).toEmbedding = s := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [Finset.mem_map_equiv, Equiv.symm_swap, hi, hj]
  by_cases hxj : x = j
  · subst x
    simp [Finset.mem_map_equiv, Equiv.symm_swap, hi, hj]
  simp [Finset.mem_map_equiv, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hxi hxj]

lemma mem_compression_new {F : Finset (Finset α)} {i j : α} {s : Finset α}
    (hs : s ∈ UV.compression {i} {j} F) (hsF : s ∉ F) :
    i ∈ s ∧ j ∉ s ∧ s.map (Equiv.swap i j).toEmbedding ∈ F := by
  have hi : i ∈ s := by
    simpa using UV.le_of_mem_compression_of_notMem hs hsF
  have hj : j ∉ s := by
    simpa using UV.disjoint_of_mem_compression_of_notMem hs hsF
  refine ⟨hi, hj, ?_⟩
  rw [map_swap_of_mem_notMem hi hj]
  exact UV.sup_sdiff_mem_of_mem_compression_of_notMem hs hsF

lemma swap_matching_subset {F M : Finset (Finset α)} {i j : α}
    (hMF : M ⊆ UV.compression {i} {j} F)
    (hM : (M : Set (Finset α)).PairwiseDisjoint id)
    {s : Finset α} (hsM : s ∈ M) (hsF : s ∉ F) :
    M.image (Finset.map (Equiv.swap i j).toEmbedding) ⊆ F := by
  obtain ⟨his, hjs, hswap⟩ := mem_compression_new (hMF hsM) hsF
  intro t ht
  obtain ⟨u, huM, rfl⟩ := Finset.mem_image.mp ht
  by_cases hus : u = s
  · subst u
    exact hswap
  have hiu : i ∉ u := by
    intro hiu
    exact Finset.disjoint_left.mp (hM huM hsM hus) hiu his
  have huF : u ∈ F := by
    by_contra huF
    exact hiu (mem_compression_new (hMF huM) huF).1
  by_cases hju : j ∈ u
  · rw [Equiv.swap_comm, map_swap_of_mem_notMem hju hiu]
    apply UV.sup_sdiff_mem_of_mem_compression (hMF huM)
    · simpa using hju
    · simpa using hiu
  · rw [map_swap_of_notMem_notMem hiu hju]
    exact huF

theorem hasMatching_of_compression {F : Finset (Finset α)} {i j : α} {k : ℕ}
    (h : HasMatching (UV.compression {i} {j} F) k) : HasMatching F k := by
  obtain ⟨M, hMF, hcard, hM⟩ := h
  by_cases hsub : M ⊆ F
  · exact ⟨M, hsub, hcard, hM⟩
  obtain ⟨s, hsM, hsF⟩ := Finset.not_subset.mp hsub
  refine ⟨M.image (Finset.map (Equiv.swap i j).toEmbedding),
    swap_matching_subset hMF hM hsM hsF, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Finset.map_injective _)]
    exact hcard
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    apply (Finset.disjoint_map _).mpr
    apply hM ha' hb'
    intro heq
    subst b'
    exact hab rfl

theorem not_hasMatching_compression {F : Finset (Finset α)} {i j : α} {k : ℕ}
    (h : ¬ HasMatching F k) : ¬ HasMatching (UV.compression {i} {j} F) k :=
  fun hm => h (hasMatching_of_compression hm)

/-- Standard left-compressed (shifted) finite families. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → UV.IsCompressed {i} {j} F

def compressionWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ s ∈ F, ∑ x ∈ s, 2 ^ (x : ℕ)

lemma compressionWeight_lt {n : ℕ} {F : Finset (Finset (Fin n))}
    {i j : Fin n} (hij : i < j) (hchange : UV.compression {i} {j} F ≠ F) :
    compressionWeight (UV.compression {i} {j} F) < compressionWeight F := by
  have h_edge : ∀ s ∈ {s ∈ F | UV.compress {i} {j} s ∉ F},
      UV.compress {i} {j} s ≠ s := by
    grind
  have h_union : {s ∈ F | UV.compress {i} {j} s ∈ F} ∪
      {s ∈ F | UV.compress {i} {j} s ∉ F} = F :=
    Finset.filter_union_filter_not_eq _ _
  have h_nonempty : {s ∈ F | UV.compress {i} {j} s ∉ F}.Nonempty := by
    contrapose! hchange
    rw [UV.compression, Finset.filter_image, hchange, Finset.image_empty, Finset.union_empty]
    rwa [hchange, Finset.union_empty] at h_union
  unfold UV.compression
  rw [compressionWeight, compressionWeight, Finset.sum_union UV.compress_disjoint]
  conv_rhs => rw [← h_union]
  rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
    Finset.filter_image, Finset.sum_image UV.compress_injOn]
  refine Finset.sum_lt_sum_of_nonempty h_nonempty fun s hs => ?_
  simp_rw [← Finset.sum_image Fin.val_injective.injOn]
  rw [Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,
    Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono]
  apply UV.toColex_compress_lt_toColex (hU := Finset.singleton_nonempty i)
    (hV := Finset.singleton_nonempty j) _ (h_edge s hs)
  simpa using hij

theorem exists_shifted_of_compression {n : ℕ}
    (P : Finset (Finset (Fin n)) → Prop)
    (hP : ∀ F i j, i < j → P F → P (UV.compression {i} {j} F))
    (F : Finset (Finset (Fin n))) (hF : P F) :
    ∃ G, P G ∧ IsShifted G := by
  classical
  by_cases hshift : IsShifted F
  · exact ⟨F, hF, hshift⟩
  unfold IsShifted at hshift
  push Not at hshift
  obtain ⟨i, j, hij, hchange⟩ := hshift
  exact exists_shifted_of_compression P hP (UV.compression {i} {j} F) (hP F i j hij hF)
termination_by compressionWeight F
decreasing_by exact compressionWeight_lt hij hchange

theorem exists_shifted_matching_free {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hfree : ¬ HasMatching F k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      (G : Set (Finset (Fin n))).Sized r ∧ ¬ HasMatching G k ∧ IsShifted G := by
  let P : Finset (Finset (Fin n)) → Prop := fun G =>
    G.card = F.card ∧ (G : Set (Finset (Fin n))).Sized r ∧ ¬ HasMatching G k
  obtain ⟨G, hG, hshift⟩ := exists_shifted_of_compression P (fun G i j _ hG => by
    refine ⟨?_, ?_, not_hasMatching_compression hG.2.2⟩
    · simpa using hG.1
    · exact hG.2.1.uvCompression (by simp)) F ⟨rfl, hsize, hfree⟩
  exact ⟨G, hG.1, hG.2.1, hG.2.2, hshift⟩
end Erdos1020
