import Submission.FiniteModel
import Mathlib.Combinatorics.SetFamily.Compression.UV

/-!
# Shifting finite uniform families

Singleton UV-compressions preserve cardinality and uniformity and do not create
matchings. A strictly decreasing sum of vertex labels gives a shifted replacement.
The set-family interface is the one in `Submission.FiniteModel`.

For a shifted `r`-uniform family with no `k`-matching, the last-vertex link
has no `k`-matching when `r * k ≤ n`. Splitting into deletion and link gives
`maximum n r k ≤ maximum (n-1) r k + maximum (n-1) (r-1) k` for positive
`r, k` above this threshold. The shifting statements include both preservation
of every `MatchingFree` condition and an explicit numeric `matchingNumber` bound.

This file does not import `Submission.Spec` or assert the general Erdős matching
conjecture.
-/

namespace ErdosMatching

namespace Shifting

open Finset

variable {α : Type*} [DecidableEq α]

/-- Singleton UV-compression: move vertex `j` to vertex `i`, unless the new
edge is already in the family. -/
def ijcompress (i j : α) (A : Finset (Finset α)) : Finset (Finset α) :=
  UV.compression {i} {j} A

/-- No `k` distinct, pairwise disjoint members of a finite family. -/
def Free (A : Finset (Finset α)) (k : ℕ) : Prop :=
  ¬ ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = k ∧
    (M : Set (Finset α)).PairwiseDisjoint id

@[simp]
theorem card_ijcompress (i j : α) (A : Finset (Finset α)) :
    (ijcompress i j A).card = A.card := UV.card_compression _ _ _

theorem sized_ijcompress {r : ℕ} {A : Finset (Finset α)}
    (hA : (A : Set (Finset α)).Sized r) (i j : α) :
    (ijcompress i j A : Set (Finset α)).Sized r :=
  hA.uvCompression (by simp)

/-- The permutation of an edge that exchanges two vertices. -/
def swapEdge (i j : α) (s : Finset α) : Finset α := s.image (Equiv.swap i j)

lemma swapEdge_injective (i j : α) : Function.Injective (swapEdge i j) :=
  Finset.image_injective (Equiv.swap i j).injective

lemma swapEdge_of_mem_notMem {i j : α} {s : Finset α} (hi : i ∈ s) (hj : j ∉ s) :
    swapEdge i j s = (s ⊔ {j}) \ {i} := by
  apply Finset.coe_injective
  simpa [swapEdge, Finset.sup_eq_union, Set.union_singleton] using
    (Equiv.image_swap_of_mem_of_notMem (s := (s : Set α)) hi hj)

lemma swapEdge_of_notMem_notMem {i j : α} {s : Finset α}
    (hi : i ∉ s) (hj : j ∉ s) : swapEdge i j s = s := by
  calc
    swapEdge i j s = s.image id := Finset.image_congr fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi) (ne_of_mem_of_not_mem hx hj)
    _ = s := Finset.image_id

lemma swapEdge_mem_of_new {i j : α} {A : Finset (Finset α)} {s : Finset α}
    (hs : s ∈ ijcompress i j A) (hnew : s ∉ A) : swapEdge i j s ∈ A := by
  have hi : i ∈ s := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hs hnew)
  have hj : j ∉ s := disjoint_singleton_left.mp
    (UV.disjoint_of_mem_compression_of_notMem hs hnew)
  rw [swapEdge_of_mem_notMem hi hj]
  exact UV.sup_sdiff_mem_of_mem_compression_of_notMem hs hnew

lemma swapEdge_mem_of_notMem {i j : α} {A : Finset (Finset α)} {s : Finset α}
    (hs : s ∈ ijcompress i j A) (hi : i ∉ s) : swapEdge i j s ∈ A := by
  have hsA : s ∈ A := by
    by_contra h
    exact hi (singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hs h))
  by_cases hj : j ∈ s
  · have h := UV.sup_sdiff_mem_of_mem_compression hs
      (singleton_subset_iff.mpr hj) (disjoint_singleton_left.mpr hi)
    have heq : swapEdge i j s = (s ⊔ {i}) \ {j} := by
      simpa only [swapEdge, Equiv.swap_comm] using swapEdge_of_mem_notMem hj hi
    rwa [heq]
  · rw [swapEdge_of_notMem_notMem hi hj]
    exact hsA

/-- A matching in a compression pulls back to a matching of the same size.
If it contains a new edge, exchange `i` and `j` on the entire matching. Only
that new edge can contain `i`, so every exchanged edge belongs to the old family. -/
theorem ijcompress_matching_pullback {i j : α} {A M : Finset (Finset α)}
    (hM : M ⊆ ijcompress i j A) (hD : (M : Set (Finset α)).PairwiseDisjoint id) :
    ∃ N : Finset (Finset α), N ⊆ A ∧ N.card = M.card ∧
      (N : Set (Finset α)).PairwiseDisjoint id := by
  by_cases hMA : M ⊆ A
  · exact ⟨M, hMA, rfl, hD⟩
  obtain ⟨a, haM, haA⟩ := Finset.not_subset.mp hMA
  have hi : i ∈ a := singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem (hM haM) haA)
  refine ⟨M.image (swapEdge i j), ?_,
    Finset.card_image_of_injective _ (swapEdge_injective i j), ?_⟩
  · intro b hb
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hb
    by_cases hsa : s = a
    · subst s
      exact swapEdge_mem_of_new (hM haM) haA
    · apply swapEdge_mem_of_notMem (hM hs)
      intro his
      exact disjoint_left.mp (hD haM hs (Ne.symm hsa)) hi his
  · intro b hb c hc hbc
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    apply (Finset.disjoint_image (Equiv.swap i j).injective).mpr
    exact hD hs ht (fun h => hbc (congrArg (swapEdge i j) h))

/-- In particular, singleton compression never increases matching number,
expressed simultaneously at every forbidden matching size. -/
theorem free_ijcompress {A : Finset (Finset α)} {k : ℕ}
    (hA : Free A k) (i j : α) : Free (ijcompress i j A) k := by
  rintro ⟨M, hM, hMk, hD⟩
  obtain ⟨N, hN, hNM, hND⟩ := ijcompress_matching_pullback hM hD
  exact hA ⟨N, hN, hNM.trans hMk, hND⟩

/-- The single-edge version of an elementary shift. -/
lemma compress_singletons (i j : α) (s : Finset α) :
    UV.compress {i} {j} s = if i ∉ s ∧ j ∈ s then insert i (s.erase j) else s := by
  unfold UV.compress
  simp only [disjoint_singleton_left, singleton_subset_iff]
  split_ifs with h
  · have hij : i ≠ j := by rintro rfl; exact h.1 h.2
    ext x
    simp only [Finset.sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    aesop
  · rfl

/-- A family is shifted if every compression from a larger vertex to a smaller
one fixes it. -/
def IsShifted {n : ℕ} (A : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ijcompress i j A = A

lemma IsShifted.mem {n : ℕ} {A : Finset (Finset (Fin n))} (hA : IsShifted A)
    {i j : Fin n} (hij : i < j) {s : Finset (Fin n)} (hs : s ∈ A)
    (hi : i ∉ s) (hj : j ∈ s) : insert i (s.erase j) ∈ A := by
  have h := UV.compress_mem_compression (u := {i}) (v := {j}) hs
  change UV.compress {i} {j} s ∈ ijcompress i j A at h
  simpa [hA i j hij, compress_singletons, hi, hj] using h

/-- The sum of vertex labels in one edge. -/
def edgeWeight {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ x ∈ s, x.val

/-- A natural-number potential for repeated singleton compressions. -/
def familyWeight {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ := ∑ s ∈ A, edgeWeight s

lemma edgeWeight_compress_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {s : Finset (Fin n)} (h : UV.compress {i} {j} s ≠ s) :
    edgeWeight (UV.compress {i} {j} s) < edgeWeight s := by
  rw [compress_singletons] at h ⊢
  split_ifs at h ⊢ with hs
  · have hi : i ∉ s.erase j := notMem_mono (erase_subset _ _) hs.1
    simp only [edgeWeight, sum_insert hi]
    have heq := sum_erase_add s (fun x : Fin n => x.val) hs.2
    have hval : i.val < j.val := hij
    omega
  · exact (h rfl).elim

/-- Every nontrivial downward compression strictly decreases the potential. -/
theorem familyWeight_ijcompress_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {A : Finset (Finset (Fin n))} (h : ijcompress i j A ≠ A) :
    familyWeight (ijcompress i j A) < familyWeight A := by
  change UV.compression {i} {j} A ≠ A at h
  unfold ijcompress
  rw [UV.compression] at h ⊢
  have hmove : ∀ s ∈ {s ∈ A | UV.compress {i} {j} s ∉ A},
      UV.compress {i} {j} s ≠ s := by
    intro s hs heq
    exact (mem_filter.mp hs).2 (heq.symm ▸ (mem_filter.mp hs).1)
  have hsplit : {s ∈ A | UV.compress {i} {j} s ∈ A} ∪
      {s ∈ A | UV.compress {i} {j} s ∉ A} = A := filter_union_filter_not_eq _ _
  have hne : {s ∈ A | UV.compress {i} {j} s ∉ A}.Nonempty := by
    contrapose! h
    rw [filter_image, h, image_empty, union_empty]
    rwa [h, union_empty] at hsplit
  rw [familyWeight, familyWeight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← hsplit]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
    filter_image, sum_image UV.compress_injOn]
  exact sum_lt_sum_of_nonempty hne fun s hs => edgeWeight_compress_lt hij (hmove s hs)

/-- Repeated singleton compression terminates at a shifted family. It preserves
cardinality and uniformity, and simultaneously preserves every matching-free
condition; no positivity hypotheses are needed. -/
theorem exists_shifted {n r : ℕ} (A : Finset (Finset (Fin n)))
    (hA : (A : Set (Finset (Fin n))).Sized r) :
    ∃ B : Finset (Finset (Fin n)), B.card = A.card ∧
      (B : Set (Finset (Fin n))).Sized r ∧ IsShifted B ∧
      ∀ k, Free A k → Free B k := by
  classical
  by_cases hshift : IsShifted A
  · exact ⟨A, rfl, hA, hshift, fun _ h => h⟩
  simp only [IsShifted, not_forall] at hshift
  obtain ⟨i, j, hij, hchange⟩ := hshift
  obtain ⟨B, hcard, hsize, hB, hfree⟩ :=
    exists_shifted (ijcompress i j A) (sized_ijcompress hA i j)
  exact ⟨B, hcard.trans (card_ijcompress i j A), hsize, hB,
    fun k h => hfree k (free_ijcompress h i j)⟩
termination_by familyWeight A
decreasing_by exact familyWeight_ijcompress_lt hij hchange

/-- Interpret a finite family of finsets as a family of sets. -/
def asSets (A : Finset (Finset α)) : Set (Set α) :=
  (fun s : Finset α => (s : Set α)) '' (A : Set (Finset α))

/-- Encode a family over a finite vertex type by finsets. -/
noncomputable def asFinsets [Fintype α] (F : Set (Set α)) : Finset (Finset α) := by
  classical
  exact F.toFinset.image (fun e => e.toFinset)

omit [DecidableEq α] in
@[simp]
lemma coe_mem_asSets {A : Finset (Finset α)} {s : Finset α} :
    (s : Set α) ∈ asSets A ↔ s ∈ A := by
  simp [asSets]

omit [DecidableEq α] in
@[simp]
lemma mem_asSets [Fintype α] {A : Finset (Finset α)} {e : Set α}
    [DecidablePred (· ∈ e)] :
    e ∈ asSets A ↔ e.toFinset ∈ A := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro he
    exact ⟨e.toFinset, he, Set.coe_toFinset e⟩

@[simp]
lemma toFinset_mem_asFinsets [Fintype α] {F : Set (Set α)} {e : Set α}
    [DecidablePred (· ∈ e)] :
    e.toFinset ∈ asFinsets F ↔ e ∈ F := by
  classical
  simp [asFinsets, Set.toFinset_inj]

@[simp]
lemma asSets_asFinsets [Fintype α] (F : Set (Set α)) : asSets (asFinsets F) = F := by
  classical
  ext e
  simp

omit [DecidableEq α] in
@[simp]
lemma ncard_asSets (A : Finset (Finset α)) : (asSets A).ncard = A.card := by
  rw [asSets, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

@[simp]
lemma card_asFinsets [Fintype α] (F : Set (Set α)) : (asFinsets F).card = F.ncard := by
  rw [← ncard_asSets, asSets_asFinsets]

omit [DecidableEq α] in
lemma uniform_asSets_iff {A : Finset (Finset α)} {r : ℕ} :
    Uniform (asSets A) r ↔ (A : Set (Finset α)).Sized r := by
  constructor
  · intro h s hs
    simpa using h (s : Set α) (coe_mem_asSets.mpr hs)
  · intro h e he
    obtain ⟨s, hs, rfl⟩ := he
    simpa using h hs

/-- The finite and set encodings have exactly the same matchings. -/
lemma matchingFree_asSets_iff [Fintype α] {A : Finset (Finset α)} {k : ℕ} :
    MatchingFree (asSets A) k ↔ Free A k := by
  classical
  constructor
  · intro h
    rintro ⟨M, hM, hcard, hD⟩
    apply h
    refine ⟨asSets M, ?_, (ncard_asSets M).trans hcard, ?_⟩
    · rintro e ⟨s, hs, rfl⟩
      exact coe_mem_asSets.mpr (hM hs)
    · rintro e ⟨s, hs, rfl⟩ f ⟨t, ht, rfl⟩ hst
      exact Finset.disjoint_coe.mpr (hD hs ht (fun heq => hst (congrArg SetLike.coe heq)))
  · intro h
    rintro ⟨M, hM, hcard, hD⟩
    apply h
    refine ⟨asFinsets M, ?_, (card_asFinsets M).trans hcard, ?_⟩
    · intro s hs
      obtain ⟨e, he, rfl⟩ := mem_image.mp hs
      exact mem_asSets.mp (hM (Set.mem_toFinset.mp he))
    · intro s hs t ht hst
      obtain ⟨e, he, rfl⟩ := mem_image.mp hs
      obtain ⟨f, hf, rfl⟩ := mem_image.mp ht
      exact Set.disjoint_toFinset.mpr
        (hD (Set.mem_toFinset.mp he) (Set.mem_toFinset.mp hf)
          (fun heq => hst (by rw [heq])))

end Shifting

/-- Closure under replacing a vertex by any smaller vertex not already in the
edge. This is the usual notion of a shifted set family. -/
def Shifted {n : ℕ} (F : Set (Set (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e \ {j}) ∈ F

namespace Shifting

lemma shifted_asSets {n : ℕ} {A : Finset (Finset (Fin n))} (hA : IsShifted A) :
    Shifted (asSets A) := by
  classical
  intro i j hij e he hj hi
  obtain ⟨s, hs, rfl⟩ := he
  have h := hA.mem hij hs hi hj
  refine ⟨insert i (s.erase j), h, ?_⟩
  ext x
  simp [and_comm]

end Shifting

/-- Elementary shifting on the set-family interface. -/
noncomputable def ijShift {n : ℕ} (i j : Fin n) (F : Set (Set (Fin n))) :
    Set (Set (Fin n)) :=
  Shifting.asSets (Shifting.ijcompress i j (Shifting.asFinsets F))

@[simp]
theorem ijShift_ncard {n : ℕ} (i j : Fin n) (F : Set (Set (Fin n))) :
    (ijShift i j F).ncard = F.ncard := by
  simp [ijShift]

theorem Uniform.ijShift {n r : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (i j : Fin n) : Uniform (ijShift i j F) r := by
  apply Shifting.uniform_asSets_iff.mpr
  apply Shifting.sized_ijcompress
  apply Shifting.uniform_asSets_iff.mp
  simpa using hU

/-- Shifting cannot create a matching, for any matching size (including zero). -/
theorem MatchingFree.ijShift {n k : ℕ} {F : Set (Set (Fin n))}
    (hM : MatchingFree F k) (i j : Fin n) : MatchingFree (ijShift i j F) k := by
  apply Shifting.matchingFree_asSets_iff.mpr
  apply Shifting.free_ijcompress
  apply Shifting.matchingFree_asSets_iff.mp
  simpa using hM

/-- Every finite uniform family has an equally large shifted replacement that
has no larger matching number, expressed at every matching threshold. -/
theorem exists_shifted_replacement {n r : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) :
    ∃ G : Set (Set (Fin n)), Uniform G r ∧ Shifted G ∧ G.ncard = F.ncard ∧
      ∀ k, MatchingFree F k → MatchingFree G k := by
  have hA : (Shifting.asFinsets F : Set (Finset (Fin n))).Sized r := by
    apply Shifting.uniform_asSets_iff.mp
    simpa using hU
  obtain ⟨B, hcard, hsize, hshift, hfree⟩ := Shifting.exists_shifted _ hA
  refine ⟨Shifting.asSets B, Shifting.uniform_asSets_iff.mpr hsize,
    Shifting.shifted_asSets hshift, ?_, ?_⟩
  · simpa using hcard
  · intro k hM
    apply Shifting.matchingFree_asSets_iff.mpr
    apply hfree
    apply Shifting.matchingFree_asSets_iff.mp
    simpa using hM
/-- The largest cardinality of a matching in a family on `Fin n`. -/
noncomputable def matchingNumber {n : ℕ} (F : Set (Set (Fin n))) : ℕ :=
  sSup {k : ℕ | ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id}

namespace Shifting

lemma matchingSizes_bddAbove {n : ℕ} (F : Set (Set (Fin n))) :
    BddAbove {k : ℕ | ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id} := by
  refine ⟨F.ncard, ?_⟩
  rintro k ⟨M, hM, rfl, _⟩
  exact Set.ncard_le_ncard hM

lemma matchingSizes_nonempty {n : ℕ} (F : Set (Set (Fin n))) :
    {k : ℕ | ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id}.Nonempty :=
  ⟨0, ∅, Set.empty_subset _, Set.ncard_empty _, Set.pairwiseDisjoint_empty⟩

end Shifting

/-- The matching number is realized by an actual matching, including for the
empty family. -/
theorem matchingNumber_attained {n : ℕ} (F : Set (Set (Fin n))) :
    ∃ M ⊆ F, M.ncard = matchingNumber F ∧ M.PairwiseDisjoint id :=
  Nat.sSup_mem (Shifting.matchingSizes_nonempty F) (Shifting.matchingSizes_bddAbove F)

/-- Simultaneous preservation of all forbidden matching sizes implies the
numeric comparison of matching numbers. -/
theorem matchingNumber_le_of_matchingFree_imp {n : ℕ} {F G : Set (Set (Fin n))}
    (h : ∀ k, MatchingFree F k → MatchingFree G k) : matchingNumber G ≤ matchingNumber F := by
  apply csSup_le_csSup (Shifting.matchingSizes_bddAbove F) (Shifting.matchingSizes_nonempty G)
  intro k hk
  by_contra hnot
  exact h k hnot hk

/-- Elementary shifting does not increase the matching number. -/
theorem matchingNumber_ijShift_le {n : ℕ} (i j : Fin n) (F : Set (Set (Fin n))) :
    matchingNumber (ijShift i j F) ≤ matchingNumber F :=
  matchingNumber_le_of_matchingFree_imp (fun _ h => h.ijShift i j)

/-- Numeric matching-number form of the shifted-replacement theorem. -/
theorem exists_shifted_replacement_matchingNumber {n r : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) :
    ∃ G : Set (Set (Fin n)), Uniform G r ∧ Shifted G ∧ G.ncard = F.ncard ∧
      matchingNumber G ≤ matchingNumber F := by
  obtain ⟨G, hGU, hGS, hcard, hGM⟩ := exists_shifted_replacement hU
  exact ⟨G, hGU, hGS, hcard, matchingNumber_le_of_matchingFree_imp hGM⟩

/-- The edges avoiding the last vertex, relabelled onto `Fin n`. -/
def lastDeletion {n : ℕ} (F : Set (Set (Fin (n + 1)))) : Set (Set (Fin n)) :=
  {e | Fin.castSucc '' e ∈ F}

/-- The link of the last vertex, relabelled onto `Fin n`. -/
def lastLink {n : ℕ} (F : Set (Set (Fin (n + 1)))) : Set (Set (Fin n)) :=
  {e | insert (Fin.last n) (Fin.castSucc '' e) ∈ F}

namespace Shifting

lemma last_notMem_image_castSucc {n : ℕ} (e : Set (Fin n)) :
    Fin.last n ∉ Fin.castSucc '' e := by
  rintro ⟨x, _, hx⟩
  exact Fin.castSucc_ne_last x hx

lemma image_castSucc_injective (n : ℕ) :
    Function.Injective (Set.image (Fin.castSucc : Fin n → Fin (n + 1))) :=
  Set.image_injective.mpr (Fin.castSucc_injective n)

lemma insert_last_image_injective (n : ℕ) :
    Function.Injective (fun e : Set (Fin n) => insert (Fin.last n) (Fin.castSucc '' e)) := by
  intro e f h
  ext x
  have hx := Set.ext_iff.mp h x.castSucc
  simpa [Set.mem_image, Fin.castSucc_inj, Fin.castSucc_ne_last] using hx

end Shifting

theorem Uniform.lastDeletion {n r : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hU : Uniform F r) : Uniform (lastDeletion F) r := by
  intro e he
  have h := hU _ he
  rwa [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at h

theorem Uniform.lastLink {n r : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hU : Uniform F r) : Uniform (lastLink F) (r - 1) := by
  intro e he
  have h := hU _ he
  rw [Set.ncard_insert_of_notMem (Shifting.last_notMem_image_castSucc e),
    Set.ncard_image_of_injective _ (Fin.castSucc_injective n)] at h
  omega

/-- Deletion is matching-free without any shiftedness assumption. -/
theorem MatchingFree.lastDeletion {n k : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hM : MatchingFree F k) : MatchingFree (lastDeletion F) k := by
  rintro ⟨M, hMsub, hcard, hD⟩
  apply hM
  refine ⟨Set.image (Set.image Fin.castSucc) M, ?_, ?_, ?_⟩
  · rintro e ⟨s, hs, rfl⟩
    exact hMsub hs
  · rw [Set.ncard_image_of_injective _ (Shifting.image_castSucc_injective n), hcard]
  · rintro e ⟨s, hs, rfl⟩ f ⟨t, ht, rfl⟩ hst
    apply (Set.disjoint_image_iff (Fin.castSucc_injective n)).mpr
    exact hD hs ht (fun h => hst (congrArg (Set.image Fin.castSucc) h))

/-- In a shifted family a link edge can be extended by *any* vertex outside it,
not just by the last vertex. -/
theorem Shifted.insert_mem_of_mem_lastLink {n : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hS : Shifted F) {e : Set (Fin n)} (he : e ∈ lastLink F)
    {x : Fin (n + 1)} (hx : x ∉ Fin.castSucc '' e) :
    insert x (Fin.castSucc '' e) ∈ F := by
  by_cases hlast : x = Fin.last n
  · subst x
    exact he
  have h := hS x (Fin.last n) (Fin.lt_last_iff_ne_last.mpr hlast)
    (insert (Fin.last n) (Fin.castSucc '' e)) he (by simp)
    (by simpa only [Set.mem_insert_iff, not_or] using And.intro hlast hx)
  rw [Set.insert_sdiff_of_mem _ (by simp),
    Set.sdiff_singleton_eq_self (Shifting.last_notMem_image_castSucc e)] at h
  exact h

/-- The last-vertex link of a shifted `r`-uniform, `k`-matching-free family is
itself `k`-matching-free when there are at least `r * k` vertices.

A hypothetical matching in the link uses `(r-1)*k` vertices. Choose `k` distinct
unused vertices and use shiftedness to extend its edges to a matching in `F`. -/
theorem Shifted.lastLink_matchingFree {n r k : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hS : Shifted F) (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hn : r * k ≤ n + 1) : MatchingFree (lastLink F) k := by
  classical
  rintro ⟨M, hML, hcard, hD⟩
  have hUM : Uniform M (r - 1) := fun e he => hU.lastLink e (hML he)
  have hUnion : (⋃₀ M).ncard = (r - 1) * k := by
    rw [hUM.ncard_sUnion hD, hcard]
  let U : Set (Fin (n + 1)) := (Fin.castSucc '' ⋃₀ M)ᶜ
  have hUcard : U.ncard = n + 1 - (r - 1) * k := by
    dsimp only [U]
    rw [Set.ncard_compl, Set.ncard_image_of_injective _ (Fin.castSucc_injective n),
      Nat.card_fin, hUnion]
  have hmul : (r - 1) * k + k = r * k := by
    calc
      (r - 1) * k + k = (r - 1 + 1) * k := by ring
      _ = r * k := by rw [Nat.sub_add_cancel hr]
  have hle : Fintype.card M ≤ Fintype.card U := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard, hUcard]
    omega
  let f : M ↪ U := Classical.choice (Function.Embedding.nonempty_of_card_le hle)
  let g : M → Set (Fin (n + 1)) := fun e => insert (f e).val (Fin.castSucc '' e.val)
  have hfresh (e d : M) : (f e).val ∉ Fin.castSucc '' d.val := by
    rintro ⟨x, hx, hxe⟩
    exact (f e).property ⟨x, Set.mem_sUnion.mpr ⟨d.val, d.property, hx⟩, hxe⟩
  have hgD (e d : M) (hed : e ≠ d) : Disjoint (g e) (g d) := by
    dsimp only [g]
    rw [Set.disjoint_insert_left, Set.disjoint_insert_right]
    refine ⟨?_, hfresh d e, ?_⟩
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun h => hed (f.injective (Subtype.ext h)), hfresh e d⟩
    · apply (Set.disjoint_image_iff (Fin.castSucc_injective n)).mpr
      exact hD e.property d.property (fun h => hed (Subtype.ext h))
  have hginj : Function.Injective g := by
    intro e d heq
    by_contra hed
    have hx : (f e).val ∈ g e := by simp [g]
    exact Set.disjoint_left.mp (hgD e d hed) hx (heq ▸ hx)
  apply hM
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro e ⟨s, rfl⟩
    exact hS.insert_mem_of_mem_lastLink (hML s.property) (hfresh s s)
  · rw [Set.ncard_range_of_injective hginj, Nat.card_coe_set_eq, hcard]
  · rintro e ⟨s, rfl⟩ d ⟨t, rfl⟩ hst
    exact hgD s t (fun h => hst (congrArg g h))
namespace Shifting

lemma image_preimage_castSucc {n : ℕ} (e : Set (Fin (n + 1))) :
    Fin.castSucc '' (Fin.castSucc ⁻¹' e) = e \ {Fin.last n} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, Fin.castSucc_ne_last y⟩
  · rintro ⟨hx, hlast⟩
    obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
    exact ⟨y, hx, rfl⟩

end Shifting

/-- Exact deletion/link decomposition of the number of edges. -/
theorem ncard_lastDeletion_add_lastLink {n : ℕ} (F : Set (Set (Fin (n + 1)))) :
    F.ncard = (lastDeletion F).ncard + (lastLink F).ncard := by
  let A := Set.image (Set.image Fin.castSucc) (lastDeletion F)
  let B := (fun e : Set (Fin n) => insert (Fin.last n) (Fin.castSucc '' e)) '' lastLink F
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro e ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have hlast : Fin.last n ∈ Fin.castSucc '' s := by
      rw [← heq]
      exact Set.mem_insert _ _
    exact Shifting.last_notMem_image_castSucc s hlast
  have hcover : A ∪ B = F := by
    ext e
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact hs
      · exact hs
    · intro he
      by_cases hlast : Fin.last n ∈ e
      · have heq : insert (Fin.last n) (Fin.castSucc '' (Fin.castSucc ⁻¹' e)) = e := by
          rw [Shifting.image_preimage_castSucc, Set.insert_sdiff_self_of_mem hlast]
        right
        refine ⟨Fin.castSucc ⁻¹' e, ?_, heq⟩
        change insert (Fin.last n) (Fin.castSucc '' (Fin.castSucc ⁻¹' e)) ∈ F
        rwa [heq]
      · have heq : Fin.castSucc '' (Fin.castSucc ⁻¹' e) = e := by
          rw [Shifting.image_preimage_castSucc, Set.sdiff_singleton_eq_self hlast]
        left
        refine ⟨Fin.castSucc ⁻¹' e, ?_, heq⟩
        change Fin.castSucc '' (Fin.castSucc ⁻¹' e) ∈ F
        rwa [heq]
  calc
    F.ncard = (A ∪ B).ncard := congrArg Set.ncard hcover.symm
    _ = A.ncard + B.ncard := Set.ncard_union_eq hAB
    _ = (lastDeletion F).ncard + (lastLink F).ncard := by
      dsimp only [A, B]
      rw [Set.ncard_image_of_injective _ (Shifting.image_castSucc_injective n),
        Set.ncard_image_of_injective _ (Shifting.insert_last_image_injective n)]

/-- The family-level recurrence for shifted families. -/
theorem Shifted.ncard_le_recurrence {n r k : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hS : Shifted F) (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hn : r * k ≤ n + 1) :
    F.ncard ≤ maximum n r k + maximum n (r - 1) k := by
  rw [ncard_lastDeletion_add_lastLink F]
  exact Nat.add_le_add (ncard_le_maximum hU.lastDeletion hM.lastDeletion)
    (ncard_le_maximum hU.lastLink (hS.lastLink_matchingFree hU hM hr hn))

/-- A shifted extremizer exists whenever `k > 0`. -/
theorem maximum_attained_shifted (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ F : Set (Set (Fin n)), Uniform F r ∧ MatchingFree F k ∧ Shifted F ∧
      F.ncard = maximum n r k := by
  obtain ⟨F, hU, hM, hcard⟩ := maximum_attained n r hk
  obtain ⟨G, hGU, hGS, hGF, hGM⟩ := exists_shifted_replacement hU
  exact ⟨G, hGU, hGM k hM, hGS, hGF.trans hcard⟩

/-- Successor-indexed form of the shifting recurrence. -/
theorem maximum_recurrence_succ {n r k : ℕ} (hr : 0 < r) (hn : r * k ≤ n + 1) :
    maximum (n + 1) r k ≤ maximum n r k + maximum n (r - 1) k := by
  apply maximum_le
  intro F hU hM
  obtain ⟨G, hGU, hGS, hcard, hGM⟩ := exists_shifted_replacement hU
  rw [← hcard]
  exact hGS.ncard_le_recurrence hGU (hGM k hM) hr hn

/-- The usual last-vertex recurrence above the matching vertex threshold.
This does not claim the general Erdős matching upper bound. -/
theorem maximum_recurrence {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) :
    maximum n r k ≤ maximum (n - 1) r k + maximum (n - 1) (r - 1) k := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.mul_pos hr hk) hn
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
  have h := maximum_recurrence_succ (n := n - 1) hr (by simpa only [hn'] using hn)
  simpa only [hn'] using h

end ErdosMatching
