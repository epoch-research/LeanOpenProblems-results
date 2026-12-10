import Submission.Bounds

/-!
# Shifting matching-free uniform families

Singleton UV compression preserves family size and uniformity and cannot create
a matching. The lifting proof swaps both vertices on every edge of a matching
containing a new edge, rather than shifting its edges independently.

Every matching-free uniform family has an equal-size shifted representative:
a minimum of the total vertex-index weight among admissible families is fixed
by every downward singleton compression. The final equivalence shows that
restricting to shifted families loses no member of `attainableCounts`, and a
shifted extremizer exists for positive `k`.

This file imports no conjectural targets and does not assert the Erdős matching
conjecture's upper bound.
-/

namespace Erdos1020Aux

/-- Singleton UV compression, replacing vertex `j` by vertex `i` when possible. -/
def ijShift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := UV.compression {i} {j} F

/-- A finset family contains no matching of exactly `k` distinct edges. -/
def FinsetNoMatching {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ¬ ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

@[simp] theorem ijShift_card {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (ijShift i j F).card = F.card := UV.card_compression _ _ _

/-- Singleton shifts preserve uniformity. -/
theorem ijShift_sized {n r : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hF : (F : Set (Finset (Fin n))).Sized r) :
    (ijShift i j F : Set (Finset (Fin n))).Sized r :=
  hF.uvCompression (by simp)

private theorem swap_image_of_mem_notMem {n : ℕ} {i j : Fin n}
    {A : Finset (Fin n)} (hi : i ∈ A) (hj : j ∉ A) :
    A.image (Equiv.swap i j) = (A ⊔ {j}) \ {i} := by
  apply Finset.coe_injective
  simpa [Finset.coe_image, Finset.coe_sdiff, Finset.coe_union,
    Finset.sup_eq_union, Set.union_singleton] using
    (Equiv.image_swap_of_mem_of_notMem (s := (A : Set (Fin n))) hi hj)

private theorem swap_image_of_notMem_notMem {n : ℕ} {i j : Fin n}
    {A : Finset (Fin n)} (hi : i ∉ A) (hj : j ∉ A) :
    A.image (Equiv.swap i j) = A := by
  calc
    A.image (Equiv.swap i j) = A.image id := Finset.image_congr fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi)
        (ne_of_mem_of_not_mem hx hj)
    _ = A := Finset.image_id

/-- Every matching in a singleton compression lifts to an equally large matching
in the original family. If it has a new edge, swap `i` and `j` on *all* its edges. -/
theorem ijShift_lift_matching {n : ℕ} (i j : Fin n) {F M : Finset (Finset (Fin n))}
    (hM : M ⊆ ijShift i j F) (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∃ N ⊆ F, N.card = M.card ∧ (N : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  by_cases hold : M ⊆ F
  · exact ⟨M, hold, rfl, hd⟩
  obtain ⟨A, hAM, hAF⟩ := Finset.not_subset.mp hold
  have hAc : A ∈ UV.compression {i} {j} F := hM hAM
  have hiA : i ∈ A := Finset.singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem hAc hAF)
  have hjA : j ∉ A := Finset.disjoint_singleton_left.mp
    (UV.disjoint_of_mem_compression_of_notMem hAc hAF)
  let sw : Finset (Fin n) → Finset (Fin n) := fun E => E.image (Equiv.swap i j)
  have hinj : Function.Injective sw := Finset.image_injective (Equiv.swap i j).injective
  refine ⟨M.image sw, ?_, Finset.card_image_of_injective _ hinj, ?_⟩
  · intro B hB
    obtain ⟨E, hEM, rfl⟩ := Finset.mem_image.mp hB
    by_cases hEA : E = A
    · subst E
      dsimp [sw]
      rw [swap_image_of_mem_notMem hiA hjA]
      exact UV.sup_sdiff_mem_of_mem_compression_of_notMem hAc hAF
    have hiE : i ∉ E := fun h =>
      Finset.disjoint_left.mp (hd hAM hEM (Ne.symm hEA)) hiA h
    by_cases hjE : j ∈ E
    · have hswap : sw E = (E ⊔ {i}) \ {j} := by
        dsimp [sw]
        rw [Equiv.swap_comm]
        exact swap_image_of_mem_notMem hjE hiE
      rw [hswap]
      exact UV.sup_sdiff_mem_of_mem_compression (hM hEM)
        (Finset.singleton_subset_iff.mpr hjE) (Finset.disjoint_singleton_left.mpr hiE)
    · have hEF : E ∈ F := by
        by_contra hEF
        exact hiE (Finset.singleton_subset_iff.mp
          (UV.le_of_mem_compression_of_notMem (hM hEM) hEF))
      simpa only [sw, swap_image_of_notMem_notMem hiE hjE] using hEF
  · intro B hB C hC hBC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.disjoint_image (Equiv.swap i j).injective).mpr
      (hd hE hD (fun h => hBC (congrArg sw h)))

/-- Singleton shifting cannot create `k` pairwise disjoint edges. -/
theorem ijShift_noMatching {n k : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hF : FinsetNoMatching F k) : FinsetNoMatching (ijShift i j F) k := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨N, hN, hcard, hdisj⟩ := ijShift_lift_matching i j hM hd
  exact hF ⟨N, hN, hcard.trans hc, hdisj⟩

/- ## Termination and a fully shifted representative -/

/-- A family is shifted when every valid replacement of `j` by `i < j` stays in it. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃i j : Fin n⦄, i < j → j ∈ A → i ∉ A →
    insert i (A.erase j) ∈ F

/-- The total vertex-index weight of a finite family. -/
def shiftWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, x.val

/-- On a valid replacement, singleton UV compression is erase-and-insert. -/
theorem singleton_compress_eq {n : ℕ} {i j : Fin n} {A : Finset (Fin n)}
    (hi : i ∉ A) (hj : j ∈ A) :
    UV.compress {i} {j} A = insert i (A.erase j) := by
  rw [UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hi)
    (Finset.singleton_subset_iff.mpr hj)]
  have hij : i ≠ j := Ne.symm (ne_of_mem_of_not_mem hj hi)
  ext x
  simp only [Finset.sup_eq_union, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
  aesop

private theorem vertexWeight_compress_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {A : Finset (Fin n)} (hA : UV.compress {i} {j} A ≠ A) :
    (∑ x ∈ UV.compress {i} {j} A, x.val) < ∑ x ∈ A, x.val := by
  have h : Disjoint ({i} : Finset (Fin n)) A ∧ ({j} : Finset (Fin n)) ≤ A := by
    by_contra h
    exact hA (if_neg h)
  have hi : i ∉ A := Finset.disjoint_singleton_left.mp h.1
  have hj : j ∈ A := Finset.singleton_subset_iff.mp h.2
  rw [singleton_compress_eq hi hj, Finset.sum_insert (fun hx => hi (Finset.mem_of_mem_erase hx))]
  have hs := Finset.sum_erase_add A (fun x : Fin n => x.val) hj
  have hv : i.val < j.val := hij
  omega

/-- Every nontrivial downward singleton compression strictly lowers total weight. -/
theorem shiftWeight_ijShift_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} (hF : ijShift i j F ≠ F) :
    shiftWeight (ijShift i j F) < shiftWeight F := by
  classical
  unfold ijShift at hF ⊢
  rw [UV.compression] at hF ⊢
  have hmove : ∀ A ∈ {A ∈ F | UV.compress {i} {j} A ∉ F}, UV.compress {i} {j} A ≠ A := by
    intro A hA heq
    have hm := Finset.mem_filter.mp hA
    exact hm.2 (heq.symm ▸ hm.1)
  have hsplit : {A ∈ F | UV.compress {i} {j} A ∈ F} ∪
      {A ∈ F | UV.compress {i} {j} A ∉ F} = F := Finset.filter_union_filter_not_eq _ _
  have hne : {A ∈ F | UV.compress {i} {j} A ∉ F}.Nonempty := by
    contrapose! hF
    rw [Finset.filter_image, hF, Finset.image_empty, Finset.union_empty]
    rwa [hF, Finset.union_empty] at hsplit
  rw [shiftWeight, shiftWeight, Finset.sum_union UV.compress_disjoint]
  conv_rhs => rw [← hsplit]
  rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
    Finset.filter_image, Finset.sum_image UV.compress_injOn]
  exact Finset.sum_lt_sum_of_nonempty hne (fun A hA => vertexWeight_compress_lt hij (hmove A hA))

/-- Fixed points of every downward singleton compression are exactly shifted families. -/
theorem isShifted_iff_ijShift_eq {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsShifted F ↔ ∀ i j : Fin n, i < j → ijShift i j F = F := by
  constructor
  · intro h i j hij
    apply Finset.eq_of_subset_of_card_le ?_ (ijShift_card i j F).ge
    intro A hA
    rcases UV.mem_compression.mp hA with hA | ⟨_, B, hB, rfl⟩
    · exact hA.1
    by_cases hi : i ∈ B
    · simpa [UV.compress, hi] using hB
    by_cases hj : j ∈ B
    · rw [singleton_compress_eq hi hj]
      exact h hB hij hj hi
    · simpa [UV.compress, hj] using hB
  · intro h A hA i j hij hj hi
    rw [← singleton_compress_eq hi hj, ← h i j hij]
    exact UV.compress_mem_compression hA

/-- Every matching-free uniform family has a fully shifted family of the same size.
Choose a minimum-weight family among the finitely many admissible families. -/
theorem exists_shifted_family {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hu : (F : Set (Finset (Fin n))).Sized r) (hm : FinsetNoMatching F k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧
      (G : Set (Finset (Fin n))).Sized r ∧ FinsetNoMatching G k ∧ IsShifted G := by
  classical
  let S : Set (Finset (Finset (Fin n))) :=
    {G | G.card = F.card ∧ (G : Set (Finset (Fin n))).Sized r ∧ FinsetNoMatching G k}
  obtain ⟨G, hG, hmin⟩ := Set.exists_min_image S shiftWeight (Set.toFinite S) ⟨F, rfl, hu, hm⟩
  refine ⟨G, hG.1, hG.2.1, hG.2.2, (isShifted_iff_ijShift_eq G).mpr ?_⟩
  intro i j hij
  by_contra hne
  have hadm : ijShift i j G ∈ S :=
    ⟨(ijShift_card i j G).trans hG.1, ijShift_sized i j hG.2.1,
      ijShift_noMatching i j hG.2.2⟩
  exact (shiftWeight_ijShift_lt hij hne).not_ge (hmin _ hadm)

/- ## Set-family bridges and attainable counts -/

/-- Regard a finset of finsets as a set of sets. -/
def familySet {n : ℕ} (F : Finset (Finset (Fin n))) : Set (Set (Fin n)) :=
  (fun A : Finset (Fin n) => (A : Set (Fin n))) '' (F : Set (Finset (Fin n)))

@[simp] theorem mem_familySet {n : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    (A : Set (Fin n)) ∈ familySet F ↔ A ∈ F := by
  constructor
  · rintro ⟨B, hB, hBA⟩
    exact Finset.coe_injective hBA ▸ hB
  · intro hA
    exact ⟨A, hA, rfl⟩

@[simp] theorem familyFinset_familySet {n : ℕ} (F : Finset (Finset (Fin n))) :
    familyFinset (familySet F) = F := by
  ext A
  simp

@[simp] theorem familySet_familyFinset {n : ℕ} (E : Set (Set (Fin n))) :
    familySet (familyFinset E) = E := by
  ext e
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact mem_familyFinset.mp hA
  · intro he
    refine ⟨(Set.toFinite e).toFinset, ?_, Set.Finite.coe_toFinset _⟩
    simpa only [Finset.mem_coe, mem_familyFinset, Set.Finite.coe_toFinset] using he

@[simp] theorem familySet_ncard {n : ℕ} (F : Finset (Finset (Fin n))) :
    (familySet F).ncard = F.card := by
  rw [← familyFinset_card, familyFinset_familySet]

/-- Uniformity is unchanged by passing from finsets to sets. -/
theorem familySet_uniform {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hu : (F : Set (Finset (Fin n))).Sized r) :
    ∀ e ∈ familySet F, e.ncard = r := by
  rintro e ⟨A, hA, rfl⟩
  simpa using hu hA

/-- Pairwise disjointness is unchanged by passing from finsets to sets. -/
theorem familySet_pairwiseDisjoint_iff {n : ℕ} (M : Finset (Finset (Fin n))) :
    (familySet M).PairwiseDisjoint id ↔ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  constructor
  · intro hd A hA B hB hne
    exact Finset.disjoint_coe.mp (hd ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      (fun h => hne (Finset.coe_injective h)))
  · rintro hd _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact Finset.disjoint_coe.mpr (hd hA hB
      (fun h => hne (congrArg (fun A : Finset (Fin n) => (A : Set (Fin n))) h)))

/-- The matching predicate agrees exactly with the set-family formulation. -/
theorem finsetNoMatching_iff_familySet {n k : ℕ} (F : Finset (Finset (Fin n))) :
    FinsetNoMatching F k ↔
      ¬ ∃ M ⊆ familySet F, M.ncard = k ∧ M.PairwiseDisjoint id := by
  constructor
  · rintro h ⟨M, hM, hc, hd⟩
    apply h
    refine ⟨familyFinset M, ?_, by simpa using hc, ?_⟩
    · intro A hA
      exact mem_familySet.mp (hM (mem_familyFinset.mp hA))
    · exact (familySet_pairwiseDisjoint_iff _).mp (by simpa using hd)
  · rintro h ⟨M, hM, hc, hd⟩
    apply h
    exact ⟨familySet M, Set.image_mono hM, by simpa using hc,
      (familySet_pairwiseDisjoint_iff M).mpr hd⟩

/-- The `Bounds` conversion preserves the absence of an exact `k`-matching. -/
theorem familyFinset_noMatching_iff {n k : ℕ} (E : Set (Set (Fin n))) :
    FinsetNoMatching (familyFinset E) k ↔
      ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rw [finsetNoMatching_iff_familySet, familySet_familyFinset]

/-- Every admissible set family has an equal-size shifted finset representative. -/
theorem exists_shifted_family_of_set {n r k : ℕ} (E : Set (Set (Fin n)))
    (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ∃ G : Finset (Finset (Fin n)), G.card = E.ncard ∧
      (G : Set (Finset (Fin n))).Sized r ∧ FinsetNoMatching G k ∧ IsShifted G := by
  simpa using exists_shifted_family (familyFinset E) (familyFinset_sized hu)
    ((familyFinset_noMatching_iff E).mpr hm)

/-- Restricting to fully shifted families loses no attainable edge counts.
This is the shifting reduction, not an extremal upper bound. -/
theorem mem_attainableCounts_iff_shifted_family {n r k m : ℕ} :
    m ∈ attainableCounts n r k ↔
      ∃ G : Finset (Finset (Fin n)), G.card = m ∧
        (G : Set (Finset (Fin n))).Sized r ∧ FinsetNoMatching G k ∧ IsShifted G := by
  constructor
  · rintro ⟨E, hu, hm, hc⟩
    obtain ⟨G, hG, hGu, hGm, hGs⟩ := exists_shifted_family_of_set E hu hm
    exact ⟨G, hG.trans hc, hGu, hGm, hGs⟩
  · rintro ⟨G, hc, hu, hm, _⟩
    exact ⟨familySet G, familySet_uniform hu, (finsetNoMatching_iff_familySet G).mp hm,
      (familySet_ncard G).trans hc⟩

/-- For positive `k`, some fully shifted family attains the extremal count. -/
theorem exists_shifted_extremizer (n r k : ℕ) (hk : 0 < k) :
    ∃ G : Finset (Finset (Fin n)), G.card = sSup (attainableCounts n r k) ∧
      (G : Set (Finset (Fin n))).Sized r ∧ FinsetNoMatching G k ∧ IsShifted G :=
  mem_attainableCounts_iff_shifted_family.mp (attainableCounts_sSup_mem n r k hk)

end Erdos1020Aux
