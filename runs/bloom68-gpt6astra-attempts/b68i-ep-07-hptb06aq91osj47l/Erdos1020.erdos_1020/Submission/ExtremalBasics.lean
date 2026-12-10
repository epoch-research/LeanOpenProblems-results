import Mathlib

/-!
# Unconditional infrastructure for the Erdős matching problem

The count predicate below is exactly the predicate used by `Erdos1020.f` in
`Submission.Spec`. This file does not import that specification or use either
of its unfinished theorems. It proves the two lower constructions and reduces
the proposed equality to its upper-bound direction; it does not prove EMC.
-/

namespace Erdos1020

/-- Edge counts of the hypergraphs in the definition of `f`. -/
def admissibleEdgeCounts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

lemma uniform_count (n r : ℕ) :
    {e : Set (Fin n) | e.ncard = r}.ncard = n.choose r := by
  simpa using (Set.ncard_powerset_ncard (s := (Set.univ : Set (Fin n)))
    Set.finite_univ r)

lemma edge_count_le_choose (n r : ℕ) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  rw [← uniform_count]
  exact Set.ncard_le_ncard hu

theorem admissibleEdgeCounts_bddAbove (n r k : ℕ) :
    BddAbove (admissibleEdgeCounts n r k) := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hu, _, rfl⟩
  exact edge_count_le_choose n r H hu

theorem admissibleEdgeCounts_finite (n r k : ℕ) :
    (admissibleEdgeCounts n r k).Finite :=
  Set.finite_iff_bddAbove.mpr (admissibleEdgeCounts_bddAbove n r k)

theorem zero_mem_admissibleEdgeCounts (n r k : ℕ) (hk : 0 < k) :
    0 ∈ admissibleEdgeCounts n r k := by
  refine ⟨Hypergraph.trivialOn Set.univ, rfl, ?_, ?_, ?_⟩
  · simp [Hypergraph.trivialOn]
  · rintro ⟨M, hM, hc, _⟩
    have he : M = ∅ := Set.subset_empty_iff.mp hM
    simp only [he, Set.ncard_empty] at hc
    omega
  · simp [Hypergraph.trivialOn]

theorem admissibleEdgeCounts_nonempty (n r k : ℕ) (hk : 0 < k) :
    (admissibleEdgeCounts n r k).Nonempty :=
  ⟨0, zero_mem_admissibleEdgeCounts n r k hk⟩

/-- A uniform disjoint family contained in `s` uses `r * M.ncard` vertices. -/
lemma matching_uses_vertices_in {n : ℕ} (r : ℕ) (M : Set (Set (Fin n)))
    (s : Set (Fin n)) (hs : ∀ e ∈ M, e ⊆ s)
    (hu : ∀ e ∈ M, e.ncard = r) (hd : M.PairwiseDisjoint id) :
    r * M.ncard ≤ s.ncard := by
  classical
  have hsum : (⋃ e ∈ M, e).ncard = M.ncard * r := by
    rw [(Set.toFinite M).ncard_biUnion (fun e _ ↦ Set.toFinite e) hd,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
    rw [Finset.sum_const_nat (fun e he ↦ hu e ((Set.toFinite M).mem_toFinset.mp he)),
      ← Set.ncard_eq_toFinset_card M]
  calc
    r * M.ncard = (⋃ e ∈ M, e).ncard := by rw [hsum, Nat.mul_comm]
    _ ≤ s.ncard := Set.ncard_le_ncard (Set.iUnion₂_subset hs)

/-- A disjoint family whose members all meet `s` has at most `s.ncard` members. -/
lemma matching_meets_cover_bound {n : ℕ} (M : Set (Set (Fin n)))
    (s : Set (Fin n)) (hs : ∀ e ∈ M, (e ∩ s).Nonempty)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ s.ncard := by
  classical
  have hdisj : M.PairwiseDisjoint (fun e ↦ e ∩ s) := by
    intro e he f hf hef
    exact (hd he hf hef).mono Set.inter_subset_left Set.inter_subset_left
  have hsum : (⋃ e ∈ M, e ∩ s).ncard =
      ∑ e ∈ (Set.toFinite M).toFinset, (e ∩ s).ncard := by
    rw [(Set.toFinite M).ncard_biUnion (fun e _ ↦ Set.toFinite (e ∩ s)) hdisj,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
  calc
    M.ncard = ∑ _e ∈ (Set.toFinite M).toFinset, 1 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
      exact Set.ncard_eq_toFinset_card M
    _ ≤ ∑ e ∈ (Set.toFinite M).toFinset, (e ∩ s).ncard := by
      exact Finset.sum_le_sum fun e he ↦
        (Set.ncard_pos (Set.toFinite _)).mpr (hs e ((Set.toFinite M).mem_toFinset.mp he))
    _ = (⋃ e ∈ M, e ∩ s).ncard := hsum.symm
    _ ≤ s.ncard := Set.ncard_le_ncard (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

/-- All `r`-subsets of `s`, with all `n` vertices retained. -/
def cliqueHypergraph {n : ℕ} (s : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e ⊆ s ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

lemma cliqueHypergraph_edge_count {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (cliqueHypergraph s r).edgeSet.ncard = s.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite s) r

theorem clique_count_mem {n r k : ℕ} (s : Set (Fin n)) (hs : s.ncard < r * k) :
    s.ncard.choose r ∈ admissibleEdgeCounts n r k := by
  refine ⟨cliqueHypergraph s r, rfl, fun _ he ↦ he.2, ?_,
    cliqueHypergraph_edge_count s r⟩
  rintro ⟨M, hM, hc, hd⟩
  have h := matching_uses_vertices_in r M s (fun _ he ↦ (hM he).1)
    (fun _ he ↦ (hM he).2) hd
  rw [hc] at h
  omega

/-- The clique on `r * k - 1` vertices is an actual admissible witness. -/
theorem clique_lower_construction (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ∈ admissibleEdgeCounts n r k := by
  obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := r * k - 1) (by simpa using hn)
  have hp : 0 < r * k := Nat.mul_pos hr hk
  simpa only [hs] using (clique_count_mem (r := r) (k := k) s (by omega))

/-- All `r`-subsets meeting a fixed vertex cover `s`. -/
def coverHypergraph {n : ℕ} (s : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ s).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

lemma coverHypergraph_edge_count {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (coverHypergraph s r).edgeSet.ncard = n.choose r - (n - s.ncard).choose r := by
  classical
  have heq : (coverHypergraph s r).edgeSet =
      {e : Set (Fin n) | e.ncard = r} \ {e | e ⊆ sᶜ ∧ e.ncard = r} := by
    ext e
    change (e.ncard = r ∧ (e ∩ s).Nonempty) ↔
      e.ncard = r ∧ ¬ (e ⊆ sᶜ ∧ e.ncard = r)
    constructor
    · rintro ⟨hu, x, hxe, hxs⟩
      exact ⟨hu, fun h ↦ h.1 hxe hxs⟩
    · rintro ⟨hu, hn⟩
      refine ⟨hu, ?_⟩
      by_contra h
      apply hn
      exact ⟨fun x hxe hxs ↦ h ⟨x, hxe, hxs⟩, hu⟩
  rw [heq, Set.ncard_sdiff (fun e he ↦ he.2), uniform_count,
    Set.ncard_powerset_ncard (Set.toFinite sᶜ) r, Set.ncard_compl]
  simp

theorem cover_count_mem {n r k : ℕ} (s : Set (Fin n)) (hs : s.ncard < k) :
    n.choose r - (n - s.ncard).choose r ∈ admissibleEdgeCounts n r k := by
  refine ⟨coverHypergraph s r, rfl, fun _ he ↦ he.1, ?_,
    coverHypergraph_edge_count s r⟩
  rintro ⟨M, hM, hc, hd⟩
  have h := matching_meets_cover_bound M s (fun _ he ↦ (hM he).2) hd
  omega

/-- The cover lower construction, including the natural-subtraction boundary `k = n + 1`. -/
theorem cover_lower_construction (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n + 1) :
    n.choose r - (n - k + 1).choose r ∈ admissibleEdgeCounts n r k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk1 : k = 1 := by omega
    subst k
    have hz : Nat.choose 0 r - Nat.choose (0 - 1 + 1) r = 0 := by cases r <;> simp
    rw [hz]
    exact zero_mem_admissibleEdgeCounts 0 r 1 (by omega)
  · -- This is a (k - 1)-cover when k ≤ n; at k = n + 1 it leaves one vertex out.
    obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
      (s := (Set.univ : Set (Fin n)))
      (n := n - (n - k + 1)) (by simp)
    have hsk : s.ncard < k := by omega
    have hcomp : n - s.ncard = n - k + 1 := by omega
    simpa only [hcomp] using cover_count_mem (r := r) s hsk

/-- The supremum is achieved, not just a supremum of possible counts. -/
theorem sSup_mem_admissibleEdgeCounts (n r k : ℕ) (hk : 0 < k) :
    sSup (admissibleEdgeCounts n r k) ∈ admissibleEdgeCounts n r k :=
  Nat.sSup_mem (admissibleEdgeCounts_nonempty n r k hk)
    (admissibleEdgeCounts_bddAbove n r k)

theorem sSup_admissibleEdgeCounts_le_choose (n r k : ℕ) :
    sSup (admissibleEdgeCounts n r k) ≤ n.choose r := by
  apply csSup_le'
  rintro m ⟨H, _, hu, _, rfl⟩
  exact edge_count_le_choose n r H hu

/-- Both proposed terms are unconditional lower bounds; this is not the EMC upper bound. -/
theorem max_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      sSup (admissibleEdgeCounts n r k) := by
  have hkr : k ≤ r * k := by simpa using Nat.mul_le_mul_right k hr
  have hkn : k ≤ n + 1 := by omega
  exact max_le
    (le_csSup (admissibleEdgeCounts_bddAbove n r k)
      (clique_lower_construction n r k hr hk hn))
    (le_csSup (admissibleEdgeCounts_bddAbove n r k)
      (cover_lower_construction n r k hk hkn))

/-- Upper-bounding the supremum is equivalent to upper-bounding every admissible witness. -/
theorem sSup_admissibleEdgeCounts_le_iff (n r k b : ℕ) :
    sSup (admissibleEdgeCounts n r k) ≤ b ↔
      ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ b := by
  constructor
  · intro h H hv hu hm
    exact (le_csSup (admissibleEdgeCounts_bddAbove n r k) ⟨H, hv, hu, hm, rfl⟩).trans h
  · intro h
    apply csSup_le'
    rintro m ⟨H, hv, hu, hm, rfl⟩
    exact h H hv hu hm

/-- Under the original hypotheses, the proposed equality is exactly the missing upper bound. -/
theorem max_eq_iff_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ↔
      ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤
          max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  constructor
  · intro h
    exact (sSup_admissibleEdgeCounts_le_iff n r k _).mp h.le
  · intro h
    exact le_antisymm ((sSup_admissibleEdgeCounts_le_iff n r k _).mpr h)
      (max_lower_bound n r k (by omega) hk hn)

/-- Forbidding a one-edge matching forces the edge set to be empty. -/
theorem sSup_admissibleEdgeCounts_one (n r : ℕ) :
    sSup (admissibleEdgeCounts n r 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro m ⟨H, _, _, hm, rfl⟩
  have he : H.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hm ⟨{e}, Set.singleton_subset_iff.mpr he, by simp,
      Set.pairwiseDisjoint_singleton e id⟩
  simp [he]

/-- When `k` disjoint `r`-sets do not fit, the complete uniform hypergraph is optimal. -/
theorem sSup_admissibleEdgeCounts_of_lt_mul (n r k : ℕ) (hn : n < r * k) :
    sSup (admissibleEdgeCounts n r k) = n.choose r := by
  apply le_antisymm (sSup_admissibleEdgeCounts_le_choose n r k)
  apply le_csSup (admissibleEdgeCounts_bddAbove n r k)
  simpa using (clique_count_mem (r := r) (k := k) (Set.univ : Set (Fin n))
    (by simpa using hn))

theorem formula_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : r - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r 1) =
      max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) := by
  have hn1 : 1 ≤ n := by omega
  have hrr : r - 1 < r := by omega
  simp [sSup_admissibleEdgeCounts_one, Nat.sub_add_cancel hn1, Nat.choose_eq_zero_of_lt hrr]

theorem formula_at_min_n (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    sSup (admissibleEdgeCounts (r * k - 1) r k) =
      max ((r * k - 1).choose r)
        ((r * k - 1).choose r - ((r * k - 1) - k + 1).choose r) := by
  have hp : 0 < r * k := Nat.mul_pos hr hk
  rw [sSup_admissibleEdgeCounts_of_lt_mul (r * k - 1) r k (by omega)]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/-- With positive uniformity, excluding a two-edge matching means the edge family is intersecting. -/
lemma intersecting_of_no_two_matching {n r : ℕ} (hr : 0 < r)
    (H : Hypergraph (Fin n)) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.Intersecting := by
  intro e he f hf hd
  have hne : e ≠ f := by
    intro hef
    subst f
    have he0 : e = ∅ := disjoint_self.mp hd
    have hc := hu e he
    rw [he0, Set.ncard_empty] at hc
    omega
  apply hm
  refine ⟨{e, f}, Set.pair_subset he hf, Set.ncard_pair hne, ?_⟩
  exact Set.pairwise_pair.mpr fun _ ↦ ⟨hd, hd.symm⟩

/-- Erdős–Ko–Rado, transferred from finite set families to the hypergraph model used here. -/
theorem edge_count_le_ekr (n r : ℕ) (hr : 0 < r) (hn : 2 * r ≤ n)
    (H : Hypergraph (Fin n)) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) :=
    (Set.toFinite H.edgeSet).toFinset.image (fun e ↦ (Set.toFinite e).toFinset)
  have hA : (A : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact intersecting_of_no_two_matching hr H hu hm
      ((Set.toFinite H.edgeSet).mem_toFinset.mp he)
      ((Set.toFinite H.edgeSet).mem_toFinset.mp hf)
      (Set.Finite.disjoint_toFinset.mp hd)
  have hsize : (A : Set (Finset (Fin n))).Sized r := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rw [← Set.ncard_eq_toFinset_card e]
    exact hu e ((Set.toFinite H.edgeSet).mem_toFinset.mp he)
  have hinj : Function.Injective (fun e : Set (Fin n) ↦ (Set.toFinite e).toFinset) :=
    fun _ _ h ↦ Set.Finite.toFinset_inj.mp h
  have hcard : A.card = H.edgeSet.ncard := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card]
  rw [← hcard]
  exact Finset.erdos_ko_rado hA hsize (by omega)

/-- The two-edge matching case follows from Erdős–Ko–Rado and the boundary case. -/
theorem formula_two (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : r * 2 - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r 2) =
      max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hlt : n < r * 2
  · have heq : n = r * 2 - 1 := by omega
    subst n
    exact formula_at_min_n r 2 hr (by decide)
  · have hn2 : 2 ≤ n := by omega
    have hn1 : n - 1 + 1 = n := by omega
    have hr1 : r - 1 + 1 = r := by omega
    have hpascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
      simpa only [Nat.succ_eq_add_one, hn1, hr1] using
        Nat.choose_succ_succ (n - 1) (r - 1)
    have hdiff : n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
      rw [show n - 2 + 1 = n - 1 by omega, hpascal, Nat.add_sub_cancel_right]
    refine le_antisymm ?_ (max_lower_bound n r 2 hr (by decide) hn)
    apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    calc
      H.edgeSet.ncard ≤ (n - 1).choose (r - 1) :=
        edge_count_le_ekr n r hr (by omega) H hu hm
      _ ≤ max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
        rw [← hdiff]
        exact le_max_right _ _

end Erdos1020
