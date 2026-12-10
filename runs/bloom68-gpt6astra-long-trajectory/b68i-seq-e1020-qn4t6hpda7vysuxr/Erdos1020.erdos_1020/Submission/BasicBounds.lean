import FormalConjecturesUtil

/-!
# Elementary bounds for the Erdős matching extremal function

This file is independent of `Submission.Spec`: it repeats only the definition of
`Erdos1020.f`, and proves boundedness, attainment, a universal upper-bound criterion,
and the two standard lower-bound constructions. It does not assume the matching
conjecture.
-/

namespace Erdos1020.Bounds

/-- Definitionally the same extremal function as `Erdos1020.f` in `Submission.Spec`. -/
noncomputable def extremal (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- The edge counts occurring in the definition of `extremal`. -/
abbrev counts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- There are exactly `n.choose r` sets of size `r` on `Fin n`. -/
theorem uniform_family_count (n r : ℕ) :
    {e : Set (Fin n) | e.ncard = r}.ncard = n.choose r := by
  simpa using Set.ncard_powerset_ncard
    (Set.finite_univ : (Set.univ : Set (Fin n)).Finite) r

/-- Every `r`-uniform hypergraph on `Fin n` has at most `n.choose r` edges. -/
theorem uniform_edge_bound (n r : ℕ) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) :
    H.edgeSet.ncard ≤ n.choose r := by
  rw [← uniform_family_count n r]
  exact Set.ncard_le_ncard hu

/-- In particular, the set whose supremum defines `extremal` is bounded above. -/
theorem counts_bounded (n r k : ℕ) : BddAbove (counts n r k) := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hu, _, hm⟩
  rw [← hm]
  exact uniform_edge_bound n r H hu

/-- The hypergraph with no edges is admissible whenever `k > 0`. -/
theorem zero_mem_counts (n r k : ℕ) (hk : 0 < k) : 0 ∈ counts n r k := by
  refine ⟨{ vertexSet := Set.univ, edgeSet := ∅,
            subset_vertexSet_of_mem_edgeSet' := by simp }, rfl, by simp, ?_, by simp⟩
  rintro ⟨M, hM, hcard, _⟩
  have hM0 : M = ∅ := Set.subset_empty_iff.mp hM
  rw [hM0, Set.ncard_empty] at hcard
  omega

/-- The supremum is one of the admissible edge counts for `k > 0`. -/
theorem extremal_mem_counts (n r k : ℕ) (hk : 0 < k) :
    extremal n r k ∈ counts n r k :=
  Nat.sSup_mem ⟨0, zero_mem_counts n r k hk⟩ (counts_bounded n r k)

/-- An admissible hypergraph attains the extremal number. -/
theorem extremal_attained (n r k : ℕ) (hk : 0 < k) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = extremal n r k :=
  extremal_mem_counts n r k hk

/-- Every admissible hypergraph gives a lower bound on `extremal`. -/
theorem edge_count_le_extremal (n r k : ℕ) (H : Hypergraph (Fin n))
    (hv : H.vertexSet = Set.univ)
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ extremal n r k :=
  le_csSup (counts_bounded n r k) ⟨H, hv, hu, hno, rfl⟩

/-- Bounding the supremum is equivalent to bounding every admissible hypergraph.
This also holds when `k = 0`, since the supremum of the empty set in `ℕ` is zero. -/
theorem extremal_le_iff (n r k B : ℕ) :
    extremal n r k ≤ B ↔
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ B := by
  change sSup (counts n r k) ≤ B ↔ _
  rw [csSup_le_iff' (counts_bounded n r k)]
  constructor
  · intro h H hv hu hno
    exact h H.edgeSet.ncard ⟨H, hv, hu, hno, rfl⟩
  · rintro h m ⟨H, hv, hu, hno, hm⟩
    rw [← hm]
    exact h H hv hu hno

/-- The trivial upper bound on the extremal number, with no restrictions on `k`. -/
theorem extremal_le_choose (n r k : ℕ) : extremal n r k ≤ n.choose r := by
  apply (extremal_le_iff n r k (n.choose r)).2
  intro H _ hu _
  exact uniform_edge_bound n r H hu

/-- Disjoint `r`-sets contained in `A` use `r * M.ncard` distinct vertices of `A`. -/
theorem matching_volume_in (n r : ℕ) (A : Set (Fin n)) (M : Set (Set (Fin n)))
    (hsub : ∀ e ∈ M, e ⊆ A) (hu : ∀ e ∈ M, e.ncard = r)
    (hd : M.PairwiseDisjoint id) : r * M.ncard ≤ A.ncard := by
  classical
  have hU : (⋃ e ∈ M, e).ncard = M.ncard * r := by
    rw [(Set.toFinite M).ncard_biUnion (fun e _ => Set.toFinite e) hd]
    rw [finsum_mem_congr rfl hu]
    rw [finsum_mem_eq_finite_toFinset_sum (fun _ => r) (Set.toFinite M)]
    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card]
  have hle : (⋃ e ∈ M, e).ncard ≤ A.ncard :=
    Set.ncard_le_ncard (Set.iUnion₂_subset hsub)
  simpa [hU, Nat.mul_comm] using hle

/-- The usual matching-volume obstruction on the full vertex set. -/
theorem matching_volume (n r k : ℕ) (M : Set (Set (Fin n)))
    (hu : ∀ e ∈ M, e.ncard = r) (hcard : M.ncard = k)
    (hd : M.PairwiseDisjoint id) : r * k ≤ n := by
  simpa [hcard] using
    matching_volume_in n r Set.univ M (fun e _ => Set.subset_univ e) hu hd

/-- The complete `r`-uniform hypergraph inside a core `A`, with all `Fin n` as vertices. -/
def cliqueOn (n r : ℕ) (A : Set (Fin n)) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e ⊆ A ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := by intros; exact Set.subset_univ _

/-- Exact edge count of the first construction. -/
theorem cliqueOn_edge_count (n r : ℕ) (A : Set (Fin n)) :
    (cliqueOn n r A).edgeSet.ncard = A.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite A) r

/-- A core with fewer than `r * k` vertices cannot contain a `k`-matching. -/
theorem cliqueOn_no_matching (n r k : ℕ) (A : Set (Fin n))
    (hA : A.ncard < r * k) :
    ¬ ∃ M ⊆ (cliqueOn n r A).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hd⟩
  have hvol := matching_volume_in n r A M
    (fun e he => (hM he).1) (fun e he => (hM he).2) hd
  rw [hcard] at hvol
  omega

/-- The first construction gives a lower bound for any sufficiently small core. -/
theorem cliqueOn_le_extremal (n r k : ℕ) (A : Set (Fin n))
    (hA : A.ncard < r * k) : A.ncard.choose r ≤ extremal n r k := by
  rw [← cliqueOn_edge_count n r A]
  exact edge_count_le_extremal n r k (cliqueOn n r A) rfl
    (fun _ he => he.2) (cliqueOn_no_matching n r k A hA)

/-- A core of size `r * k - 1` gives the first term of the conjectured formula. -/
theorem clique_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ extremal n r k := by
  have hsize : r * k - 1 ≤ (Set.univ : Set (Fin n)).ncard := by simpa using hn
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq hsize
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  have hsmall : A.ncard < r * k := by omega
  simpa [hA] using cliqueOn_le_extremal n r k A hsmall

/-- All `r`-sets meeting a fixed core `A`. -/
def meetingCore (n r : ℕ) (A : Set (Fin n)) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ A).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := by intros; exact Set.subset_univ _

/-- Count all `r`-sets, then subtract those contained in the complement of the core. -/
theorem meetingCore_edge_count (n r : ℕ) (A : Set (Fin n)) :
    (meetingCore n r A).edgeSet.ncard =
      n.choose r - (n - A.ncard).choose r := by
  classical
  have hE : (meetingCore n r A).edgeSet =
      {e : Set (Fin n) | e.ncard = r} \
        {e : Set (Fin n) | e ⊆ Aᶜ ∧ e.ncard = r} := by
    ext e
    change (e.ncard = r ∧ (e ∩ A).Nonempty) ↔
      (e.ncard = r ∧ ¬ (e ⊆ Aᶜ ∧ e.ncard = r))
    constructor
    · rintro ⟨he, x, hxe, hxA⟩
      refine ⟨he, ?_⟩
      rintro ⟨hsub, _⟩
      exact (hsub hxe) hxA
    · rintro ⟨he, hnot⟩
      refine ⟨he, ?_⟩
      by_contra hne
      apply hnot
      refine ⟨?_, he⟩
      intro x hxe hxA
      exact hne ⟨x, hxe, hxA⟩
  have hsub : {e : Set (Fin n) | e ⊆ Aᶜ ∧ e.ncard = r} ⊆
      {e : Set (Fin n) | e.ncard = r} := fun _ he => he.2
  rw [hE, Set.ncard_sdiff hsub, uniform_family_count,
    Set.ncard_powerset_ncard (Set.toFinite Aᶜ) r, Set.ncard_compl, Nat.card_fin]

/-- Choose a representative in the core from each disjoint edge. Disjointness makes
these representatives distinct, so there are at most `A.ncard` edges. -/
theorem matching_meeting_core_bound (n : ℕ) (A : Set (Fin n))
    (M : Set (Set (Fin n))) (hmeet : ∀ e ∈ M, (e ∩ A).Nonempty)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ A.ncard := by
  classical
  let f : M → A := fun e =>
    ⟨(hmeet e.1 e.2).choose, (hmeet e.1 e.2).choose_spec.2⟩
  have hf (e : M) : (f e : Fin n) ∈ e.1 := (hmeet e.1 e.2).choose_spec.1
  have hinj : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply Set.pairwiseDisjoint_iff.mp hd e.2 e'.2
    refine ⟨f e, hf e, ?_⟩
    have hh : (f e : Fin n) = (f e' : Fin n) := congrArg Subtype.val h
    rw [hh]
    exact hf e'
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hinj

/-- If the core has fewer than `k` vertices, edges meeting it cannot form a `k`-matching. -/
theorem meetingCore_no_matching (n r k : ℕ) (A : Set (Fin n))
    (hA : A.ncard < k) :
    ¬ ∃ M ⊆ (meetingCore n r A).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hd⟩
  have hle := matching_meeting_core_bound n A M (fun _ he => (hM he).2) hd
  rw [hcard] at hle
  omega

/-- The second construction gives a lower bound for any core of size less than `k`. -/
theorem meetingCore_le_extremal (n r k : ℕ) (A : Set (Fin n))
    (hA : A.ncard < k) :
    n.choose r - (n - A.ncard).choose r ≤ extremal n r k := by
  rw [← meetingCore_edge_count n r A]
  exact edge_count_le_extremal n r k (meetingCore n r A) rfl
    (fun _ he => he.1) (meetingCore_no_matching n r k A hA)

/-- Exact lower bound obtained from a core of size `k - 1`. -/
theorem meeting_core_exact_lower_bound (n r k : ℕ) (hk : 0 < k)
    (hn : k - 1 ≤ n) :
    n.choose r - (n - (k - 1)).choose r ≤ extremal n r k := by
  have hsize : k - 1 ≤ (Set.univ : Set (Fin n)).ncard := by simpa using hn
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq hsize
  have hsmall : A.ncard < k := by omega
  simpa [hA] using meetingCore_le_extremal n r k A hsmall

/-- The second term of the requested formula. The inequality between complement
sizes also covers `n = k - 1`, when natural subtraction prevents rewriting them as equal. -/
theorem meeting_core_lower_bound (n r k : ℕ) (hk : 0 < k)
    (hn : k - 1 ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ extremal n r k := by
  have harith : n - (k - 1) ≤ n - k + 1 := by omega
  exact (Nat.sub_le_sub_left (Nat.choose_le_choose r harith) (n.choose r)).trans
    (meeting_core_exact_lower_bound n r k hk hn)

/-- Both standard constructions give the conjectured maximum as a lower bound.
Only positivity of `r` and `k`, and room for the first core, are needed. -/
theorem max_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      extremal n r k := by
  have hkr : k ≤ r * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r from hr)
  have hkn : k - 1 ≤ n := (Nat.sub_le_sub_right hkr 1).trans hn
  exact max_le (clique_lower_bound n r k hr hk hn)
    (meeting_core_lower_bound n r k hk hkn)

end Erdos1020.Bounds
