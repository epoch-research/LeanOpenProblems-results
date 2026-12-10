import Submission.Basic

/-!
# Lower bounds and exact special cases for matching-free uniform families

This file proves the conjectured lower bound for the supremum of
`attainableCounts`, using the two constructions in `Submission.Basic`.
It also proves the exact formula for `k = 1`, for `n = r * k - 1`, and for
`k = 2` (using mathlib's Erdős–Ko–Rado theorem). The final reduction isolates
the general family upper bound still needed for the matching conjecture.

No general matching-conjecture upper bound is asserted here.
-/

namespace Erdos1020Aux

/- ## Parameter arithmetic and construction lower bounds -/

/-- In the conjectured range, the subtraction in the meeting construction
agrees with the subtraction in the conjectured formula. -/
theorem parameter_sanity {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    k ≤ n ∧ n - k + 1 = n - (k - 1) ∧ r * k - 1 + 1 = r * k ∧
      (n - k + 1).choose r ≤ n.choose r := by
  have hmul := Nat.mul_le_mul_right k hr
  have hkn : k ≤ n := by omega
  refine ⟨hkn, by omega, by omega, ?_⟩
  exact Nat.choose_le_choose r (by omega)

/-- The complete family on `r * k - 1` vertices gives the first term. -/
theorem clique_count_mem_attainableCounts {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ∈ attainableCounts n r k := by
  have hp : 0 < r * k := Nat.mul_pos hr hk
  exact choose_mem_attainableCounts hn (by omega)

/-- All `r`-sets meeting `k - 1` fixed vertices give the second term. -/
theorem meeting_count_mem_attainableCounts {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    n.choose r - (n - k + 1).choose r ∈ attainableCounts n r k := by
  have hs := parameter_sanity hr hk hn
  have h := choose_sub_choose_mem_attainableCounts (n := n) (s := k - 1) r
    (show k - 1 ≤ n by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega), ← hs.2.1] using h

/-- The full conjectured lower bound, obtained from the two standard constructions. -/
theorem sSup_attainableCounts_lower_bound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      sSup (attainableCounts n r k) := by
  apply max_le
  · exact le_csSup (attainableCounts_bddAbove n r k)
      (clique_count_mem_attainableCounts (by omega) hk hn)
  · exact le_csSup (attainableCounts_bddAbove n r k)
      (meeting_count_mem_attainableCounts hr hk hn)

/- ## A forbidden singleton and the complete-family boundary -/

/-- Excluding a one-edge matching is exactly saying that the family is empty. -/
theorem no_one_matching_iff {n : ℕ} (E : Set (Set (Fin n))) :
    (¬ ∃ M ⊆ E, M.ncard = 1 ∧ M.PairwiseDisjoint id) ↔ E = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact h ⟨{e}, Set.singleton_subset_iff.mpr he, Set.ncard_singleton _,
      Set.pairwiseDisjoint_singleton _ _⟩
  · rintro rfl ⟨M, hM, hc, _⟩
    have hMe : M = ∅ := Set.subset_empty_iff.mp hM
    subst M
    simp at hc

theorem sSup_attainableCounts_one (n r : ℕ) :
    sSup (attainableCounts n r 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro m ⟨E, _, hm, hc⟩
  have he := (no_one_matching_iff E).mp hm
  simpa [he] using hc.symm.le

/-- The exact conjectured formula for `k = 1`. -/
theorem sSup_attainableCounts_one_formula {n r : ℕ} (hr : 3 ≤ r)
    (hn : r * 1 - 1 ≤ n) :
    sSup (attainableCounts n r 1) = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  have hlt : r - 1 < r := by omega
  have hsub : n - 1 + 1 = n := by omega
  simp [sSup_attainableCounts_one, Nat.choose_eq_zero_of_lt hlt, hsub]

/-- Below `r * k` vertices, even the family of all `r`-sets has no `k`-matching. -/
theorem sSup_attainableCounts_eq_choose_of_lt_mul {n r k : ℕ} (hn : n < r * k) :
    sSup (attainableCounts n r k) = n.choose r := by
  apply le_antisymm (sSup_attainableCounts_le_choose n r k)
  exact le_csSup (attainableCounts_bddAbove n r k)
    (choose_mem_attainableCounts (le_refl n) hn)

/-- The exact conjectured formula on the boundary `n = r * k - 1`. -/
theorem sSup_attainableCounts_boundary_formula {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    sSup (attainableCounts (r * k - 1) r k) = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  have hp : 0 < r * k := Nat.mul_pos (by omega) hk
  rw [sSup_attainableCounts_eq_choose_of_lt_mul (by omega)]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/- ## Translating set families into finsets of finite subsets -/

/-- Enumerate every edge of `E` by a finset and enumerate the resulting family.
The conversion of edges is injective, so no edges are lost or identified. -/
noncomputable def familyFinset {n : ℕ} (E : Set (Set (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Set.toFinite E).toFinset.image (fun e => (Set.toFinite e).toFinset)

@[simp] theorem mem_familyFinset {n : ℕ} {E : Set (Set (Fin n))}
    {e : Finset (Fin n)} :
    e ∈ familyFinset E ↔ (e : Set (Fin n)) ∈ E := by
  classical
  simp only [familyFinset, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro he
    refine ⟨(e : Set (Fin n)), he, ?_⟩
    apply Finset.coe_injective
    exact Set.Finite.coe_toFinset _

/-- The conversion preserves the cardinality of the entire family. -/
@[simp] theorem familyFinset_card {n : ℕ} (E : Set (Set (Fin n))) :
    (familyFinset E).card = E.ncard := by
  classical
  rw [familyFinset, Finset.card_image_of_injective _
    (fun _ _ h => Set.Finite.toFinset_inj.mp h)]
  exact (Set.ncard_eq_toFinset_card E _).symm

/-- Uniformity becomes mathlib's `Set.Sized` predicate. -/
theorem familyFinset_sized {n r : ℕ} {E : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r) :
    (familyFinset E : Set (Finset (Fin n))).Sized r := by
  intro e he
  simpa using hu (e : Set (Fin n)) (mem_familyFinset.mp he)

/-- Intersecting set families become intersecting families of finsets. -/
theorem familyFinset_intersecting {n : ℕ} {E : Set (Set (Fin n))}
    (hE : E.Intersecting) :
    (familyFinset E : Set (Finset (Fin n))).Intersecting := by
  intro e he f hf hd
  exact hE (mem_familyFinset.mp he) (mem_familyFinset.mp hf)
    (Finset.disjoint_coe.mpr hd)

/- ## Positive edge size and intersecting families -/

/-- A positive-sized edge meets itself. This handles the diagonal, which is
part of `Set.Intersecting` but not of `Set.PairwiseDisjoint`. -/
theorem uniform_self_intersection_nonempty {n r : ℕ} {e : Set (Fin n)}
    (hr : 0 < r) (he : e.ncard = r) : (e ∩ e).Nonempty := by
  rw [Set.inter_self]
  exact (Set.ncard_pos (Set.toFinite e)).mp (by omega)

/-- In particular a singleton family of positive-sized edges is intersecting. -/
theorem uniform_singleton_intersecting {n r : ℕ} {e : Set (Fin n)}
    (hr : 0 < r) (he : e.ncard = r) : ({e} : Set (Set (Fin n))).Intersecting := by
  apply Set.intersecting_singleton.mpr
  intro h
  exact (uniform_self_intersection_nonempty hr he).ne_empty (by simp [h])

/-- For positive uniformity, excluding two disjoint edges is equivalent to
being intersecting, including self-intersections. -/
theorem no_two_matching_iff_intersecting {n r : ℕ} {E : Set (Set (Fin n))}
    (hr : 0 < r) (hu : ∀ e ∈ E, e.ncard = r) :
    (¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) ↔ E.Intersecting := by
  classical
  constructor
  · intro hm e he f hf hd
    by_cases hef : e = f
    · subst f
      exact (uniform_singleton_intersecting hr (hu e he)) (by simp) (by simp) hd
    · apply hm
      refine ⟨{e, f}, Set.pair_subset he hf, Set.ncard_pair hef, ?_⟩
      simpa only [Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_singleton,
        Set.mem_singleton_iff, id_eq, true_and, forall_eq] using (fun _ : e ≠ f => hd)
  · rintro hE ⟨M, hM, hc, hd⟩
    obtain ⟨e, he, f, hf, hef⟩ := (Set.one_lt_ncard (Set.toFinite M)).mp
      (show 1 < M.ncard by omega)
    exact hE (hM he) (hM hf) (hd he hf hef)

/-- Erdős–Ko–Rado, stated directly for the set families used by
`attainableCounts`. -/
theorem family_upper_bound_two {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n)
    {E : Set (Set (Fin n))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (n - 1).choose (r - 1) := by
  have hI := (no_two_matching_iff_intersecting hr hu).mp hm
  have h := Finset.erdos_ko_rado (familyFinset_intersecting hI) (familyFinset_sized hu)
    (show r ≤ n / 2 by omega)
  simpa using h

/- ## The exact two-edge formula -/

/-- Pascal's identity written as the size of a one-vertex meeting family. -/
theorem choose_sub_choose_pred {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    n.choose r - (n - 1).choose r = (n - 1).choose (r - 1) := by
  have hpascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    convert Nat.choose_succ_succ' (n - 1) (r - 1) using 1 <;>
      simp [Nat.sub_add_cancel (show 1 ≤ n by omega),
        Nat.sub_add_cancel (show 1 ≤ r by omega)]
  omega

/-- In the Erdős–Ko–Rado range, the maximum is the size of a full star. -/
theorem sSup_attainableCounts_two_eq_star {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) :
    sSup (attainableCounts n r 2) = (n - 1).choose (r - 1) := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨E, hu, hm, hc⟩
    rw [← hc]
    exact family_upper_bound_two hr hn hu hm
  · rw [← choose_sub_choose_pred (show 0 < n by omega) hr]
    exact le_csSup (attainableCounts_bddAbove n r 2)
      (choose_sub_choose_mem_attainableCounts r (show 1 ≤ n by omega))

/-- The exact conjectured formula for `k = 2` throughout its allowed range.
At `n = 2 * r - 1` use the complete family; otherwise use Erdős–Ko–Rado. -/
theorem sSup_attainableCounts_two_formula {n r : ℕ} (hr : 3 ≤ r)
    (hn : r * 2 - 1 ≤ n) :
    sSup (attainableCounts n r 2) = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hb : n = r * 2 - 1
  · subst n
    exact sSup_attainableCounts_boundary_formula hr (by decide)
  · have hn' : 2 * r ≤ n := by omega
    apply le_antisymm ?_ (sSup_attainableCounts_lower_bound hr (by decide) hn)
    rw [sSup_attainableCounts_two_eq_star (by omega) hn']
    have hsub : n - 2 + 1 = n - 1 := by omega
    have hstar : (n - 1).choose (r - 1) = n.choose r - (n - 2 + 1).choose r := by
      rw [hsub, choose_sub_choose_pred (by omega) (by omega)]
    rw [hstar]
    exact le_max_right _ _

/- ## Reduction to the remaining family upper bound -/

/-- To prove the desired equality it suffices to prove the general upper bound
for every matching-free uniform family. This theorem does not assume or assert
that this upper-bound hypothesis has been established. -/
theorem sSup_attainableCounts_eq_of_family_upper_bound {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hupper : ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) :
    sSup (attainableCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm ?_ (sSup_attainableCounts_lower_bound hr hk hn)
  apply csSup_le'
  rintro m ⟨E, hu, hm, hc⟩
  rw [← hc]
  exact hupper E hu hm

/-- The general family upper bound is precisely the remaining part of the
conjectured equality: the reverse inequality is already proved by construction. -/
theorem sSup_attainableCounts_eq_iff_family_upper_bound {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n) :
    (sSup (attainableCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) ↔
    (∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro heq E hu hm
    rw [← heq]
    exact le_csSup (attainableCounts_bddAbove n r k) ⟨E, hu, hm, rfl⟩
  · exact sSup_attainableCounts_eq_of_family_upper_bound hr hk hn

end Erdos1020Aux
