import Submission.PerfectBoundary

/-!
# An elementary large-range star bound

The degree-splitting induction proves the exact star bound when
`n ≥ r^2 * (k-1)^2 * (r-1) + 1`, with `r ≥ 3`, `k ≥ 1`, and `n ≥ r*k-1`.
The induction is formulated on a chosen vertex set, so deleting a vertex
requires no change of ambient type. No result from `Submission.Spec` is used.
-/

namespace Erdos1020Aux

/-- Count uniform edges containing a prescribed set, by removing that set. -/
theorem containing_family_bound {N r : ℕ} {V S : Set (Fin N)}
    {E : Set (Set (Fin N))} (hSV : S ⊆ V)
    (hV : ∀ e ∈ E, e ⊆ V) (hu : ∀ e ∈ E, e.ncard = r)
    (hS : ∀ e ∈ E, S ⊆ e) :
    E.ncard ≤ (V.ncard - S.ncard).choose (r - S.ncard) := by
  rw [← Set.ncard_sdiff hSV, ← completeFamily_ncard]
  apply Set.ncard_le_ncard_of_injOn (fun e => e \ S)
  · intro e he
    exact ⟨Set.sdiff_subset_sdiff_left (hV e he), by rw [Set.ncard_sdiff (hS e he), hu e he]⟩
  · intro e he f hf hef
    have heq := congrArg (fun t : Set (Fin N) => t ∪ S) hef
    simpa only [Set.sdiff_union_of_subset (hS e he), Set.sdiff_union_of_subset (hS f hf)] using heq

/-- A vertex cover bounds the edge count by the sum of its degree bounds. -/
theorem cover_degree_bound {N D : ℕ} {E : Set (Set (Fin N))} {U : Set (Fin N)}
    (hcover : ∀ e ∈ E, (e ∩ U).Nonempty)
    (hdeg : ∀ v ∈ U, {e ∈ E | v ∈ e}.ncard ≤ D) :
    E.ncard ≤ U.ncard * D := by
  classical
  let T := (Set.toFinite U).toFinset
  have hsub : E ⊆ ⋃ v ∈ T, {e ∈ E | v ∈ e} := by
    intro e he
    obtain ⟨v, hve, hvU⟩ := hcover e he
    exact Set.mem_iUnion₂.mpr ⟨v, by simpa [T] using hvU, he, hve⟩
  calc
    E.ncard ≤ (⋃ v ∈ T, {e ∈ E | v ∈ e}).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ v ∈ T, {e ∈ E | v ∈ e}.ncard := T.set_ncard_biUnion_le _
    _ ≤ ∑ _v ∈ T, D := Finset.sum_le_sum (fun v hv => hdeg v (by simpa [T] using hv))
    _ = U.ncard * D := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact congrArg (fun m => m * D) (Set.ncard_eq_toFinset_card U _).symm

/-- The union of a maximum matching meets every positive-sized edge. -/
theorem maximum_matching_covers {N r : ℕ} (hr : 0 < r)
    {E M : Set (Set (Fin N))} (hu : ∀ e ∈ E, e.ncard = r)
    (hME : M ⊆ E) (hd : M.PairwiseDisjoint id)
    (hmax : ∀ M' ⊆ E, M'.PairwiseDisjoint id → M'.ncard ≤ M.ncard) :
    ∀ e ∈ E, (e ∩ (⋃ f ∈ M, f)).Nonempty := by
  classical
  intro e he
  by_contra h
  have hdis : ∀ f ∈ M, Disjoint e f := by
    intro f hf
    exact Set.disjoint_left.mpr (fun x hxe hxf =>
      h ⟨x, hxe, Set.mem_iUnion₂.mpr ⟨f, hf, hxf⟩⟩)
  have hnot : e ∉ M := by
    intro hem
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite e)).mp (by rw [hu e he]; exact hr)
    exact Set.disjoint_left.mp (hdis e hem) hx hx
  have hdi : (insert e M).PairwiseDisjoint id :=
    Set.pairwiseDisjoint_insert.mpr ⟨hd, fun f hf _ => hdis f hf⟩
  have hc := hmax (insert e M) (Set.insert_subset_iff.mpr ⟨he, hME⟩) hdi
  rw [Set.ncard_insert_of_notMem hnot] at hc
  omega

/-- A matching-free family has a cover consisting of at most `r*s` vertices. -/
theorem exists_small_matching_cover {N r s : ℕ} (hr : 0 < r)
    {E : Set (Set (Fin N))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = s + 1 ∧ M.PairwiseDisjoint id) :
    ∃ U : Set (Fin N), U.ncard ≤ r * s ∧ ∀ e ∈ E, (e ∩ U).Nonempty := by
  classical
  let A : Set (Set (Set (Fin N))) := {M | M ⊆ E ∧ M.PairwiseDisjoint id}
  have hA : A.Nonempty := ⟨∅, Set.empty_subset E, by simp⟩
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image A Set.ncard (Set.toFinite A) hA
  have hmax' : ∀ M' ⊆ E, M'.PairwiseDisjoint id → M'.ncard ≤ M.ncard :=
    fun M' hsub hd => hmax M' ⟨hsub, hd⟩
  refine ⟨⋃ e ∈ M, e, ?_, maximum_matching_covers hr hu hM.1 hM.2 hmax'⟩
  rw [matching_union_ncard (fun e he => hu e (hM.1 he)) hM.2]
  exact Nat.mul_le_mul_left r (Nat.le_of_lt_succ ((no_matching_iff E).mp hm M hM.1 hM.2))

/-- A vertex above the codegree threshold can be deleted while decreasing
 the forbidden matching size by one. -/
theorem high_degree_deletion {N r s : ℕ} (hr : 0 < r)
    {V : Set (Fin N)} {E : Set (Set (Fin N))} {v : Fin N} (hv : v ∈ V)
    (hV : ∀ e ∈ E, e ⊆ V) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = s + 1 ∧ M.PairwiseDisjoint id)
    (hdeg : r * s * (V.ncard - 2).choose (r - 2) < {e ∈ E | v ∈ e}.ncard) :
    ¬ ∃ M ⊆ {e ∈ E | v ∉ e}, M.ncard = s ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hME : M ⊆ E := fun e he => (hM he).1
  have hmax : ∀ M' ⊆ E, M'.PairwiseDisjoint id → M'.ncard ≤ M.ncard := by
    intro M' hM' hd'
    have := (no_matching_iff E).mp hm M' hM' hd'
    omega
  let U : Set (Fin N) := ⋃ e ∈ M, e
  have hU : U.ncard = r * s := by
    rw [matching_union_ncard (fun e he => hu e (hME he)) hd, hc]
  have hvU : v ∉ U := by
    intro hmem
    obtain ⟨e, heM, hve⟩ := Set.mem_iUnion₂.mp hmem
    exact (hM heM).2 hve
  have hUV : U ⊆ V := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    exact hV e (hME he) hxe
  have hbound : {e ∈ E | v ∈ e}.ncard ≤ U.ncard * (V.ncard - 2).choose (r - 2) := by
    apply cover_degree_bound
    · intro e he
      exact maximum_matching_covers hr hu hME hd hmax e he.1
    · intro w hw
      have hvw : v ≠ w := fun h => hvU (h ▸ hw)
      have hpair := containing_family_bound (S := {v, w}) (V := V)
        (E := {e ∈ {e ∈ E | v ∈ e} | w ∈ e})
        (Set.pair_subset hv (hUV hw))
        (fun e he => hV e he.1.1) (fun e he => hu e he.1.1)
        (fun e he => Set.pair_subset he.1.2 he.2)
      simpa only [Set.ncard_pair hvw] using hpair
  rw [hU] at hbound
  omega

/-- The quadratic threshold is inherited after deleting one vertex. -/
theorem largeRange_threshold_pred {n r s : ℕ} (hr : 3 ≤ r)
    (hn : r ^ 2 * (s + 1) ^ 2 * (r - 1) + 1 ≤ n) :
    r ^ 2 * s ^ 2 * (r - 1) + 1 ≤ n - 1 := by
  let A := r ^ 2 * (r - 1)
  have hr0 : 0 < r := by omega
  have hrpred : 0 < r - 1 := by omega
  have hA : 0 < A := Nat.mul_pos (pow_pos hr0 _) hrpred
  have hsq : s ^ 2 + 1 ≤ (s + 1) ^ 2 := by
    calc
      _ ≤ s ^ 2 + 2 * s + 1 := by omega
      _ = _ := by ring
  have hstep : r ^ 2 * s ^ 2 * (r - 1) + 1 ≤ r ^ 2 * (s + 1) ^ 2 * (r - 1) := by
    calc
      _ = A * s ^ 2 + 1 := by dsimp [A]; ring
      _ ≤ A * (s ^ 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ A * (s + 1) ^ 2 := Nat.mul_le_mul_left A hsq
      _ = _ := by dsimp [A]; ring
  omega

/-- The low-degree estimate is no larger than one full star at this threshold. -/
theorem largeRange_quadratic_choose_bound {n r s : ℕ} (hr : 3 ≤ r) (hn2 : 2 ≤ n)
    (hn : r ^ 2 * s ^ 2 * (r - 1) + 1 ≤ n) :
    r ^ 2 * s ^ 2 * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
  have hid := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  have hnsub : n - 2 + 1 = n - 1 := by omega
  have hrsub : r - 2 + 1 = r - 1 := by omega
  rw [hnsub, hrsub] at hid
  apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
  calc
    _ = (r ^ 2 * s ^ 2 * (r - 1)) * (n - 2).choose (r - 2) := by ring
    _ ≤ (n - 1) * (n - 2).choose (r - 2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := hid

/-- The star upper bound on a chosen finite vertex set. The ambient set is
unchanged by the deletion step of the induction. -/
theorem family_upper_bound_large_on {N r s : ℕ} (hr : 3 ≤ r)
    {V : Set (Fin N)} {E : Set (Set (Fin N))}
    (hn : r * (s + 1) - 1 ≤ V.ncard)
    (hlarge : r ^ 2 * s ^ 2 * (r - 1) + 1 ≤ V.ncard)
    (hV : ∀ e ∈ E, e ⊆ V) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = s + 1 ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ V.ncard.choose r - (V.ncard - s).choose r := by
  classical
  induction s generalizing V E with
  | zero =>
      have hE := (no_one_matching_iff E).mp hm
      simp [hE]
  | succ s ih =>
      have hr0 : 0 < r := by omega
      have hkn : s + 2 ≤ V.ncard := (parameter_sanity hr (by omega) hn).1
      have hn2 : 2 ≤ V.ncard := by omega
      have hsmall : (V.ncard - (s + 1)).choose r ≤ (V.ncard - 1).choose r :=
        Nat.choose_le_choose r (by omega)
      by_cases hex : ∃ v ∈ V,
          r * (s + 1) * (V.ncard - 2).choose (r - 2) < {e ∈ E | v ∈ e}.ncard
      · obtain ⟨v, hv, hdeg⟩ := hex
        let H : Set (Set (Fin N)) := {e ∈ E | v ∉ e}
        let T : Set (Set (Fin N)) := {e ∈ E | v ∈ e}
        have hcV : (V \ {v}).ncard = V.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv
        have hn' : r * (s + 1) - 1 ≤ (V \ {v}).ncard := by
          rw [hcV]
          have hmul : r * (s + 1 + 1) = r * (s + 1) + r := by ring
          change r * (s + 1 + 1) - 1 ≤ V.ncard at hn
          rw [hmul] at hn
          omega
        have hlarge' : r ^ 2 * s ^ 2 * (r - 1) + 1 ≤ (V \ {v}).ncard := by
          rw [hcV]
          exact largeRange_threshold_pred hr hlarge
        have hVH : ∀ e ∈ H, e ⊆ V \ {v} := by
          intro e he x hx
          exact ⟨hV e he.1 hx, by simpa only [Set.mem_singleton_iff] using
            (show x ≠ v from fun h => he.2 (h ▸ hx))⟩
        have hmH : ¬ ∃ M ⊆ H, M.ncard = s + 1 ∧ M.PairwiseDisjoint id :=
          high_degree_deletion hr0 hv hV hu hm hdeg
        have hIH := ih hn' hlarge' hVH (fun e he => hu e he.1) hmH
        have hsub : V.ncard - 1 - s = V.ncard - (s + 1) := by omega
        rw [hcV, hsub] at hIH
        have hT : T.ncard ≤ (V.ncard - 1).choose (r - 1) := by
          have h := containing_family_bound (S := {v}) (V := V) (E := T)
            (Set.singleton_subset_iff.mpr hv) (fun e he => hV e he.1)
            (fun e he => hu e he.1) (fun e he => Set.singleton_subset_iff.mpr he.2)
          simpa only [Set.ncard_singleton] using h
        have hsplit : E = H ∪ T := by ext e; simp only [H, T, Set.mem_union, Set.mem_ofPred_eq]; tauto
        have hcount : E.ncard ≤ H.ncard + T.ncard := by rw [hsplit]; exact Set.ncard_union_le _ _
        have hpascal : V.ncard.choose r = (V.ncard - 1).choose (r - 1) +
            (V.ncard - 1).choose r := by
          simpa only [Nat.sub_add_cancel (show 1 ≤ V.ncard by omega)] using
            Nat.choose_succ_left (V.ncard - 1) r hr0
        omega
      · have hdeg : ∀ v : Fin N,
            {e ∈ E | v ∈ e}.ncard ≤ r * (s + 1) * (V.ncard - 2).choose (r - 2) := by
          intro v
          by_cases hv : v ∈ V
          · exact Nat.le_of_not_gt (fun h => hex ⟨v, hv, h⟩)
          · have he : {e ∈ E | v ∈ e} = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              rintro e ⟨he, hve⟩
              exact hv (hV e he hve)
            simp only [he, Set.ncard_empty, Nat.zero_le]
        obtain ⟨U, hU, hcover⟩ := exists_small_matching_cover hr0 hu hm
        calc
          E.ncard ≤ U.ncard * (r * (s + 1) * (V.ncard - 2).choose (r - 2)) :=
            cover_degree_bound hcover (fun v _ => hdeg v)
          _ ≤ (r * (s + 1)) * (r * (s + 1) * (V.ncard - 2).choose (r - 2)) :=
            Nat.mul_le_mul_right _ hU
          _ = r ^ 2 * (s + 1) ^ 2 * (V.ncard - 2).choose (r - 2) := by ring
          _ ≤ (V.ncard - 1).choose (r - 1) := largeRange_quadratic_choose_bound hr hn2 hlarge
          _ ≤ V.ncard.choose r - (V.ncard - (s + 1)).choose r := by
            rw [← choose_sub_choose_pred (by omega) hr0]
            omega

/-- The exact star upper bound at the elementary quadratic threshold. -/
theorem family_upper_bound_large_range {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n)
    {E : Set (Set (Fin n))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h := family_upper_bound_large_on (s := k - 1) hr (V := Set.univ) (E := E)
    (by simpa only [Set.ncard_univ, Nat.card_fin, hk'] using hn)
    (by simpa only [Set.ncard_univ, Nat.card_fin] using hlarge)
    (fun e _ => Set.subset_univ e) hu (by simpa only [hk'] using hm)
  simpa only [Set.ncard_univ, Nat.card_fin, ← (parameter_sanity hr hk hn).2.1] using h

/-- The star construction attains the large-range upper bound. -/
theorem sSup_attainableCounts_large_range_eq_star {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n) :
    sSup (attainableCounts n r k) = n.choose r - (n - k + 1).choose r := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨E, hu, hm, hc⟩
    rw [← hc]
    exact family_upper_bound_large_range hr hk hn hlarge hu hm
  · exact le_csSup (attainableCounts_bddAbove n r k)
      (meeting_count_mem_attainableCounts hr hk hn)

/-- In particular the conjectured maximum formula holds in this large range. -/
theorem sSup_attainableCounts_large_range_formula {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n) :
    sSup (attainableCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm ?_ (sSup_attainableCounts_lower_bound hr hk hn)
  rw [sSup_attainableCounts_large_range_eq_star hr hk hn hlarge]
  exact le_max_right _ _

/-- The same exact star value for the original full-vertex-set hypergraph
supremum, without importing or defining `Erdos1020.f`. -/
theorem sSup_hypergraphCounts_large_range_eq_star {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n) :
    sSup {m : ℕ | ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} = n.choose r - (n - k + 1).choose r := by
  have hset : {m : ℕ | ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} = attainableCounts n r k := by
    ext m
    exact (mem_attainableCounts_iff_hypergraph n r k m).symm
  rw [hset]
  exact sSup_attainableCounts_large_range_eq_star hr hk hn hlarge

/-- The original hypergraph supremum also satisfies the maximum formula. -/
theorem sSup_hypergraphCounts_large_range_formula {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n) :
    sSup {m : ℕ | ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rw [sSup_hypergraphCounts_large_range_eq_star hr hk hn hlarge]
  exact (sSup_attainableCounts_large_range_eq_star hr hk hn hlarge).symm.trans
    (sSup_attainableCounts_large_range_formula hr hk hn hlarge)

end Erdos1020Aux
