import Submission.LargeRange

/-!
# An elementary linear-range star bound

The exact star bound holds for `r ≥ 3`, `k > 0`, `n ≥ r*k-1`, and
`n ≥ (r^2+1)*(k-1)*(r-1)+1`. We reuse the degree-splitting helpers from
`LargeRange`; the improvement is the elementary binomial estimate below.
No result from `Submission.Spec` is used.
-/

namespace Erdos1020Aux

/-- The linear threshold is inherited after deleting one vertex. -/
theorem linearRange_threshold_pred {n r s : ℕ} (hr : 3 ≤ r)
    (hn : (r ^ 2 + 1) * (s + 1) * (r - 1) + 1 ≤ n) :
    (r ^ 2 + 1) * s * (r - 1) + 1 ≤ n - 1 := by
  have hpos : 0 < (r ^ 2 + 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have heq : (r ^ 2 + 1) * (s + 1) * (r - 1) =
      (r ^ 2 + 1) * s * (r - 1) + (r ^ 2 + 1) * (r - 1) := by ring
  rw [heq] at hn
  omega

/-- Addition-only form of `star(n,s) ≥ s * choose(n-s,r-1)`. -/
theorem linearRange_star_lower {n r s : ℕ} (hr : 0 < r) (hs : s ≤ n) :
    s * (n - s).choose (r - 1) + (n - s).choose r ≤ n.choose r := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
      have hi := ih (n := n - 1) (by omega)
      have hsub : n - 1 - s = n - (s + 1) := by omega
      rw [hsub] at hi
      have hm := Nat.choose_le_choose (r - 1) (show n - (s + 1) ≤ n - 1 by omega)
      have hp : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
          Nat.choose_succ_left (n - 1) r hr
      change (s + 1) * (n - (s + 1)).choose (r - 1) +
        (n - (s + 1)).choose r ≤ n.choose r
      nlinarith only [hi, hm, hp]

/-- Telescope Pascal, bounding each lost term by `choose(n-2,r-2)`.
Here the star has `s+1` distinguished vertices. -/
theorem linearRange_choose_gap {n r s : ℕ} (hr : 2 ≤ r) (hs : s + 1 ≤ n) :
    (n - 1).choose (r - 1) ≤
      (n - (s + 1)).choose (r - 1) + s * (n - 2).choose (r - 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hi := ih (by omega)
      have hpos : 0 < n - (s + 1) := by omega
      have hsub : n - (s + 1) - 1 = n - (s + 1 + 1) := by omega
      have hp : (n - (s + 1)).choose (r - 1) =
          (n - (s + 1 + 1)).choose (r - 2) +
          (n - (s + 1 + 1)).choose (r - 1) := by
        have h := Nat.choose_succ_left (n - (s + 1) - 1) (r - 1) (by omega)
        rw [Nat.sub_add_cancel hpos, hsub] at h
        simpa only [Nat.sub_sub, Nat.reduceAdd] using h
      have hm := Nat.choose_le_choose (r - 2)
        (show n - (s + 1 + 1) ≤ n - 2 by omega)
      change (n - 1).choose (r - 1) ≤
        (n - (s + 1 + 1)).choose (r - 1) + (s + 1) * (n - 2).choose (r - 2)
      nlinarith only [hi, hp, hm]

/-- The threshold and `(r-1) A = (n-1) B` give `A ≥ (r²+1)s B`. -/
theorem linearRange_choose_bound {n r s : ℕ} (hr : 3 ≤ r) (hn2 : 2 ≤ n)
    (hn : (r ^ 2 + 1) * s * (r - 1) + 1 ≤ n) :
    (r ^ 2 + 1) * s * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
  have hid := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  have hnsub : n - 2 + 1 = n - 1 := by omega
  have hrsub : r - 2 + 1 = r - 1 := by omega
  rw [hnsub, hrsub] at hid
  apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
  calc
    _ = ((r ^ 2 + 1) * s * (r - 1)) * (n - 2).choose (r - 2) := by ring
    _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := hid

/-- At the linear threshold, the full star dominates the low-degree estimate. -/
theorem linearRange_low_degree_bound {n r s : ℕ} (hr : 3 ≤ r) (hn2 : 2 ≤ n)
    (hs : s ≤ n) (hn : (r ^ 2 + 1) * s * (r - 1) + 1 ≤ n) :
    r ^ 2 * s ^ 2 * (n - 2).choose (r - 2) ≤
      n.choose r - (n - s).choose r := by
  cases s with
  | zero => simp
  | succ s =>
      have hlo := linearRange_star_lower (r := r) (by omega) hs
      have hgap := linearRange_choose_gap (r := r) (s := s) (by omega) hs
      have hA := linearRange_choose_bound hr hn2 hn
      have hgapmul := Nat.mul_le_mul_left (s + 1) hgap
      have hAmul := Nat.mul_le_mul_left (s + 1) hA
      have htotal : r ^ 2 * (s + 1) ^ 2 * (n - 2).choose (r - 2) +
          (n - (s + 1)).choose r ≤ n.choose r := by
        nlinarith only [hlo, hgapmul, hAmul,
          Nat.zero_le ((s + 1) * (n - 2).choose (r - 2))]
      exact Nat.le_sub_of_add_le htotal

/-- The star upper bound on a chosen finite vertex set. The ambient set is
unchanged by the deletion step of the induction. -/
theorem family_upper_bound_linear_on {N r s : ℕ} (hr : 3 ≤ r)
    {V : Set (Fin N)} {E : Set (Set (Fin N))}
    (hn : r * (s + 1) - 1 ≤ V.ncard)
    (hlarge : (r ^ 2 + 1) * s * (r - 1) + 1 ≤ V.ncard)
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
        have hlarge' : (r ^ 2 + 1) * s * (r - 1) + 1 ≤ (V \ {v}).ncard := by
          rw [hcV]
          exact linearRange_threshold_pred hr hlarge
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
          _ ≤ V.ncard.choose r - (V.ncard - (s + 1)).choose r :=
            linearRange_low_degree_bound hr hn2 (by omega) hlarge

/-- The exact star upper bound at the elementary linear threshold. -/
theorem family_upper_bound_linear_range {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (hlarge : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n)
    {E : Set (Set (Fin n))} (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h := family_upper_bound_linear_on (s := k - 1) hr (V := Set.univ) (E := E)
    (by simpa only [Set.ncard_univ, Nat.card_fin, hk'] using hn)
    (by simpa only [Set.ncard_univ, Nat.card_fin] using hlarge)
    (fun e _ => Set.subset_univ e) hu (by simpa only [hk'] using hm)
  simpa only [Set.ncard_univ, Nat.card_fin, ← (parameter_sanity hr hk hn).2.1] using h

/-- The star construction attains the linear-range upper bound. -/
theorem sSup_attainableCounts_linear_range_eq_star {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n) :
    sSup (attainableCounts n r k) = n.choose r - (n - k + 1).choose r := by
  apply le_antisymm
  · apply csSup_le'
    rintro m ⟨E, hu, hm, hc⟩
    rw [← hc]
    exact family_upper_bound_linear_range hr hk hn hlarge hu hm
  · exact le_csSup (attainableCounts_bddAbove n r k)
      (meeting_count_mem_attainableCounts hr hk hn)

/-- In particular the conjectured maximum formula holds in this linear range. -/
theorem sSup_attainableCounts_linear_range_formula {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n) :
    sSup (attainableCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm ?_ (sSup_attainableCounts_lower_bound hr hk hn)
  rw [sSup_attainableCounts_linear_range_eq_star hr hk hn hlarge]
  exact le_max_right _ _

/-- The same exact star value for the original full-vertex-set hypergraph
supremum, without importing or defining `Erdos1020.f`. -/
theorem sSup_hypergraphCounts_linear_range_eq_star {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n) :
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
  exact sSup_attainableCounts_linear_range_eq_star hr hk hn hlarge

/-- The original hypergraph supremum also satisfies the maximum formula. -/
theorem sSup_hypergraphCounts_linear_range_formula {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n)
    (hlarge : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n) :
    sSup {m : ℕ | ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rw [sSup_hypergraphCounts_linear_range_eq_star hr hk hn hlarge]
  exact (sSup_attainableCounts_linear_range_eq_star hr hk hn hlarge).symm.trans
    (sSup_attainableCounts_linear_range_formula hr hk hn hlarge)

end Erdos1020Aux
