import FormalConjecturesUtil

/-!
An elementary sharp large-n matching bound for
`n ≥ r^2 * (r - 1) * (k - 1)^2 + 1`, with `r ≥ 3` and `k ≥ 1`.
Only the upper-bound helpers are defined here. The existing constructions in
`Submission.Spec` supply sharpness; no conjectural matching bound is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace EMCLargeN

variable {α : Type*} [Finite α]

/-- A family of distinct sets has no matching of exactly `k` members. -/
def NoMatching (F : Set (Set α)) (k : ℕ) : Prop :=
  ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id

omit [Finite α] in
/-- Under `NoMatching`, every matching has fewer than `k` members. -/
theorem matching_card_lt {F M : Set (Set α)} {k : ℕ}
    (hF : NoMatching F k) (hM : M ⊆ F) (hd : M.PairwiseDisjoint id) :
    M.ncard < k := by
  by_contra h
  obtain ⟨M', hsub, hcard⟩ := Set.exists_subset_card_eq (s := M) (n := k) (by omega)
  exact hF ⟨M', hsub.trans hM, hcard, hd.subset hsub⟩

omit [Finite α] in
/-- Adjoin a nonempty edge disjoint from the union of a matching. -/
theorem extend_matching {M : Set (Set α)} {e : Set α}
    (hd : M.PairwiseDisjoint id) (he : e.Nonempty)
    (hmiss : ¬ (e ∩ (⋃ a ∈ M, a)).Nonempty) :
    e ∉ M ∧ (insert e M).PairwiseDisjoint id := by
  have hdis : ∀ a ∈ M, Disjoint e a := by
    intro a ha
    apply Set.disjoint_left.mpr
    intro x hxe hxa
    exact hmiss ⟨x, hxe, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hxa⟩⟩⟩
  have hnot : e ∉ M := by
    intro heM
    obtain ⟨x, hx⟩ := he
    exact Set.disjoint_left.mp (hdis e heM) hx hx
  exact ⟨hnot, hd.insert (fun a ha _ ↦ hdis a ha)⟩

/-- A maximal matching provides a small hitting set. -/
theorem exists_small_cover {F : Set (Set α)} {S : Set α} {r k : ℕ}
    (hr : 0 < r) (hunif : ∀ e ∈ F, e.ncard = r)
    (hsub : ∀ e ∈ F, e ⊆ S) (hF : NoMatching F k) :
    ∃ T ⊆ S, T.ncard ≤ r * (k - 1) ∧ ∀ e ∈ F, (e ∩ T).Nonempty := by
  classical
  let P : Set (Set (Set α)) := {M | M ⊆ F ∧ M.PairwiseDisjoint id}
  have hP : P.Nonempty := ⟨∅, Set.empty_subset _, by simp⟩
  obtain ⟨M, hM⟩ := (Set.toFinite P).exists_maximal hP
  have hMF : M ⊆ F := hM.1.1
  have hMd : M.PairwiseDisjoint id := hM.1.2
  have hMk : M.ncard ≤ k - 1 := by
    have := matching_card_lt hF hMF hMd
    omega
  let T : Set α := ⋃ e ∈ M, e
  have hTcard : T.ncard = M.ncard * r := by
    calc
      T.ncard = ∑ᶠ e ∈ M, e.ncard :=
        (Set.toFinite M).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hMd
      _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl (fun e he ↦ hunif e (hMF he))
      _ = M.ncard * r := by
        simp [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M),
          Set.ncard_eq_toFinset_card M]
  refine ⟨T, Set.iUnion_subset (fun e ↦ Set.iUnion_subset (fun he ↦ hsub e (hMF he))), ?_, ?_⟩
  · rw [hTcard, Nat.mul_comm]
    exact Nat.mul_le_mul_left r hMk
  · intro e he
    by_contra hmiss
    have hne : e.Nonempty := (Set.ncard_pos (Set.toFinite e)).mp (by rw [hunif e he]; exact hr)
    obtain ⟨hnot, hd⟩ := extend_matching hMd hne hmiss
    have hp : insert e M ∈ P := ⟨Set.insert_subset he hMF, hd⟩
    exact hnot (hM.mem_of_prop_insert hp)

/-- Counting edges using any hitting set and a uniform degree bound. -/
theorem card_le_cover_mul {F : Set (Set α)} {T : Set α} {d : ℕ}
    (hmeets : ∀ e ∈ F, (e ∩ T).Nonempty)
    (hdeg : ∀ x ∈ T, {e ∈ F | x ∈ e}.ncard ≤ d) : F.ncard ≤ T.ncard * d := by
  classical
  calc
    F.ncard ≤ (⋃ x ∈ T, {e ∈ F | x ∈ e}).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro e he
      obtain ⟨x, hxe, hxT⟩ := hmeets e he
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxT, he, hxe⟩⟩
    _ ≤ ∑ᶠ x ∈ T, ({e ∈ F | x ∈ e} : Set (Set α)).ncard :=
      (Set.toFinite T).ncard_biUnion_le _
    _ ≤ ∑ᶠ x ∈ T, d := by
      simp only [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite T)]
      exact Finset.sum_le_sum (fun x hx ↦ hdeg x (by simpa using hx))
    _ = T.ncard * d := by
      simp [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite T),
        Set.ncard_eq_toFinset_card T]

/-- Removing a prescribed subset injects edges into a smaller uniform layer. -/
theorem containing_card_le {F : Set (Set α)} {S A : Set α} {r : ℕ}
    (hunif : ∀ e ∈ F, e.ncard = r) (hsub : ∀ e ∈ F, e ⊆ S) (hA : A ⊆ S) :
    {e ∈ F | A ⊆ e}.ncard ≤ (S.ncard - A.ncard).choose (r - A.ncard) := by
  let G : Set (Set α) := {e ∈ F | A ⊆ e}
  have hinj : Set.InjOn (fun e : Set α ↦ e \ A) G := by
    intro e he f hf h
    have heq := Set.sdiff_union_of_subset he.2
    have hfq := Set.sdiff_union_of_subset hf.2
    change e \ A = f \ A at h
    rw [← heq, ← hfq, h]
  calc
    G.ncard = ((fun e : Set α ↦ e \ A) '' G).ncard := hinj.ncard_image.symm
    _ ≤ {e ⊆ S \ A | e.ncard = r - A.ncard}.ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro e ⟨f, hf, rfl⟩
      refine ⟨Set.sdiff_subset_sdiff_left (hsub f hf.1), ?_⟩
      rw [Set.ncard_sdiff hf.2, hunif f hf.1]
    _ = (S.ncard - A.ncard).choose (r - A.ncard) := by
      rw [Set.ncard_powerset_ncard (Set.toFinite _) _, Set.ncard_sdiff hA]

/-- Single-vertex completion bound. -/
theorem degree_le {F : Set (Set α)} {S : Set α} {r : ℕ} {x : α}
    (hunif : ∀ e ∈ F, e.ncard = r) (hsub : ∀ e ∈ F, e ⊆ S) (hx : x ∈ S) :
    {e ∈ F | x ∈ e}.ncard ≤ (S.ncard - 1).choose (r - 1) := by
  simpa using containing_card_le hunif hsub (Set.singleton_subset_iff.mpr hx)

/-- Two-distinct-vertices completion bound. -/
theorem pair_degree_le {F : Set (Set α)} {S : Set α} {r : ℕ} {x y : α}
    (hunif : ∀ e ∈ F, e.ncard = r) (hsub : ∀ e ∈ F, e ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    {e ∈ F | x ∈ e ∧ y ∈ e}.ncard ≤ (S.ncard - 2).choose (r - 2) := by
  have hA : ({x, y} : Set α) ⊆ S := Set.pair_subset hx hy
  simpa only [Set.pair_subset_iff, Set.ncard_pair hxy] using containing_card_le hunif hsub hA

/-- A high-degree vertex reduces the forbidden matching size after deletion. -/
theorem delete_noMatching {F : Set (Set α)} {S : Set α} {r k : ℕ} {x : α}
    (hk : 2 ≤ k) (hunif : ∀ e ∈ F, e.ncard = r) (hsub : ∀ e ∈ F, e ⊆ S)
    (hF : NoMatching F k) (hx : x ∈ S)
    (hdeg : r * (k - 1) * (S.ncard - 2).choose (r - 2) < {e ∈ F | x ∈ e}.ncard) :
    NoMatching {e ∈ F | x ∉ e} (k - 1) := by
  classical
  rintro ⟨M, hM, hMk, hMd⟩
  let U : Set α := ⋃ e ∈ M, e
  have hMF : M ⊆ F := fun e he ↦ (hM he).1
  have hUS : U ⊆ S := Set.iUnion_subset (fun e ↦ Set.iUnion_subset (fun he ↦ hsub e (hMF he)))
  have hxU : x ∉ U := by
    intro hxU
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨heM, hxe⟩ := Set.mem_iUnion.mp he
    exact (hM heM).2 hxe
  have hUcard : U.ncard = r * (k - 1) := by
    calc
      U.ncard = ∑ᶠ e ∈ M, e.ncard :=
        (Set.toFinite M).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hMd
      _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl (fun e he ↦ hunif e (hMF he))
      _ = M.ncard * r := by
        simp [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M),
          Set.ncard_eq_toFinset_card M]
      _ = r * (k - 1) := by rw [hMk, Nat.mul_comm]
  have hcover : ∀ e ∈ {e ∈ F | x ∈ e}, (e ∩ U).Nonempty := by
    intro e he
    by_contra hmiss
    obtain ⟨hnot, hd⟩ := extend_matching hMd ⟨x, he.2⟩ hmiss
    apply hF
    refine ⟨insert e M, Set.insert_subset he.1 hMF, ?_, hd⟩
    rw [Set.ncard_insert_of_notMem hnot, hMk]
    omega
  have hpair : ∀ y ∈ U, {e ∈ {e ∈ F | x ∈ e} | y ∈ e}.ncard ≤
      (S.ncard - 2).choose (r - 2) := by
    intro y hy
    have hxy : x ≠ y := by intro h; exact hxU (h ▸ hy)
    simpa only [Set.mem_ofPred_eq, and_assoc] using pair_degree_le hunif hsub hx (hUS hy) hxy
  have hbound := card_le_cover_mul hcover hpair
  rw [hUcard] at hbound
  exact (not_le_of_gt hdeg) hbound

/-- For `k ≥ 2`, the large-n threshold accommodates the clique construction. -/
theorem large_product_size {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) : r * k + 1 ≤ n := by
  have hrsq : r ≤ r ^ 2 := le_self_pow (by omega) (by decide : 2 ≠ 0)
  have hcoeff : 2 * r ≤ r ^ 2 * (r - 1) := by
    calc
      2 * r = r * 2 := Nat.mul_comm _ _
      _ ≤ r ^ 2 * (r - 1) := Nat.mul_le_mul hrsq (by omega)
  have hksq : k - 1 ≤ (k - 1) ^ 2 := le_self_pow (by omega) (by decide : 2 ≠ 0)
  calc
    r * k + 1 ≤ r * (2 * (k - 1)) + 1 := by gcongr; omega
    _ = (2 * r) * (k - 1) + 1 := by ring
    _ ≤ r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hcoeff hksq) 1
    _ ≤ n := hn

/-- Size consequences for the nonbase case; the threshold is only `1` when `k = 1`. -/
theorem large_sizes {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) : r + 1 ≤ n ∧ k + 1 ≤ n := by
  have hprod := large_product_size hr hk hn
  have hR : r ≤ r * k := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  have hK : k ≤ r * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r by omega)
  omega

/-- The exact threshold is inherited by deleting a vertex and reducing `k`. -/
theorem large_delete_size {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) :
    r ^ 2 * (r - 1) * (k - 1 - 1) ^ 2 + 1 ≤ n - 1 := by
  have hsq : (k - 1 - 1) ^ 2 < (k - 1) ^ 2 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  have ha : 0 < r ^ 2 * (r - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have := Nat.mul_lt_mul_of_pos_left hsq ha
  omega

/-- The hypothesis is exactly the numerical condition needed by the low-degree case. -/
theorem large_cover_size {n r k : ℕ}
    (hn : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) :
    r ^ 2 * (k - 1) ^ 2 * (r - 1) ≤ n - 1 := by
  calc
    r ^ 2 * (k - 1) ^ 2 * (r - 1) = r ^ 2 * (r - 1) * (k - 1) ^ 2 := by ring
    _ ≤ n - 1 := by omega

/-- The low-degree count is at most a single full star. -/
theorem low_degree_count_le_star {n r k : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hsize : r ^ 2 * (k - 1) ^ 2 * (r - 1) ≤ n - 1) :
    r ^ 2 * (k - 1) ^ 2 * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
  have hbin := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  have hn' : n - 2 + 1 = n - 1 := by omega
  have hr' : r - 2 + 1 = r - 1 := by omega
  rw [hn', hr'] at hbin
  apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
  calc
    r ^ 2 * (k - 1) ^ 2 * (n - 2).choose (r - 2) * (r - 1) =
        (r ^ 2 * (k - 1) ^ 2 * (r - 1)) * (n - 2).choose (r - 2) := by ring
    _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ hsize
    _ = (n - 1).choose (r - 1) * (r - 1) := hbin

/-- A single star lies below the (k-1)-point hitting-family count for k >= 2. -/
theorem single_star_le {n r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (n - 1).choose (r - 1) ≤ n.choose r - (n - k + 1).choose r := by
  have hmono : (n - k + 1).choose r ≤ (n - 1).choose r := Nat.choose_le_choose r (by omega)
  have hpascal := Nat.choose_eq_choose_pred_add (n := n) (k := r) (by omega) (by omega)
  omega

/-- Pascal's identity in the exact natural-subtraction form used by induction. -/
theorem star_recurrence {n r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose r - ((n - 1) - (k - 1) + 1).choose r) +
      (n - 1).choose (r - 1) = n.choose r - (n - k + 1).choose r := by
  have hindex : (n - 1) - (k - 1) + 1 = n - k + 1 := by omega
  rw [hindex]
  have hmono : (n - k + 1).choose r ≤ (n - 1).choose r := Nat.choose_le_choose r (by omega)
  have hpascal := Nat.choose_eq_choose_pred_add (n := n) (k := r) (by omega) (by omega)
  omega

/-- Sharp large-n upper bound, uniformly over all finite ground sets.
The induction keeps the ambient type fixed and deletes a point from `S`. -/
theorem large_n_upper_bound (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (S : Set α) (F : Set (Set α)) (hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ S.ncard)
    (hsub : ∀ e ∈ F, e ⊆ S) (hunif : ∀ e ∈ F, e.ncard = r)
    (hmatching : NoMatching F k) :
    F.ncard ≤ S.ncard.choose r - (S.ncard - k + 1).choose r := by
  classical
  induction k using Nat.strong_induction_on generalizing S F with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst k
      have hF : F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hmatching ⟨{e}, Set.singleton_subset_iff.mpr he, by simp, by simp⟩
      rw [hF, Set.ncard_empty]
      exact Nat.zero_le _
    have hk2 : 2 ≤ k := by omega
    obtain ⟨hnr, hnk⟩ := large_sizes hr hk2 hlarge
    by_cases hhigh : ∃ x ∈ S,
        r * (k - 1) * (S.ncard - 2).choose (r - 2) < {e ∈ F | x ∈ e}.ncard
    · obtain ⟨x, hx, hdeg⟩ := hhigh
      have hnom := delete_noMatching hk2 hunif hsub hmatching hx hdeg
      have hsize0 : r ^ 2 * (r - 1) * (k - 1 - 1) ^ 2 + 1 ≤ (S \ {x}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hx]
        exact large_delete_size hr hk2 hlarge
      have hsub0 : ∀ e ∈ {e ∈ F | x ∉ e}, e ⊆ S \ {x} := by
        intro e he z hz
        refine ⟨hsub e he.1 hz, ?_⟩
        intro hzX
        exact he.2 ((Set.mem_singleton_iff.mp hzX) ▸ hz)
      have hi := ih (k - 1) (by omega) (by omega) (S \ {x}) {e ∈ F | x ∉ e}
        hsize0 hsub0 (fun e he ↦ hunif e he.1) hnom
      rw [Set.ncard_sdiff_singleton_of_mem hx] at hi
      have hpartition : {e ∈ F | x ∉ e}.ncard + {e ∈ F | x ∈ e}.ncard = F.ncard := by
        have h := Set.ncard_sdiff_add_ncard_of_subset
          (s := {e ∈ F | x ∈ e}) (t := F) (fun _ he ↦ he.1)
        simpa only [Set.sdiff_sep_self] using h
      calc
        F.ncard = {e ∈ F | x ∉ e}.ncard + {e ∈ F | x ∈ e}.ncard := hpartition.symm
        _ ≤ ((S.ncard - 1).choose r - ((S.ncard - 1) - (k - 1) + 1).choose r) +
            (S.ncard - 1).choose (r - 1) := Nat.add_le_add hi (degree_le hunif hsub hx)
        _ = S.ncard.choose r - (S.ncard - k + 1).choose r :=
          star_recurrence (by omega) hk2 (by omega)
    · have hdeg : ∀ x ∈ S, {e ∈ F | x ∈ e}.ncard ≤
          r * (k - 1) * (S.ncard - 2).choose (r - 2) := by
        intro x hx
        exact le_of_not_gt (fun h ↦ hhigh ⟨x, hx, h⟩)
      obtain ⟨T, hTS, hTcard, hcover⟩ := exists_small_cover (by omega) hunif hsub hmatching
      calc
        F.ncard ≤ T.ncard * (r * (k - 1) * (S.ncard - 2).choose (r - 2)) :=
          card_le_cover_mul hcover (fun x hx ↦ hdeg x (hTS hx))
        _ ≤ (r * (k - 1)) * (r * (k - 1) * (S.ncard - 2).choose (r - 2)) :=
          Nat.mul_le_mul_right _ hTcard
        _ = r ^ 2 * (k - 1) ^ 2 * (S.ncard - 2).choose (r - 2) := by ring
        _ ≤ (S.ncard - 1).choose (r - 1) :=
          low_degree_count_le_star (by omega) (by omega) (large_cover_size hlarge)
        _ ≤ S.ncard.choose r - (S.ncard - k + 1).choose r :=
          single_star_le (by omega) hk2 (by omega)

/-- The sharp pointwise upper bound for hypergraphs on `Fin n`.
No assumption on `H.vertexSet` is required beyond the given ambient type. -/
theorem hypergraph_large_n_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) (H : Hypergraph (Fin n))
    (hunif : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have h := large_n_upper_bound r hr k (by omega) (Set.univ : Set (Fin n)) H.edgeSet
    (by simpa using hlarge) (fun e _ ↦ Set.subset_univ e) hunif hmatching
  simpa using h

end EMCLargeN
