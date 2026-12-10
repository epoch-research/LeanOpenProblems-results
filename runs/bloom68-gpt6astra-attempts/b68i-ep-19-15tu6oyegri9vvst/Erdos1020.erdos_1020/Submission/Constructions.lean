import FormalConjecturesUtil

/-!
# Explicit lower constructions for the Erdős matching problem

This file is independent of `Submission.Spec`. It constructs the two standard
uniform families with no matching of a prescribed size and counts their edges.
It proves lower constructions only, not the Erdős matching conjecture.
-/

namespace ErdosMatching.Constructions

/-- The first `m` vertices of `Fin n`. -/
def initialSegment (n m : ℕ) : Set (Fin n) := {x | x.val < m}

@[simp]
theorem mem_initialSegment {n m : ℕ} {x : Fin n} :
    x ∈ initialSegment n m ↔ x.val < m := Iff.rfl

/-- An initial segment has the expected size when it fits in the ambient set. -/
theorem initialSegment_ncard {n m : ℕ} (hm : m ≤ n) :
    (initialSegment n m).ncard = m := by
  rw [initialSegment, ← Fin.range_castLE hm,
    Set.ncard_range_of_injective (Fin.castLE_injective hm), Nat.card_fin]

/-- All `r`-element subsets of a fixed vertex set. -/
def uniformSubsets {α : Type*} (s : Set α) (r : ℕ) : Set (Set α) :=
  {e | e ⊆ s ∧ e.ncard = r}

@[simp]
theorem mem_uniformSubsets {α : Type*} {s e : Set α} {r : ℕ} :
    e ∈ uniformSubsets s r ↔ e ⊆ s ∧ e.ncard = r := Iff.rfl

/-- The number of `r`-element subsets of a finite vertex set. -/
theorem uniformSubsets_ncard {α : Type*} (s : Set α) (r : ℕ) (hs : s.Finite) :
    (uniformSubsets s r).ncard = s.ncard.choose r :=
  Set.ncard_powerset_ncard hs r

/-- Disjoint uniform edges contained in `s` require `r` vertices per edge. -/
theorem uniformSubsets_matchingFree_of_lt {α : Type*} [Finite α]
    {s : Set α} {r k : ℕ} (hs : s.ncard < r * k) :
    ¬ ∃ M ⊆ uniformSubsets s r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  classical
  rintro ⟨M, hM, hMk, hD⟩
  have hcount : (⋃₀ M).ncard = r * k := by
    rw [Set.sUnion_eq_biUnion]
    calc
      (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
        M.toFinite.ncard_biUnion (fun e _ => e.toFinite) hD
      _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl (fun e he => (hM he).2)
      _ = r * M.ncard := by
        rw [finsum_mem_eq_finite_toFinset_sum _ M.toFinite,
          Set.ncard_eq_toFinset_card M M.toFinite]
        simp [Nat.mul_comm]
      _ = r * k := by rw [hMk]
  have hsub : ⋃₀ M ⊆ s := Set.sUnion_subset (fun e he => (hM he).1)
  have hle : r * k ≤ s.ncard := by
    rw [← hcount]
    exact Set.ncard_le_ncard hsub
  exact (Nat.not_le_of_lt hs) hle

/-- The complete `r`-uniform family on the first `r * k - 1` vertices. -/
def cliqueFamily (n r k : ℕ) : Set (Set (Fin n)) :=
  uniformSubsets (initialSegment n (r * k - 1)) r

theorem cliqueFamily_uniform (n r k : ℕ) :
    ∀ e ∈ cliqueFamily n r k, e.ncard = r := by
  intro e he
  exact he.2

/-- The clique construction has the first candidate edge count. -/
theorem cliqueFamily_ncard {n r k : ℕ} (hn : r * k - 1 ≤ n) :
    (cliqueFamily n r k).ncard = (r * k - 1).choose r := by
  rw [cliqueFamily, uniformSubsets_ncard _ _ (Set.toFinite _), initialSegment_ncard hn]

/-- The clique construction cannot contain `k` disjoint edges. -/
theorem cliqueFamily_matchingFree {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    ¬ ∃ M ⊆ cliqueFamily n r k, M.ncard = k ∧ M.PairwiseDisjoint id := by
  apply uniformSubsets_matchingFree_of_lt
  rw [initialSegment_ncard hn]
  exact Nat.sub_lt (Nat.mul_pos hr hk) Nat.zero_lt_one

/-- The first explicit lower construction, with the raw set-family predicates. -/
theorem exists_clique_construction {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    ∃ F : Set (Set (Fin n)),
      (∀ e ∈ F, e.ncard = r) ∧
      (¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      F.ncard = (r * k - 1).choose r := by
  exact ⟨cliqueFamily n r k, cliqueFamily_uniform n r k,
    cliqueFamily_matchingFree (by omega) hk hn, cliqueFamily_ncard hn⟩

/-- All `r`-element sets meeting a fixed set of vertices. -/
def meetingFamily {α : Type*} (s : Set α) (r : ℕ) : Set (Set α) :=
  {e | e.ncard = r ∧ (e ∩ s).Nonempty}

@[simp]
theorem mem_meetingFamily {α : Type*} {s e : Set α} {r : ℕ} :
    e ∈ meetingFamily s r ↔ e.ncard = r ∧ (e ∩ s).Nonempty := Iff.rfl

/-- The sets meeting `s` are all uniform sets except those contained in its complement. -/
theorem meetingFamily_eq_sdiff {α : Type*} (s : Set α) (r : ℕ) :
    meetingFamily s r = uniformSubsets Set.univ r \ uniformSubsets sᶜ r := by
  classical
  ext e
  constructor
  · rintro ⟨hr, x, hxe, hxs⟩
    refine ⟨⟨Set.subset_univ _, hr⟩, ?_⟩
    rintro ⟨hsub, _⟩
    exact hsub hxe hxs
  · rintro ⟨⟨_, hr⟩, hnot⟩
    refine ⟨hr, ?_⟩
    by_contra hne
    apply hnot
    refine ⟨?_, hr⟩
    intro x hxe hxs
    exact hne ⟨x, hxe, hxs⟩

/-- The exact complement count for the family of uniform sets meeting `s`. -/
theorem meetingFamily_ncard {α : Type*} [Finite α] (s : Set α) (r : ℕ) :
    (meetingFamily s r).ncard =
      (Nat.card α).choose r - (Nat.card α - s.ncard).choose r := by
  rw [meetingFamily_eq_sdiff]
  have hsub : uniformSubsets sᶜ r ⊆ uniformSubsets Set.univ r :=
    fun e he => ⟨Set.subset_univ _, he.2⟩
  rw [Set.ncard_sdiff hsub,
    uniformSubsets_ncard _ _ (Set.toFinite _),
    uniformSubsets_ncard _ _ (Set.toFinite _), Set.ncard_univ, Set.ncard_compl]

/-- A disjoint family whose every member meets `s` has at most `s.ncard` members.

Choose one point in each nonempty intersection with `s`. Disjointness makes
these representatives distinct, giving the finite pigeonhole bound.
-/
theorem disjoint_meeting_ncard_le {α : Type*} [Finite α]
    {M : Set (Set α)} {s : Set α}
    (hmeet : ∀ e ∈ M, (e ∩ s).Nonempty) (hD : M.PairwiseDisjoint id) :
    M.ncard ≤ s.ncard := by
  classical
  let f : M → s := fun e =>
    ⟨(hmeet e e.property).choose, (hmeet e e.property).choose_spec.2⟩
  have hfmem (e : M) : (f e : α) ∈ (e : Set α) :=
    (hmeet e e.property).choose_spec.1
  have hf : Function.Injective f := by
    intro e e' heq
    apply Subtype.ext
    by_contra hne
    have hd : Disjoint (e : Set α) (e' : Set α) := hD e.property e'.property hne
    have hx : (f e : α) ∈ (e' : Set α) := by
      rw [heq]
      exact hfmem e'
    exact Set.disjoint_left.mp hd (hfmem e) hx
  simpa using Nat.card_le_card_of_injective f hf

/-- A fixed vertex cover with fewer than `k` vertices forbids a `k`-matching. -/
theorem meetingFamily_matchingFree_of_lt {α : Type*} [Finite α]
    {s : Set α} {r k : ℕ} (hs : s.ncard < k) :
    ¬ ∃ M ⊆ meetingFamily s r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hMk, hD⟩
  have hle := disjoint_meeting_ncard_le (fun e he => (hM he).2) hD
  rw [hMk] at hle
  exact (Nat.not_le_of_lt hs) hle

/-- The `r`-uniform family meeting the first `k - 1` vertices. -/
def coverFamily (n r k : ℕ) : Set (Set (Fin n)) :=
  meetingFamily (initialSegment n (k - 1)) r

theorem coverFamily_uniform (n r k : ℕ) :
    ∀ e ∈ coverFamily n r k, e.ncard = r := by
  intro e he
  exact he.1

/-- The fixed-cover construction has the second candidate edge count. -/
theorem coverFamily_ncard {n r k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (coverFamily n r k).ncard = n.choose r - (n - k + 1).choose r := by
  have hseg : k - 1 ≤ n := (Nat.sub_le _ _).trans hn
  rw [coverFamily, meetingFamily_ncard, Nat.card_fin, initialSegment_ncard hseg]
  have hdiff : n - (k - 1) = n - k + 1 := by omega
  rw [hdiff]

/-- The fixed-cover construction cannot contain `k` disjoint edges. -/
theorem coverFamily_matchingFree {n r k : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    ¬ ∃ M ⊆ coverFamily n r k, M.ncard = k ∧ M.PairwiseDisjoint id := by
  apply meetingFamily_matchingFree_of_lt
  rw [initialSegment_ncard hn]
  exact Nat.sub_lt hk Nat.zero_lt_one

/-- The second explicit lower construction, with the raw set-family predicates. -/
theorem exists_cover_construction {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    ∃ F : Set (Set (Fin n)),
      (∀ e ∈ F, e.ncard = r) ∧
      (¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      F.ncard = n.choose r - (n - k + 1).choose r := by
  have hthree : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
  have hkn : k ≤ n := by omega
  exact ⟨coverFamily n r k, coverFamily_uniform n r k,
    coverFamily_matchingFree hk (by omega), coverFamily_ncard hk hkn⟩

end ErdosMatching.Constructions
