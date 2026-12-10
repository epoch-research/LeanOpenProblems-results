import FormalConjecturesUtil

/-!
# Finite set model for the Erdős matching problem

This file develops elementary finite-model facts independently of `Submission.Spec`.
Families are sets of edges, as in the edge set of Mathlib's `Hypergraph`.
-/

namespace ErdosMatching

/-- Every edge of `F` has exactly `r` vertices. -/
def Uniform {α : Type*} (F : Set (Set α)) (r : ℕ) : Prop :=
  ∀ e ∈ F, e.ncard = r

/-- The family `F` contains no set of `k` pairwise disjoint edges. -/
def MatchingFree {α : Type*} (F : Set (Set α)) (k : ℕ) : Prop :=
  ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id

/-- Maximum size of a uniform, matching-free edge family on `Fin n`. -/
noncomputable def maximum (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : Set (Set (Fin n)),
    Uniform F r ∧ MatchingFree F k ∧ F.ncard = m}

/-- Realize an edge family as Mathlib's hypergraph on the full vertex set. -/
def hypergraphOfFamily {α : Type*} (F : Set (Set α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := F
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
theorem hypergraphOfFamily_vertexSet {α : Type*} (F : Set (Set α)) :
    (hypergraphOfFamily F).vertexSet = Set.univ := rfl

@[simp]
theorem hypergraphOfFamily_edgeSet {α : Type*} (F : Set (Set α)) :
    (hypergraphOfFamily F).edgeSet = F := rfl

/-- The set-family and actual hypergraph candidate descriptions agree. -/
theorem hypergraph_candidate_iff (n r k m : ℕ) :
    (∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      Uniform H.edgeSet r ∧ MatchingFree H.edgeSet k ∧ H.edgeSet.ncard = m) ↔
    (∃ F : Set (Set (Fin n)), Uniform F r ∧ MatchingFree F k ∧ F.ncard = m) := by
  constructor
  · rintro ⟨H, _, hU, hM, hm⟩
    exact ⟨H.edgeSet, hU, hM, hm⟩
  · rintro ⟨F, hU, hM, hm⟩
    exact ⟨hypergraphOfFamily F, rfl, hU, hM, hm⟩

/-- The complete `r`-uniform family on `Fin n`. -/
def completeFamily (n r : ℕ) : Set (Set (Fin n)) := {e | e.ncard = r}

@[simp]
theorem mem_completeFamily {n r : ℕ} {e : Set (Fin n)} :
    e ∈ completeFamily n r ↔ e.ncard = r := Iff.rfl

theorem completeFamily_uniform (n r : ℕ) : Uniform (completeFamily n r) r := by
  intro e he
  exact he

@[simp]
theorem completeFamily_ncard (n r : ℕ) :
    (completeFamily n r).ncard = n.choose r := by
  simpa [completeFamily] using
    (Set.ncard_powerset_ncard (s := (Set.univ : Set (Fin n))) Set.finite_univ r)

/-- A uniform family is contained in the complete uniform family. -/
theorem Uniform.subset_completeFamily {n r : ℕ} {F : Set (Set (Fin n))}
    (hF : Uniform F r) : F ⊆ completeFamily n r := hF

/-- The binomial bound on a uniform family over any finite vertex type. -/
theorem Uniform.ncard_le_choose_card {α : Type*} [Finite α]
    {F : Set (Set α)} {r : ℕ} (hF : Uniform F r) :
    F.ncard ≤ (Nat.card α).choose r := by
  have hsub : F ⊆ {e : Set α | e ⊆ Set.univ ∧ e.ncard = r} :=
    fun e he => ⟨Set.subset_univ _, hF e he⟩
  calc
    F.ncard ≤ {e : Set α | e ⊆ Set.univ ∧ e.ncard = r}.ncard :=
      Set.ncard_le_ncard hsub
    _ = (Nat.card α).choose r := by
      simpa using (Set.ncard_powerset_ncard (s := (Set.univ : Set α)) Set.finite_univ r)

/-- A uniform family on `n` vertices has at most `n.choose r` edges. -/
theorem Uniform.ncard_le_choose {n r : ℕ} {F : Set (Set (Fin n))}
    (hF : Uniform F r) : F.ncard ≤ n.choose r := by
  simpa using hF.ncard_le_choose_card

/-- Candidate edge counts for `maximum` are bounded above. -/
theorem candidates_bddAbove (n r k : ℕ) :
    BddAbove {m : ℕ | ∃ F : Set (Set (Fin n)),
      Uniform F r ∧ MatchingFree F k ∧ F.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨F, hU, _, rfl⟩
  exact hU.ncard_le_choose

@[simp]
theorem uniform_empty {α : Type*} (r : ℕ) : Uniform (∅ : Set (Set α)) r := by
  simp [Uniform]

/-- The empty family has no nonempty matching. -/
theorem matchingFree_empty {α : Type*} {k : ℕ} (hk : 0 < k) :
    MatchingFree (∅ : Set (Set α)) k := by
  rintro ⟨M, hM, hcard, _⟩
  have hM' : M = ∅ := Set.subset_empty_iff.mp hM
  have : k = 0 := by simpa [hM'] using hcard.symm
  exact (Nat.ne_of_gt hk) this

/-- There is always an admissible empty family when the forbidden matching size is positive. -/
theorem empty_admissible {α : Type*} (r : ℕ) {k : ℕ} (hk : 0 < k) :
    Uniform (∅ : Set (Set α)) r ∧ MatchingFree (∅ : Set (Set α)) k :=
  ⟨uniform_empty r, matchingFree_empty hk⟩

theorem candidates_nonempty (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    {m : ℕ | ∃ F : Set (Set (Fin n)),
      Uniform F r ∧ MatchingFree F k ∧ F.ncard = m}.Nonempty := by
  exact ⟨0, ∅, uniform_empty r, matchingFree_empty hk, Set.ncard_empty _⟩

/-- The supremum in `maximum` is attained when `k > 0`. -/
theorem maximum_attained (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ F : Set (Set (Fin n)),
      Uniform F r ∧ MatchingFree F k ∧ F.ncard = maximum n r k := by
  exact Nat.sSup_mem (candidates_nonempty n r hk) (candidates_bddAbove n r k)

/-- Every candidate count is at most the maximum. -/
theorem le_maximum {n r k m : ℕ}
    (hm : ∃ F : Set (Set (Fin n)), Uniform F r ∧ MatchingFree F k ∧ F.ncard = m) :
    m ≤ maximum n r k :=
  le_csSup (candidates_bddAbove n r k) hm

/-- The size of an admissible family is at most the maximum. -/
theorem ncard_le_maximum {n r k : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (hM : MatchingFree F k) : F.ncard ≤ maximum n r k :=
  le_maximum ⟨F, hU, hM, rfl⟩

/-- Any universal family upper bound is an upper bound for `maximum`.
No positivity assumption is needed for this implication. -/
theorem maximum_le {n r k b : ℕ}
    (h : ∀ F : Set (Set (Fin n)), Uniform F r → MatchingFree F k → F.ncard ≤ b) :
    maximum n r k ≤ b := by
  apply csSup_le'
  rintro m ⟨F, hU, hM, rfl⟩
  exact h F hU hM

theorem maximum_le_iff {n r k b : ℕ} :
    maximum n r k ≤ b ↔
      ∀ F : Set (Set (Fin n)), Uniform F r → MatchingFree F k → F.ncard ≤ b := by
  constructor
  · intro h F hU hM
    exact (ncard_le_maximum hU hM).trans h
  · exact maximum_le

/-- The maximum cannot exceed the size of the complete uniform family. -/
theorem maximum_le_choose (n r k : ℕ) : maximum n r k ≤ n.choose r :=
  maximum_le fun _ hU _ => hU.ncard_le_choose

@[simp]
theorem matchingFree_one_iff {α : Type*} (F : Set (Set α)) :
    MatchingFree F 1 ↔ F = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact h ⟨{e}, Set.singleton_subset_iff.mpr he,
      Set.ncard_singleton e, Set.pairwiseDisjoint_singleton e id⟩
  · rintro rfl
    exact matchingFree_empty Nat.zero_lt_one

/-- Forbidding a single edge forces the maximum to be zero. -/
@[simp]
theorem maximum_one (n r : ℕ) : maximum n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply maximum_le
  intro F _ hM
  simp [(matchingFree_one_iff F).mp hM]

/-- The union of pairwise disjoint `r`-element edges has `r` times as many vertices as edges. -/
theorem Uniform.ncard_sUnion {α : Type*} [Finite α] {M : Set (Set α)} {r : ℕ}
    (hU : Uniform M r) (hD : M.PairwiseDisjoint id) :
    (⋃₀ M).ncard = r * M.ncard := by
  classical
  rw [Set.sUnion_eq_biUnion]
  calc
    (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
      M.toFinite.ncard_biUnion (fun e _ => e.toFinite) hD
    _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl hU
    _ = r * M.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ M.toFinite,
        Set.ncard_eq_toFinset_card M M.toFinite]
      simp [Nat.mul_comm]

/-- A disjoint uniform family cannot use more vertices than the ambient finite type has. -/
theorem Uniform.mul_ncard_le_card {α : Type*} [Finite α] {M : Set (Set α)} {r : ℕ}
    (hU : Uniform M r) (hD : M.PairwiseDisjoint id) :
    r * M.ncard ≤ Nat.card α := by
  rw [← hU.ncard_sUnion hD]
  exact Set.ncard_le_card _

/-- Any `k` pairwise disjoint edges of an `r`-uniform family on `Fin n` use `r * k` vertices. -/
theorem matching_vertex_count {n r k : ℕ} {F M : Set (Set (Fin n))}
    (hU : Uniform F r) (hMF : M ⊆ F) (hMk : M.ncard = k)
    (hD : M.PairwiseDisjoint id) : r * k ≤ n := by
  have hUM : Uniform M r := fun e he => hU e (hMF he)
  simpa [hMk] using hUM.mul_ncard_le_card hD

/-- Below the vertex threshold, every uniform family is matching-free. -/
theorem Uniform.matchingFree_of_lt_mul {n r k : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (hn : n < r * k) : MatchingFree F k := by
  rintro ⟨M, hMF, hMk, hD⟩
  exact (Nat.not_le_of_lt hn) (matching_vertex_count hU hMF hMk hD)

/-- In particular, the complete uniform family is admissible below the vertex threshold. -/
theorem completeFamily_matchingFree_of_lt_mul {n r k : ℕ} (hn : n < r * k) :
    MatchingFree (completeFamily n r) k :=
  (completeFamily_uniform n r).matchingFree_of_lt_mul hn

/-- Below `r * k` vertices, the complete uniform family achieves the maximum.
The inequality already implies `k > 0`, so no separate positivity hypothesis is needed. -/
theorem maximum_eq_choose_of_lt_mul {n r k : ℕ} (hn : n < r * k) :
    maximum n r k = n.choose r := by
  apply le_antisymm (maximum_le_choose n r k)
  have h := ncard_le_maximum (completeFamily_uniform n r)
    (completeFamily_matchingFree_of_lt_mul hn)
  simpa only [completeFamily_ncard] using h

end ErdosMatching
