import FormalConjecturesUtil

/-!
# Finite groundwork for the hypergraph matching problem

This file is independent of `Submission.Spec`.  The definitions `admissibleCardinals` and
`maxCards` unfold to the candidate set and supremum used there.  We prove elementary finite
bounds, attainment, boundary cases, and the two standard construction lower bounds.  We do
not prove the general Erdős matching conjecture upper bound.
-/

namespace Erdos1020

section FiniteFamilies

variable {α : Type*}

/-- A uniform family supported on a finite set has at most the corresponding binomial
number of edges.  The ambient type need not be finite. -/
theorem uniformFamily_ncard_le_choose {V : Set α} {E : Set (Set α)} {r : ℕ}
    (hV : V.Finite) (hsub : ∀ e ∈ E, e ⊆ V) (hu : ∀ e ∈ E, e.ncard = r) :
    E.ncard ≤ V.ncard.choose r := by
  have hfin : {e ⊆ V | e.ncard = r}.Finite :=
    hV.powerset.subset (fun _ he ↦ he.1)
  calc
    E.ncard ≤ {e ⊆ V | e.ncard = r}.ncard :=
      Set.ncard_le_ncard (fun e he ↦ ⟨hsub e he, hu e he⟩) hfin
    _ = V.ncard.choose r := Set.ncard_powerset_ncard hV r

/-- Finitely many vertices imply finitely many edges, even in an infinite ambient type. -/
theorem hypergraph_edgeSet_finite (H : Hypergraph α) (hV : H.vertexSet.Finite) :
    H.edgeSet.Finite :=
  hV.powerset.subset H.edgeSet_subset_powerset_vertexSet

/-- The uniform edge bound for a hypergraph with a finite vertex set. -/
theorem hypergraph_ncard_le_choose (H : Hypergraph α) {r : ℕ}
    (hV : H.vertexSet.Finite) (hu : ∀ e ∈ H.edgeSet, e.ncard = r) :
    H.edgeSet.ncard ≤ H.vertexSet.ncard.choose r :=
  uniformFamily_ncard_le_choose hV (fun _ he ↦ he.subset_vertexSet) hu

/-- The union of a disjoint uniform family contains exactly `r` vertices per edge. -/
theorem matching_union_ncard {V : Set α} {M : Set (Set α)} {r : ℕ}
    (hV : V.Finite) (hsub : ∀ e ∈ M, e ⊆ V) (hu : ∀ e ∈ M, e.ncard = r)
    (hd : M.PairwiseDisjoint id) :
    (⋃ e ∈ M, e).ncard = r * M.ncard := by
  classical
  have hM : M.Finite := hV.powerset.subset hsub
  calc
    (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
      hM.ncard_biUnion (fun e he ↦ hV.subset (hsub e he)) hd
    _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl hu
    _ = r * M.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hM]
      simp [Set.ncard_eq_toFinset_card M hM, Nat.mul_comm]

/-- Capacity bound for a disjoint `r`-uniform family on a finite support. -/
theorem matching_capacity {V : Set α} {M : Set (Set α)} {r : ℕ}
    (hV : V.Finite) (hsub : ∀ e ∈ M, e ⊆ V) (hu : ∀ e ∈ M, e.ncard = r)
    (hd : M.PairwiseDisjoint id) : r * M.ncard ≤ V.ncard := by
  rw [← matching_union_ncard hV hsub hu hd]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset hsub) hV

/-- A matching of `k` edges in a finite `r`-uniform hypergraph uses `r * k` vertices. -/
theorem hypergraph_matching_capacity (H : Hypergraph α) {r k : ℕ}
    (hV : H.vertexSet.Finite) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    {M : Set (Set α)} (hM : M ⊆ H.edgeSet) (hcard : M.ncard = k)
    (hd : M.PairwiseDisjoint id) : r * k ≤ H.vertexSet.ncard := by
  rw [← hcard]
  exact matching_capacity hV (fun _ he ↦ (hM he).subset_vertexSet)
    (fun e he ↦ hu e (hM he)) hd

/-- In particular, every uniform hypergraph on `Fin n` has at most `n.choose r` edges. -/
theorem fin_hypergraph_ncard_le_choose {n r : ℕ} (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  simpa using uniformFamily_ncard_le_choose (V := (Set.univ : Set (Fin n)))
    Set.finite_univ (fun _ _ ↦ Set.subset_univ _) hu

/-- A matching of size `k` in an `r`-uniform family on `Fin n` requires `r * k ≤ n`. -/
theorem fin_matching_capacity {n r k : ℕ} {E M : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r) (hM : M ⊆ E) (hcard : M.ncard = k)
    (hd : M.PairwiseDisjoint id) : r * k ≤ n := by
  simpa [hcard] using matching_capacity (V := (Set.univ : Set (Fin n)))
    Set.finite_univ (fun _ _ ↦ Set.subset_univ _) (fun e he ↦ hu e (hM he)) hd

/-- Disjoint edges meeting a finite cover require distinct vertices of that cover.
No uniformity or finiteness assumption on the ambient type is necessary. -/
theorem matching_cover_capacity {S : Set α} {M : Set (Set α)} (hS : S.Finite)
    (hhit : ∀ e ∈ M, (e ∩ S).Nonempty) (hd : M.PairwiseDisjoint id) :
    M.ncard ≤ S.ncard := by
  classical
  have := hS.to_subtype
  have h : ∀ e : M, ∃ x : S, x.val ∈ e.val := by
    intro e
    obtain ⟨x, hxe, hxS⟩ := hhit e.val e.property
    exact ⟨⟨x, hxS⟩, hxe⟩
  choose f hf using h
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    apply Subtype.ext
    by_contra hne
    have hdisj := hd e₁.property e₂.property hne
    exact Set.disjoint_left.mp hdisj (hf e₁) (by simpa [heq] using hf e₂)
  exact Nat.card_le_card_of_injective f hfinj

end FiniteFamilies

/-- Exactly the candidate set in the definition of the extremal function in `Spec`.
No copy of that function or import of `Spec` is needed. -/
def admissibleCardinals (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- The supremum of the admissible cardinalities; definitionally the extremal function
when its definition in `Spec` is unfolded. -/
noncomputable def maxCards (n r k : ℕ) : ℕ := sSup (admissibleCardinals n r k)

/-- Every candidate satisfies the elementary uniform edge bound. -/
theorem admissibleCardinals_le_choose {n r k m : ℕ}
    (hm : m ∈ admissibleCardinals n r k) : m ≤ n.choose r := by
  obtain ⟨H, _, hu, _, rfl⟩ := hm
  exact fin_hypergraph_ncard_le_choose H hu

/-- The candidate set is bounded, for all parameters (including `k = 0`). -/
theorem admissibleCardinals_bddAbove (n r k : ℕ) :
    BddAbove (admissibleCardinals n r k) :=
  ⟨n.choose r, fun _ hm ↦ admissibleCardinals_le_choose hm⟩

/-- The candidate set is finite. -/
theorem admissibleCardinals_finite (n r k : ℕ) :
    (admissibleCardinals n r k).Finite :=
  (Set.finite_Iic (n.choose r)).subset (fun _ hm ↦ admissibleCardinals_le_choose hm)

/-- For positive forbidden matching size, the edgeless hypergraph supplies a candidate. -/
theorem zero_mem_admissibleCardinals (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    0 ∈ admissibleCardinals n r k := by
  refine ⟨Hypergraph.trivialOn Set.univ, rfl, ?_, ?_, Set.ncard_empty _⟩
  · simp [Hypergraph.trivialOn]
  · rintro ⟨M, hM, hcard, _⟩
    have hM0 : M = ∅ := Set.subset_empty_iff.mp hM
    simp [hM0] at hcard
    omega

/-- Thus the supremum is over a nonempty bounded set whenever `k > 0`. -/
theorem admissibleCardinals_nonempty (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    (admissibleCardinals n r k).Nonempty :=
  ⟨0, zero_mem_admissibleCardinals n r hk⟩

/-- The elementary bound also holds for the extremal value. -/
theorem maxCards_le_choose (n r k : ℕ) : maxCards n r k ≤ n.choose r :=
  csSup_le' (fun _ hm ↦ admissibleCardinals_le_choose hm)

/-- Any admissible cardinality is bounded by the extremal value. -/
theorem le_maxCards_of_mem {n r k m : ℕ} (hm : m ∈ admissibleCardinals n r k) :
    m ≤ maxCards n r k :=
  le_csSup (admissibleCardinals_bddAbove n r k) hm

/-- The maximum is attained, not merely a formal supremum. -/
theorem maxCards_mem_admissibleCardinals (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    maxCards n r k ∈ admissibleCardinals n r k :=
  Nat.sSup_mem (admissibleCardinals_nonempty n r hk) (admissibleCardinals_bddAbove n r k)

/-- An extremal hypergraph exists for positive `k`. -/
theorem exists_maximizer (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = maxCards n r k :=
  maxCards_mem_admissibleCardinals n r hk

/-- Forbidding even a singleton matching forces the edge family to be empty. -/
theorem edgeSet_eq_empty_of_no_one_matching {α : Type*} (H : Hypergraph α)
    (h : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 1 ∧ M.PairwiseDisjoint id) : H.edgeSet = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact h ⟨{e}, Set.singleton_subset_iff.mpr he, Set.ncard_singleton e,
    Set.pairwiseDisjoint_singleton e id⟩

/-- Boundary case: forbidding a single edge leaves zero edges, for every `n` and `r`. -/
@[simp] theorem maxCards_one (n r : ℕ) : maxCards n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro m ⟨H, _, _, hM, rfl⟩
  simp [edgeSet_eq_empty_of_no_one_matching H hM]

/-- All `r`-subsets of `A`, with the whole ambient type as vertex set.  Vertices outside
`A` are retained as isolated vertices. -/
def cliqueHypergraph {α : Type*} (A : Set α) (r : ℕ) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := {e ⊆ A | e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Exact edge count of a finite complete uniform construction. -/
theorem cliqueHypergraph_ncard {α : Type*} {A : Set α} (hA : A.Finite) (r : ℕ) :
    (cliqueHypergraph A r).edgeSet.ncard = A.ncard.choose r :=
  Set.ncard_powerset_ncard hA r

/-- Below matching capacity, the complete uniform hypergraph is admissible. -/
theorem choose_mem_admissibleCardinals_of_lt {n r k : ℕ} (hn : n < r * k) :
    n.choose r ∈ admissibleCardinals n r k := by
  refine ⟨cliqueHypergraph (Set.univ : Set (Fin n)) r, rfl, ?_, ?_, ?_⟩
  · exact fun _ he ↦ he.2
  · rintro ⟨M, hM, hcard, hd⟩
    exact (Nat.not_le_of_lt hn) (fin_matching_capacity (fun _ he ↦ he.2) hM hcard hd)
  · simpa using cliqueHypergraph_ncard (Set.finite_univ : (Set.univ : Set (Fin n)).Finite) r

/-- Boundary range: if `n < r * k`, no matching of the forbidden size fits, so all
`r`-subsets may be used. -/
theorem maxCards_eq_choose_of_lt {n r k : ℕ} (hn : n < r * k) :
    maxCards n r k = n.choose r :=
  le_antisymm (maxCards_le_choose n r k)
    (le_maxCards_of_mem (choose_mem_admissibleCardinals_of_lt hn))

/-- Complete uniform hypergraphs on any `a < r * k` vertices give admissible
cardinalities, provided those vertices fit in `Fin n`. -/
theorem clique_card_mem_admissibleCardinals {n r k a : ℕ} (ha : a ≤ n)
    (hcap : a < r * k) : a.choose r ∈ admissibleCardinals n r k := by
  obtain ⟨A, _, hAcard⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using ha)
  refine ⟨cliqueHypergraph A r, rfl, (fun _ he ↦ he.2), ?_, ?_⟩
  · rintro ⟨M, hM, hcard, hd⟩
    have hle := matching_capacity (Set.toFinite A)
      (fun e he ↦ (hM he).1) (fun e he ↦ (hM he).2) hd
    rw [hcard, hAcard] at hle
    exact (Nat.not_le_of_lt hcap) hle
  · rw [cliqueHypergraph_ncard (Set.toFinite A), hAcard]

/-- The complete-family term in the standard lower bound. -/
theorem clique_lowerBound {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ maxCards n r k := by
  apply le_maxCards_of_mem
  apply clique_card_mem_admissibleCardinals hrk
  have hpos := Nat.mul_pos hr hk
  omega

/-- All uniform edges meeting a fixed cover `S`, with all ambient vertices retained. -/
def coverHypergraph {α : Type*} (S : Set α) (r : ℕ) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ S).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Count the cover construction by subtracting the uniform edges in the complement. -/
theorem coverHypergraph_ncard {α : Type*} [Finite α] (S : Set α) (r : ℕ) :
    (coverHypergraph S r).edgeSet.ncard =
      (Nat.card α).choose r - (Nat.card α - S.ncard).choose r := by
  have hdiff : (coverHypergraph S r).edgeSet =
      {e ⊆ (Set.univ : Set α) | e.ncard = r} \ {e ⊆ Sᶜ | e.ncard = r} := by
    ext e
    simp only [coverHypergraph, Set.mem_ofPred_eq, Set.mem_sdiff, Set.subset_univ, true_and]
    constructor
    · rintro ⟨he, hhit⟩
      refine ⟨he, ?_⟩
      rintro ⟨hsub, _⟩
      obtain ⟨x, hxe, hxS⟩ := hhit
      exact hsub hxe hxS
    · rintro ⟨he, hn⟩
      refine ⟨he, ?_⟩
      by_contra hhit
      apply hn
      refine ⟨?_, he⟩
      intro x hxe hxS
      exact hhit ⟨x, hxe, hxS⟩
  have hsub : {e ⊆ Sᶜ | e.ncard = r} ⊆
      {e ⊆ (Set.univ : Set α) | e.ncard = r} :=
    fun e he ↦ ⟨Set.subset_univ e, he.2⟩
  rw [hdiff, Set.ncard_sdiff hsub, Set.ncard_powerset_ncard Set.finite_univ,
    Set.ncard_powerset_ncard (Set.toFinite Sᶜ)]
  rw [Set.ncard_univ, Set.ncard_compl S]

/-- Any cover with fewer than `k` vertices gives an admissible construction. -/
theorem cover_card_mem_admissibleCardinals {n r k s : ℕ} (hs : s ≤ n)
    (hsk : s < k) : n.choose r - (n - s).choose r ∈ admissibleCardinals n r k := by
  obtain ⟨S, _, hScard⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hs)
  refine ⟨coverHypergraph S r, rfl, (fun _ he ↦ he.1), ?_, ?_⟩
  · rintro ⟨M, hM, hcard, hd⟩
    have hle := matching_cover_capacity (Set.toFinite S) (fun e he ↦ (hM he).2) hd
    rw [hcard, hScard] at hle
    exact (Nat.not_le_of_lt hsk) hle
  · simpa [hScard] using coverHypergraph_ncard S r

/-- The cover-family term in the standard lower bound. -/
theorem cover_lowerBound {n r k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ maxCards n r k := by
  have hcard := cover_card_mem_admissibleCardinals (r := r) (k := k)
    (s := k - 1) (by omega : k - 1 ≤ n) (by omega : k - 1 < k)
  have harith : n - (k - 1) = n - k + 1 := by omega
  rw [harith] at hcard
  exact le_maxCards_of_mem hcard

/-- Both standard constructions give the claimed lower bound.  The support hypothesis
is the weaker `r * k - 1 ≤ n`, so this also covers the boundary in `Spec`. -/
theorem maxCards_lowerBound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ maxCards n r k := by
  have hmul : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
  have hkn : k ≤ n := by omega
  exact max_le (clique_lowerBound (by omega) hk hrk) (cover_lowerBound hk hkn)

/-- The formula specializes correctly at `k = 1`, without a restriction on `n`. -/
theorem maxCards_one_eq_formula (n r : ℕ) (hr : 0 < r) :
    maxCards n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  rw [maxCards_one, Nat.choose_eq_zero_of_lt (by omega : r * 1 - 1 < r), Nat.zero_max]
  symm
  exact Nat.sub_eq_zero_of_le (Nat.choose_le_choose r (by omega))

/-- In the range of the formula, the no-capacity boundary is exactly `n = r*k - 1`;
there the elementary complete-family bound already proves equality. -/
theorem maxCards_eq_formula_of_lt {n r k : ℕ} (hrk : r * k - 1 ≤ n)
    (hn : n < r * k) :
    maxCards n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have heq : n = r * k - 1 := by omega
  rw [maxCards_eq_choose_of_lt hn, ← heq]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/-- Bounding the supremum is equivalent to bounding every admissible hypergraph.
This is a general supremum principle, not an additional extremal assumption. -/
theorem maxCards_le_iff {n r k b : ℕ} :
    maxCards n r k ≤ b ↔
      ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ b := by
  constructor
  · intro h H hV hu hM
    exact (le_maxCards_of_mem ⟨H, hV, hu, hM, rfl⟩).trans h
  · intro h
    apply csSup_le'
    rintro m ⟨H, hV, hu, hM, rfl⟩
    exact h H hV hu hM

/-- The same upper-bound principle phrased for raw edge families on `Fin n`. -/
theorem maxCards_le_iff_family {n r k b : ℕ} :
    maxCards n r k ≤ b ↔
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
        (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b := by
  constructor
  · intro h E hu hM
    let H : Hypergraph (Fin n) := ⟨Set.univ, E, fun _ _ ↦ Set.subset_univ _⟩
    exact maxCards_le_iff.mp h H rfl hu hM
  · intro h
    exact maxCards_le_iff.mpr (fun H _ hu hM ↦ h H.edgeSet hu hM)

/-- Since the lower bound is proved, the proposed equality is equivalent to the
universal admissible-hypergraph upper bound.  The right-hand side is not proved here. -/
theorem maxCards_eq_formula_iff {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    maxCards n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) ↔
      ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r) := by
  constructor
  · intro h
    exact maxCards_le_iff.mp h.le
  · intro h
    exact le_antisymm (maxCards_le_iff.mpr h) (maxCards_lowerBound hr hk hrk)

/-- Family version of the reduction: the missing ingredient is precisely the universal
matching-free uniform-family upper bound, not the finite supremum or the constructions. -/
theorem maxCards_eq_formula_iff_family {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    maxCards n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) ↔
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
        (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
        E.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r) := by
  constructor
  · intro h
    exact maxCards_le_iff_family.mp h.le
  · intro h
    exact le_antisymm (maxCards_le_iff_family.mpr h) (maxCards_lowerBound hr hk hrk)

end Erdos1020
