import FormalConjecturesUtil

/-!
# Elementary infrastructure for the extremal matching count

This file is independent of `Submission.Spec`. It develops the finite extremal
problem, its two standard constructions, and the complete-hypergraph range.
All cardinalities and matching conditions use sets, exactly as in the problem.
-/

namespace EMCInfrastructure

open Set

/-- The feasible edge counts, with the vertex set, uniformity, and matching
conditions written explicitly. -/
def feasibleCounts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- The exact supremum definition of the extremal matching count. -/
noncomputable def extremalCount (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

theorem extremalCount_eq_sSup (n r k : ℕ) :
    extremalCount n r k = sSup (feasibleCounts n r k) := rfl

/-- Sets contained in `S` with `ncard = r`; for finite `S`, these are its `r`-element subsets. -/
def uniformFamily {α : Type*} (S : Set α) (r : ℕ) : Set (Set α) :=
  {e ⊆ S | e.ncard = r}

@[simp] theorem mem_uniformFamily {α : Type*} {S e : Set α} {r : ℕ} :
    e ∈ uniformFamily S r ↔ e ⊆ S ∧ e.ncard = r := Iff.rfl

theorem uniformFamily_finite {α : Type*} {S : Set α} (hS : S.Finite) (r : ℕ) :
    (uniformFamily S r).Finite :=
  hS.powerset.subset (fun _ he => he.1)

@[simp] theorem ncard_uniformFamily {α : Type*} {S : Set α} (hS : S.Finite) (r : ℕ) :
    (uniformFamily S r).ncard = S.ncard.choose r :=
  Set.ncard_powerset_ncard hS r

/-- Regard an edge family as a hypergraph with all ambient vertices present. -/
def onUniv {α : Type*} (E : Set (Set α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := E
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp] theorem onUniv_vertexSet {α : Type*} (E : Set (Set α)) :
    (onUniv E).vertexSet = Set.univ := rfl

@[simp] theorem onUniv_edgeSet {α : Type*} (E : Set (Set α)) :
    (onUniv E).edgeSet = E := rfl

/-- Uniform edge families cannot have more edges than the complete family. -/
theorem uniform_ncard_le_choose {α : Type*} {S : Set α} (hS : S.Finite)
    {E : Set (Set α)} {r : ℕ} (hsub : ∀ e ∈ E, e ⊆ S)
    (hu : ∀ e ∈ E, e.ncard = r) : E.ncard ≤ S.ncard.choose r := by
  rw [← ncard_uniformFamily hS r]
  exact Set.ncard_le_ncard (fun e he => ⟨hsub e he, hu e he⟩)
    (uniformFamily_finite hS r)

theorem edgeCount_le_choose {n r : ℕ} (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  simpa using uniform_ncard_le_choose (S := (Set.univ : Set (Fin n)))
    Set.finite_univ (fun e _ => Set.subset_univ e) hu

theorem feasibleCounts_le_choose {n r k m : ℕ} (hm : m ∈ feasibleCounts n r k) :
    m ≤ n.choose r := by
  obtain ⟨H, _, hu, _, rfl⟩ := hm
  exact edgeCount_le_choose H hu

theorem feasibleCounts_bddAbove (n r k : ℕ) : BddAbove (feasibleCounts n r k) :=
  ⟨n.choose r, fun _ hm => feasibleCounts_le_choose hm⟩

theorem feasibleCounts_finite (n r k : ℕ) : (feasibleCounts n r k).Finite :=
  (Set.finite_Iic (n.choose r)).subset (fun _ hm => feasibleCounts_le_choose hm)

theorem zero_mem_feasibleCounts (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    0 ∈ feasibleCounts n r k := by
  refine ⟨onUniv (∅ : Set (Set (Fin n))), rfl, ?_, ?_, ?_⟩
  · simp
  · rintro ⟨M, hM, hc, _⟩
    have hMe : M = ∅ := Set.subset_empty_iff.mp hM
    simp [hMe] at hc
    omega
  · simp

theorem feasibleCounts_nonempty (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    (feasibleCounts n r k).Nonempty := ⟨0, zero_mem_feasibleCounts n r hk⟩

theorem extremalCount_mem_feasibleCounts (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    extremalCount n r k ∈ feasibleCounts n r k :=
  Nat.sSup_mem (feasibleCounts_nonempty n r hk) (feasibleCounts_bddAbove n r k)

/-- For positive `k`, the supremum is realized by an actual hypergraph. -/
theorem extremalCount_attained (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = extremalCount n r k :=
  extremalCount_mem_feasibleCounts n r hk

theorem le_extremalCount {n r k m : ℕ} (hm : m ∈ feasibleCounts n r k) :
    m ≤ extremalCount n r k :=
  le_csSup (feasibleCounts_bddAbove n r k) hm

theorem extremalCount_le_choose (n r k : ℕ) : extremalCount n r k ≤ n.choose r :=
  csSup_le' (fun _ hm => feasibleCounts_le_choose hm)

/-- A direct construction interface avoiding any manipulation of the supremum. -/
theorem family_le_extremalCount {n r k : ℕ} {E : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ extremalCount n r k :=
  le_extremalCount ⟨onUniv E, rfl, hu, hM, rfl⟩

theorem no_one_matching_iff_empty {α : Type*} (E : Set (Set α)) :
    (¬ ∃ M ⊆ E, M.ncard = 1 ∧ M.PairwiseDisjoint id) ↔ E = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact h ⟨{e}, Set.singleton_subset_iff.mpr he, by simp,
      Set.pairwiseDisjoint_singleton e id⟩
  · rintro rfl ⟨M, hM, hc, _⟩
    have : M = ∅ := Set.subset_empty_iff.mp hM
    simp [this] at hc

@[simp] theorem extremalCount_one (n r : ℕ) : extremalCount n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro m ⟨H, _, _, hM, rfl⟩
  have he := (no_one_matching_iff_empty H.edgeSet).mp hM
  simp [he]

theorem feasibleCounts_zero (n r : ℕ) : feasibleCounts n r 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro m ⟨H, _, _, hM, _⟩
  exact hM ⟨∅, Set.empty_subset _, by simp, by simp⟩

@[simp] theorem extremalCount_zero (n r : ℕ) : extremalCount n r 0 = 0 := by
  rw [extremalCount_eq_sSup, feasibleCounts_zero, csSup_empty]
  rfl

/- ## Matching obstructions and the two edge families -/

/-- The union of a finite disjoint uniform family has the expected product cardinality. -/
theorem matching_union_ncard {α : Type*} {M : Set (Set α)} (hM : M.Finite)
    {r : ℕ} (hfin : ∀ e ∈ M, e.Finite) (hu : ∀ e ∈ M, e.ncard = r)
    (hd : M.PairwiseDisjoint id) : (⋃ e ∈ M, e).ncard = M.ncard * r := by
  classical
  calc
    (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard := hM.ncard_biUnion hfin hd
    _ = ∑ᶠ _e ∈ M, r := finsum_mem_congr rfl hu
    _ = M.ncard * r := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hM]
      simp [Set.ncard_eq_toFinset_card M hM]

/-- A disjoint family of `r`-element sets contained in `S` uses exactly
`M.ncard * r` vertices, and therefore cannot use more than `S.ncard`. -/
theorem matching_ncard_mul_le {α : Type*} {S : Set α} (hS : S.Finite)
    {M : Set (Set α)} {r : ℕ} (hsub : ∀ e ∈ M, e ⊆ S)
    (hu : ∀ e ∈ M, e.ncard = r) (hd : M.PairwiseDisjoint id) :
    M.ncard * r ≤ S.ncard := by
  have hM : M.Finite := hS.powerset.subset (fun e he => hsub e he)
  rw [← matching_union_ncard hM (fun e he => hS.subset (hsub e he)) hu hd]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset hsub) hS

/-- If fewer than `r*k` vertices are available, no `k` disjoint uniform edges fit. -/
theorem uniformFamily_no_matching {α : Type*} {S : Set α} (hS : S.Finite)
    {r k : ℕ} (hsize : S.ncard < r * k) :
    ¬ ∃ M ⊆ uniformFamily S r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hle := matching_ncard_mul_le hS
    (fun e he => (hM he).1) (fun e he => (hM he).2) hd
  rw [hc, Nat.mul_comm] at hle
  exact (not_le_of_gt hsize) hle

/-- Disjoint edges meeting a finite cover have distinct representatives in that cover. -/
theorem matching_ncard_le_cover {α : Type*} {T : Set α} (hT : T.Finite)
    {M : Set (Set α)} (hmeet : ∀ e ∈ M, (e ∩ T).Nonempty)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ T.ncard := by
  classical
  have : Finite T := hT.to_subtype
  let f : M → T := fun e =>
    ⟨(hmeet e.1 e.2).choose, (hmeet e.1 e.2).choose_spec.2⟩
  have hfmem (e : M) : (f e).1 ∈ e.1 := (hmeet e.1 e.2).choose_spec.1
  have hfi : Function.Injective f := by
    intro e e' heq
    apply Subtype.ext
    by_contra hne
    have hdis : Disjoint e.1 e'.1 := hd e.2 e'.2 hne
    apply Set.disjoint_left.mp hdis (hfmem e)
    rw [heq]
    exact hfmem e'
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hfi

/-- Edges with `ncard = r` meeting a prescribed cover. In a finite ambient type,
these are exactly the `r`-element subsets meeting the cover. -/
def coverStarFamily {α : Type*} (T : Set α) (r : ℕ) : Set (Set α) :=
  {e | e.ncard = r ∧ (e ∩ T).Nonempty}

@[simp] theorem mem_coverStarFamily {α : Type*} {T e : Set α} {r : ℕ} :
    e ∈ coverStarFamily T r ↔ e.ncard = r ∧ (e ∩ T).Nonempty := Iff.rfl

/-- The edges excluded from the cover-star are exactly the uniform sets in its complement. -/
theorem coverStarFamily_eq_sdiff {α : Type*} (T : Set α) (r : ℕ) :
    coverStarFamily T r =
      uniformFamily (Set.univ : Set α) r \ uniformFamily Tᶜ r := by
  classical
  ext e
  change (e.ncard = r ∧ (e ∩ T).Nonempty) ↔
    (e ⊆ Set.univ ∧ e.ncard = r) ∧ ¬ (e ⊆ Tᶜ ∧ e.ncard = r)
  constructor
  · rintro ⟨hc, x, hxe, hxT⟩
    exact ⟨⟨Set.subset_univ _, hc⟩, fun h => h.1 hxe hxT⟩
  · rintro ⟨⟨_, hc⟩, hnot⟩
    refine ⟨hc, ?_⟩
    by_contra h
    apply hnot
    refine ⟨?_, hc⟩
    intro x hxe hxT
    exact h ⟨x, hxe, hxT⟩

@[simp] theorem ncard_coverStarFamily {α : Type*} [Finite α] (T : Set α) (r : ℕ) :
    (coverStarFamily T r).ncard =
      (Nat.card α).choose r - (Nat.card α - T.ncard).choose r := by
  have hsub : uniformFamily Tᶜ r ⊆ uniformFamily (Set.univ : Set α) r :=
    fun e he => ⟨Set.subset_univ e, he.2⟩
  rw [coverStarFamily_eq_sdiff,
    Set.ncard_sdiff hsub (uniformFamily_finite (Set.toFinite Tᶜ) r),
    ncard_uniformFamily Set.finite_univ r,
    ncard_uniformFamily (Set.toFinite Tᶜ) r,
    Set.ncard_univ, Set.ncard_compl]

/-- A cover with fewer than `k` vertices blocks every `k`-matching. -/
theorem coverStarFamily_no_matching {α : Type*} {T : Set α} (hT : T.Finite)
    {r k : ℕ} (hsize : T.ncard < k) :
    ¬ ∃ M ⊆ coverStarFamily T r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hle := matching_ncard_le_cover hT (fun e he => (hM he).2) hd
  rw [hc] at hle
  exact (not_le_of_gt hsize) hle

/-- The first `m` vertices of `Fin n`, presented as the image of the canonical inclusion. -/
def initialVertices {n m : ℕ} (h : m ≤ n) : Set (Fin n) :=
  Set.range (Fin.castLE h)

@[simp] theorem ncard_initialVertices {n m : ℕ} (h : m ≤ n) :
    (initialVertices h).ncard = m := by
  simpa [initialVertices] using Set.ncard_range_of_injective (Fin.castLE_injective h)

@[simp] theorem mem_initialVertices {n m : ℕ} (h : m ≤ n) (v : Fin n) :
    v ∈ initialVertices h ↔ v.val < m := by
  constructor
  · rintro ⟨u, rfl⟩
    exact u.isLt
  · intro hv
    exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩

/-- The clique construction, including all ambient vertices as isolated vertices if needed. -/
def cliqueHypergraph {n m : ℕ} (h : m ≤ n) (r : ℕ) : Hypergraph (Fin n) :=
  onUniv (uniformFamily (initialVertices h) r)

/-- The cover-star construction on all ambient vertices. -/
def coverStarHypergraph {n t : ℕ} (h : t ≤ n) (r : ℕ) : Hypergraph (Fin n) :=
  onUniv (coverStarFamily (initialVertices h) r)

@[simp] theorem cliqueHypergraph_ncard {n m : ℕ} (h : m ≤ n) (r : ℕ) :
    (cliqueHypergraph h r).edgeSet.ncard = m.choose r := by
  simp [cliqueHypergraph, ncard_uniformFamily (Set.toFinite (initialVertices h))]

@[simp] theorem coverStarHypergraph_ncard {n t : ℕ} (h : t ≤ n) (r : ℕ) :
    (coverStarHypergraph h r).edgeSet.ncard = n.choose r - (n - t).choose r := by
  simp [coverStarHypergraph]

/-- The clique on any `m < r*k` available vertices gives a feasible edge count. -/
theorem clique_count_mem_feasibleCounts {n m r k : ℕ} (hmn : m ≤ n) (hm : m < r * k) :
    m.choose r ∈ feasibleCounts n r k := by
  refine ⟨cliqueHypergraph hmn r, rfl, ?_, ?_, cliqueHypergraph_ncard hmn r⟩
  · exact fun e he => he.2
  · apply uniformFamily_no_matching (Set.toFinite (initialVertices hmn))
    simpa using hm

/-- Any cover of `t < k` available vertices gives a feasible edge count. -/
theorem coverStar_count_mem_feasibleCounts {n t r k : ℕ} (htn : t ≤ n) (ht : t < k) :
    n.choose r - (n - t).choose r ∈ feasibleCounts n r k := by
  refine ⟨coverStarHypergraph htn r, rfl, ?_, ?_, coverStarHypergraph_ncard htn r⟩
  · exact fun e he => he.1
  · apply coverStarFamily_no_matching (Set.toFinite (initialVertices htn))
    simpa using ht

/- ## Lower bounds and the complete-hypergraph range -/

/-- The complete uniform hypergraph on `Fin n`. -/
def completeHypergraph (n r : ℕ) : Hypergraph (Fin n) :=
  onUniv (uniformFamily Set.univ r)

@[simp] theorem completeHypergraph_ncard (n r : ℕ) :
    (completeHypergraph n r).edgeSet.ncard = n.choose r := by
  simp [completeHypergraph, ncard_uniformFamily Set.finite_univ]

theorem completeHypergraph_no_matching {n r k : ℕ} (h : n < r * k) :
    ¬ ∃ M ⊆ (completeHypergraph n r).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  apply uniformFamily_no_matching Set.finite_univ
  simpa using h

theorem complete_count_mem_feasibleCounts {n r k : ℕ} (h : n < r * k) :
    n.choose r ∈ feasibleCounts n r k :=
  ⟨completeHypergraph n r, rfl, fun _ he => he.2,
    completeHypergraph_no_matching h, completeHypergraph_ncard n r⟩

/-- Below the vertex threshold for a matching, the complete hypergraph is optimal.
The strict inequality already implies positivity of both `r` and `k`. -/
theorem extremalCount_eq_choose_of_lt_mul {n r k : ℕ} (h : n < r * k) :
    extremalCount n r k = n.choose r :=
  le_antisymm (extremalCount_le_choose n r k)
    (le_extremalCount (complete_count_mem_feasibleCounts h))

/-- The complete-hypergraph value at the boundary `n = r*k - 1`. -/
theorem extremalCount_boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    extremalCount (r * k - 1) r k = (r * k - 1).choose r := by
  apply extremalCount_eq_choose_of_lt_mul
  have hp : 0 < r * k := Nat.mul_pos hr hk
  omega

/-- At the boundary, the two-candidate maximum formula follows without an upper-bound theorem. -/
theorem extremalCount_boundary_formula {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    extremalCount (r * k - 1) r k =
      max ((r * k - 1).choose r)
        ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  rw [extremalCount_boundary hr hk, max_eq_left (Nat.sub_le _ _)]

/-- The clique lower bound holds already for positive uniformity. -/
theorem clique_lower_bound {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ extremalCount n r k := by
  apply le_extremalCount (clique_count_mem_feasibleCounts hn ?_)
  have hp : 0 < r * k := Nat.mul_pos hr hk
  omega

/-- The cover-star lower bound in its subtraction-safe form. -/
theorem coverStar_lower_bound_sub {n r k : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    n.choose r - (n - (k - 1)).choose r ≤ extremalCount n r k := by
  apply le_extremalCount (coverStar_count_mem_feasibleCounts hn ?_)
  omega

/-- The cover-star lower bound with the exact arithmetic expression in the problem.
The condition `k ≤ n` ensures that natural-number subtraction can be reassociated. -/
theorem coverStar_lower_bound {n r k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ extremalCount n r k := by
  have hsub : n - (k - 1) = n - k + 1 := by omega
  simpa only [hsub] using
    (coverStar_lower_bound_sub (r := r) hk (show k - 1 ≤ n by omega))

/-- The parameter range of the problem supplies enough vertices for the cover construction. -/
theorem k_le_n_of_range {n r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) : k ≤ n := by
  have hm : 2 * k ≤ r * k := Nat.mul_le_mul_right k hr
  omega

/-- Both unconditional construction lower bounds in the requested range. -/
theorem standard_lower_bounds {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ extremalCount n r k ∧
      n.choose r - (n - k + 1).choose r ≤ extremalCount n r k := by
  exact ⟨clique_lower_bound (by omega) hk hn,
    coverStar_lower_bound hk (k_le_n_of_range (by omega) hk hn)⟩

/-- The lower-bound half of the proposed two-candidate extremal formula. -/
theorem max_lower_bound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) ≤ extremalCount n r k := by
  exact max_le (standard_lower_bounds hr hk hn).1 (standard_lower_bounds hr hk hn).2

/-- No uniform edges exist when the uniformity exceeds the number of vertices. -/
theorem extremalCount_eq_zero_of_lt {n r k : ℕ} (hnr : n < r) :
    extremalCount n r k = 0 := by
  have hle := extremalCount_le_choose n r k
  rw [Nat.choose_eq_zero_of_lt hnr] at hle
  exact Nat.eq_zero_of_le_zero hle

/- ## Deletion, transport, and monotonicity -/

/-- Forbidding a matching is hereditary under edge deletion. -/
theorem no_matching_of_subset {α : Type*} {E F : Set (Set α)} {k : ℕ}
    (hEF : E ⊆ F)
    (hF : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  exact hF ⟨M, hM.trans hEF, hc, hd⟩

/-- A family without a `k`-matching cannot contain a larger matching either. -/
theorem no_matching_mono {α : Type*} {E : Set (Set α)} {k l : ℕ} (hkl : k ≤ l)
    (hE : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ¬ ∃ M ⊆ E, M.ncard = l ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨N, hNM, hNc⟩ := Set.exists_subset_card_eq (show k ≤ M.ncard by omega)
  exact hE ⟨N, hNM.trans hM, hNc, Set.Pairwise.mono hNM hd⟩

/-- Exact-size matching avoidance is equivalent to bounding every matching size. -/
theorem no_matching_iff {α : Type*} {E : Set (Set α)} {k : ℕ} :
    (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) ↔
      ∀ M ⊆ E, M.PairwiseDisjoint id → M.ncard < k := by
  constructor
  · intro hE M hM hd
    by_contra hnot
    exact no_matching_mono (Nat.le_of_not_gt hnot) hE ⟨M, hM, rfl, hd⟩
  · intro hE
    rintro ⟨M, hM, hc, hd⟩
    have := hE M hM hd
    omega

/-- Deleting any number of edges preserves feasibility. -/
theorem feasibleCounts_downward_closed {n r k m t : ℕ}
    (hm : m ∈ feasibleCounts n r k) (htm : t ≤ m) : t ∈ feasibleCounts n r k := by
  obtain ⟨H, _, hu, hno, hc⟩ := hm
  obtain ⟨E, hE, hEc⟩ := Set.exists_subset_card_eq (show t ≤ H.edgeSet.ncard by omega)
  exact ⟨onUniv E, rfl, fun e he => hu e (hE he), no_matching_of_subset hE hno, hEc⟩

/-- For positive `k`, every count between zero and the maximum is feasible. -/
theorem mem_feasibleCounts_iff {n r k m : ℕ} (hk : 0 < k) :
    m ∈ feasibleCounts n r k ↔ m ≤ extremalCount n r k :=
  ⟨le_extremalCount, feasibleCounts_downward_closed (extremalCount_mem_feasibleCounts n r hk)⟩

theorem feasibleCounts_eq_Iic (n r : ℕ) {k : ℕ} (hk : 0 < k) :
    feasibleCounts n r k = Set.Iic (extremalCount n r k) := by
  ext m
  exact mem_feasibleCounts_iff hk

theorem feasibleCounts_mono_k {n r k l : ℕ} (hkl : k ≤ l) :
    feasibleCounts n r k ⊆ feasibleCounts n r l := by
  rintro m ⟨H, hV, hu, hno, hc⟩
  exact ⟨H, hV, hu, no_matching_mono hkl hno, hc⟩

theorem extremalCount_mono_k {n r k l : ℕ} (hkl : k ≤ l) :
    extremalCount n r k ≤ extremalCount n r l :=
  csSup_le' (fun _ hm => le_extremalCount (feasibleCounts_mono_k hkl hm))

/-- Injectively relabeling vertices preserves the absence of a matching.
This statement does not require either ambient type to be finite. -/
theorem no_matching_image {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {E : Set (Set α)} {k : ℕ}
    (hE : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ¬ ∃ M ⊆ Set.image f '' E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hfi : Function.Injective (Set.image f) := Set.image_injective.mpr hf
  have hsub : (Set.image f) ⁻¹' M ⊆ E := by
    intro e he
    obtain ⟨e', he', heq⟩ := hM he
    exact hfi heq ▸ he'
  have hrange : M ⊆ Set.range (Set.image f) := by
    intro e he
    obtain ⟨e', _, heq⟩ := hM he
    exact ⟨e', heq⟩
  have hcard : ((Set.image f) ⁻¹' M).ncard = k :=
    (Set.ncard_preimage_of_injective_subset_range hfi hrange).trans hc
  apply hE ⟨(Set.image f) ⁻¹' M, hsub, hcard, ?_⟩
  intro e he e' he' hne
  have hdis : Disjoint (f '' e) (f '' e') := hd he he' (fun h => hne (hfi h))
  exact Set.disjoint_left.mpr (fun x hx hx' =>
    Set.disjoint_left.mp hdis (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hx'))

/-- Adding isolated ambient vertices preserves every feasible edge count. -/
theorem feasibleCounts_mono_n {m n r k : ℕ} (hmn : m ≤ n) :
    feasibleCounts m r k ⊆ feasibleCounts n r k := by
  rintro a ⟨H, _, hu, hno, hc⟩
  have hf := Fin.castLE_injective hmn
  refine ⟨onUniv (Set.image (Fin.castLE hmn) '' H.edgeSet), rfl, ?_,
    no_matching_image hf hno, ?_⟩
  · rintro e' ⟨e, he, rfl⟩
    rw [Set.ncard_image_of_injective e hf]
    exact hu e he
  · change (Set.image (Fin.castLE hmn) '' H.edgeSet).ncard = a
    rw [Set.ncard_image_of_injective _ (Set.image_injective.mpr hf)]
    exact hc

theorem extremalCount_mono_n {m n r k : ℕ} (hmn : m ≤ n) :
    extremalCount m r k ≤ extremalCount n r k :=
  csSup_le' (fun _ hm => le_extremalCount (feasibleCounts_mono_n hmn hm))

/-- A purely set-family formulation of any desired upper bound. -/
theorem extremalCount_le_iff (n r k b : ℕ) :
    extremalCount n r k ≤ b ↔
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
        (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b := by
  constructor
  · intro h E hu hno
    exact (family_le_extremalCount hu hno).trans h
  · intro h
    apply csSup_le'
    rintro m ⟨H, _, hu, hno, rfl⟩
    exact h H.edgeSet hu hno

/-- Once a lower construction is known, an exact value is equivalent to the
corresponding upper bound for every uniform set family. -/
theorem extremalCount_eq_iff_of_lower {n r k b : ℕ} (hb : b ≤ extremalCount n r k) :
    extremalCount n r k = b ↔
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
        (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b := by
  rw [le_antisymm_iff, and_iff_left hb]
  exact extremalCount_le_iff n r k b

/- ## Maximum matchings and a general small-cover upper bound -/

/-- A finite edge family has a matching of maximum cardinality. -/
theorem exists_maximum_matching {α : Type*} {E : Set (Set α)} (hE : E.Finite) :
    ∃ M ⊆ E, M.PairwiseDisjoint id ∧
      ∀ N ⊆ E, N.PairwiseDisjoint id → N.ncard ≤ M.ncard := by
  let D : Set (Set (Set α)) := {M | M ⊆ E ∧ M.PairwiseDisjoint id}
  have hD : D.Finite := hE.powerset.subset (fun _ h => h.1)
  have hne : D.Nonempty := ⟨∅, Set.empty_subset E, by simp⟩
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image D Set.ncard hD hne
  exact ⟨M, hM.1, hM.2, fun N hNE hNd => hmax N ⟨hNE, hNd⟩⟩

/-- The union of a maximum matching is a cover. Thus a positive-uniformity finite
family with no `k`-matching has a cover of size at most `r*(k-1)`. -/
theorem exists_small_cover {α : Type*} {E : Set (Set α)} (hE : E.Finite)
    {r k : ℕ} (hr : 0 < r) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ∃ T : Set α, T.Finite ∧ T.ncard ≤ r * (k - 1) ∧
      ∀ e ∈ E, (e ∩ T).Nonempty := by
  obtain ⟨M, hME, hd, hmax⟩ := exists_maximum_matching hE
  have hMf : M.Finite := hE.subset hME
  have hm : M.ncard < k := no_matching_iff.mp hno M hME hd
  have hfin : ∀ e ∈ M, e.Finite := by
    intro e he
    apply Set.finite_of_ncard_ne_zero
    rw [hu e (hME he)]
    omega
  refine ⟨⋃ e ∈ M, e, hMf.biUnion hfin, ?_, ?_⟩
  · rw [matching_union_ncard hMf hfin (fun e he => hu e (hME he)) hd, Nat.mul_comm]
    exact Nat.mul_le_mul_left r (by omega)
  · intro e he
    by_contra hmiss
    have heM : e ∉ M := by
      intro heM
      have hpos : e.ncard ≠ 0 := by rw [hu e he]; omega
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hpos
      exact hmiss ⟨x, hx, Set.mem_iUnion.mpr
        ⟨e, Set.mem_iUnion.mpr ⟨heM, hx⟩⟩⟩
    have hdins : (insert e M).PairwiseDisjoint id := hd.insert (by
      intro e' he' _
      apply Set.disjoint_left.mpr
      intro x hx hx'
      exact hmiss ⟨x, hx, Set.mem_iUnion.mpr
        ⟨e', Set.mem_iUnion.mpr ⟨he', hx'⟩⟩⟩)
    have hle := hmax (insert e M) (Set.insert_subset_iff.mpr ⟨he, hME⟩) hdins
    rw [Set.ncard_insert_of_notMem heM hMf] at hle
    omega

/-- A valid, generally non-sharp upper bound obtained from a maximum-matching cover. -/
theorem family_ncard_le_cover_bound {n r k : ℕ} {E : Set (Set (Fin n))}
    (hr : 0 < r) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - r * (k - 1)).choose r := by
  obtain ⟨T, _, hT, hmeet⟩ := exists_small_cover (Set.toFinite E) hr hu hno
  have hsub : E ⊆ coverStarFamily T r := fun e he => ⟨hu e he, hmeet e he⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite (coverStarFamily T r))
  rw [ncard_coverStarFamily, Nat.card_fin] at hle
  have hc : (n - r * (k - 1)).choose r ≤ (n - T.ncard).choose r :=
    Nat.choose_le_choose r (by omega)
  exact hle.trans (Nat.sub_le_sub_left hc (n.choose r))

theorem extremalCount_le_cover_bound {n r k : ℕ} (hr : 0 < r) :
    extremalCount n r k ≤ n.choose r - (n - r * (k - 1)).choose r := by
  apply (extremalCount_le_iff _ _ _ _).mpr
  exact fun _ hu hno => family_ncard_le_cover_bound hr hu hno

end EMCInfrastructure

