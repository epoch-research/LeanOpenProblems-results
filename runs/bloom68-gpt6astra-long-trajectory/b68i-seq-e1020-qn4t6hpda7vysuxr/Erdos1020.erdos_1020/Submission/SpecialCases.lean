import Submission.BasicBounds

/-!
# Verified special cases of the Erdős matching formula

This file uses only `Submission.BasicBounds`, not the conjecture in `Submission.Spec`.
It proves the formula for `k = 1`, for `k = 2` (in fact for every `r > 0`), and on
`n = r * k - 1`. Below the matching threshold, the complete uniform hypergraph is
extremal. The `k = 2` upper bound is the Erdős–Ko–Rado theorem, transported from
finite families of finsets to the set-valued edge families used by `extremal`.

The additional case `n = r * k` is also proved: double counting incidences with
all ordered perfect partitions gives the sharp upper bound `(r * k - 1).choose r`.
All maximum-formula lower bounds use the constructions in `BasicBounds`.
-/

namespace Erdos1020.Bounds

section FamilyConversion

variable {α : Type*} [Finite α]

/-- A set-valued family on a finite ground type, represented as a finset of finsets. -/
noncomputable def toFinsetFamily (E : Set (Set α)) : Finset (Finset α) :=
  (Set.toFinite {e : Finset α | (e : Set α) ∈ E}).toFinset

@[simp]
theorem mem_toFinsetFamily (E : Set (Set α)) (e : Finset α) :
    e ∈ toFinsetFamily E ↔ (e : Set α) ∈ E := by
  exact (Set.toFinite {e : Finset α | (e : Set α) ∈ E}).mem_toFinset

/-- The conversion does not identify distinct edges. -/
@[simp]
theorem card_toFinsetFamily (E : Set (Set α)) :
    (toFinsetFamily E).card = E.ncard := by
  rw [toFinsetFamily, ← Set.ncard_eq_toFinset_card]
  exact Set.ncard_preimage_of_injective_subset_range Finset.coe_injective
    (fun e _ => ⟨(Set.toFinite e).toFinset, Set.Finite.coe_toFinset _⟩)

/-- Uniformity is preserved by the family conversion. -/
theorem toFinsetFamily_sized (E : Set (Set α)) (r : ℕ)
    (hu : ∀ e ∈ E, e.ncard = r) :
    (toFinsetFamily E : Set (Finset α)).Sized r := by
  intro e he
  simpa using hu (e : Set α) ((mem_toFinsetFamily E e).mp he)

/-- Matchings of every prescribed size are preserved in both directions. -/
theorem matching_toFinsetFamily_iff (E : Set (Set α)) (k : ℕ) :
    (∃ M : Finset (Finset α), M ⊆ toFinsetFamily E ∧ M.card = k ∧
      (M : Set (Finset α)).PairwiseDisjoint id) ↔
    (∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) := by
  constructor
  · rintro ⟨M, hM, hcard, hd⟩
    refine ⟨((↑) : Finset α → Set α) '' (M : Set (Finset α)), ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (mem_toFinsetFamily E e).mp (hM he)
    · rw [Set.ncard_image_of_injective _ Finset.coe_injective,
        Set.ncard_coe_finset, hcard]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact Finset.disjoint_coe.mpr (hd ha hb (fun h => hab (congrArg _ h)))
  · rintro ⟨M, hM, hcard, hd⟩
    refine ⟨toFinsetFamily M, ?_, by simpa using hcard, ?_⟩
    · intro e he
      exact (mem_toFinsetFamily E e).mpr (hM ((mem_toFinsetFamily M e).mp he))
    · intro a ha b hb hab
      exact Finset.disjoint_coe.mp (hd ((mem_toFinsetFamily M a).mp ha)
        ((mem_toFinsetFamily M b).mp hb) (fun h => hab (Finset.coe_injective h)))

end FamilyConversion

/-- A family has no one-edge matching exactly when it is empty. -/
theorem no_one_matching_iff_empty {α : Type*} (E : Set (Set α)) :
    (¬ ∃ M ⊆ E, M.ncard = 1 ∧ M.PairwiseDisjoint id) ↔ E = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact h ⟨{e}, by simpa, by simp, Set.pairwiseDisjoint_singleton e id⟩
  · rintro hE ⟨M, hM, hcard, _⟩
    rw [hE] at hM
    have hM0 : M = ∅ := Set.subset_empty_iff.mp hM
    simp [hM0] at hcard

/-- Forbidding even one edge forces the extremal number to be zero. -/
theorem extremal_one (n r : ℕ) : extremal n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (extremal_le_iff n r 1 0).mpr
  intro H _ _ hno
  rw [(no_one_matching_iff_empty H.edgeSet).mp hno, Set.ncard_empty]

/-- The `k = 1` formula, with no restriction on `n` and only positivity of `r`. -/
theorem formula_k_one (n r : ℕ) (hr : 0 < r) :
    extremal n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  have hfirst : r - 1 < r := by omega
  have hsecond : n.choose r ≤ (n - 1 + 1).choose r :=
    Nat.choose_le_choose r (by omega)
  simp [extremal_one, Nat.choose_eq_zero_of_lt hfirst,
    Nat.sub_eq_zero_of_le hsecond]

/-- Below the matching-volume threshold, every `r`-set may be an edge.
The hypothesis already implies `k > 0` (and `r > 0`). -/
theorem extremal_below_threshold (n r k : ℕ) (hn : n < r * k) :
    extremal n r k = n.choose r := by
  apply le_antisymm (extremal_le_choose n r k)
  have hsmall : (Set.univ : Set (Fin n)).ncard < r * k := by simpa using hn
  simpa using cliqueOn_le_extremal n r k Set.univ hsmall

/-- Exact value at the last vertex count below the matching threshold. -/
theorem extremal_boundary (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    extremal (r * k - 1) r k = (r * k - 1).choose r := by
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  exact extremal_below_threshold (r * k - 1) r k (by omega)

/-- The conjectured maximum formula on `n = r * k - 1`. -/
theorem formula_boundary (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    extremal (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  rw [extremal_boundary r k hr hk]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/-- A positive-uniformity family without a two-edge matching is intersecting.
Positivity also rules out an edge being disjoint from itself. -/
theorem finset_no_two_implies_intersecting {α : Type*} [DecidableEq α]
    (A : Finset (Finset α))
    (r : ℕ) (hr : 0 < r) (hu : (A : Set (Finset α)).Sized r)
    (hm : ¬ ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = 2 ∧
      (M : Set (Finset α)).PairwiseDisjoint id) :
    (A : Set (Finset α)).Intersecting := by
  classical
  intro a ha b hb hd
  have hneq : a ≠ b := by
    intro heq
    subst b
    have hzero : a.card = 0 := Finset.card_eq_zero.mpr (disjoint_self.mp hd)
    have hcard := hu ha
    omega
  apply hm
  refine ⟨{a, b}, ?_, by simp [hneq], ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hxy rfl).elim

/-- The `k = 2` upper bound for finite families: the trivial bound at `n = 2*r-1`,
and Erdős–Ko–Rado followed by Pascal's identity for `n ≥ 2*r`. -/
theorem finset_upper_k_two {n r : ℕ} (A : Finset (Finset (Fin n)))
    (hr : 0 < r) (hn : r * 2 - 1 ≤ n)
    (hu : (A : Set (Finset (Fin n))).Sized r)
    (hm : ¬ ∃ M : Finset (Finset (Fin n)), M ⊆ A ∧ M.card = 2 ∧
      (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    A.card ≤ max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases he : n = r * 2 - 1
  · subst n
    have hb : A.card ≤ (r * 2 - 1).choose r := by simpa using hu.card_le
    exact hb.trans (le_max_left _ _)
  · have hlarge : 2 * r ≤ n := by omega
    have hInt := finset_no_two_implies_intersecting A r hr hu hm
    have hEKR := Finset.erdos_ko_rado hInt hu (by omega)
    have hPascal : (n - 1).choose (r - 1) =
        n.choose r - (n - 2 + 1).choose r := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      have hn0 : n ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hm1 : m.succ - 2 + 1 = m := by omega
      rw [hm1]
      simp [Nat.choose_succ_succ]
    rw [hPascal] at hEKR
    exact hEKR.trans (le_max_right _ _)

/-- The `k = 2` upper bound in the hypergraph encoding of `extremal`. -/
theorem edge_bound_k_two (n r : ℕ) (H : Hypergraph (Fin n))
    (hr : 0 < r) (hn : r * 2 - 1 ≤ n)
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  rw [← card_toFinsetFamily H.edgeSet]
  exact finset_upper_k_two (toFinsetFamily H.edgeSet) hr hn
    (toFinsetFamily_sized H.edgeSet r hu)
    (fun hm => hno ((matching_toFinsetFamily_iff H.edgeSet 2).mp hm))

/-- The full `k = 2` formula, stronger than the requested range `r ≥ 3`.
The lower bound is precisely `max_lower_bound` from `BasicBounds`. -/
theorem formula_k_two (n r : ℕ) (hr : 0 < r) (hn : r * 2 - 1 ≤ n) :
    extremal n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  apply le_antisymm ?_ (max_lower_bound n r 2 hr (by decide) hn)
  apply (extremal_le_iff n r 2 _).mpr
  intro H _ hu hno
  exact edge_bound_k_two n r H hr hn hu hno

section PerfectPartitions

variable {α : Type*} {r k : ℕ}

/-- The block with label `i` in an ordered perfect partition. -/
def partitionBlock (p : α ≃ Fin k × Fin r) (i : Fin k) : Finset α :=
  Finset.univ.map ((Function.Embedding.sectR i (Fin r)).trans p.symm.toEmbedding)

@[simp]
theorem card_partitionBlock (p : α ≃ Fin k × Fin r) (i : Fin k) :
    (partitionBlock p i).card = r := by simp [partitionBlock]

@[simp]
theorem mem_partitionBlock (p : α ≃ Fin k × Fin r) (i : Fin k) (v : α) :
    v ∈ partitionBlock p i ↔ (p v).1 = i := by
  simp only [partitionBlock, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Function.Embedding.sectR_apply, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, h⟩
    rw [← h]
    simp
  · intro h
    refine ⟨(p v).2, ?_⟩
    apply p.injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext h.symm rfl

theorem partitionBlock_injective (p : α ≃ Fin k × Fin r) (hr : 0 < r) :
    Function.Injective (partitionBlock p) := by
  intro i j hij
  have hi : p.symm (i, ⟨0, hr⟩) ∈ partitionBlock p i := by simp
  rw [hij] at hi
  simpa using hi

/-- The unordered blocks of an ordered perfect partition. -/
noncomputable def perfectPartition (p : α ≃ Fin k × Fin r) : Finset (Finset α) := by
  classical
  exact Finset.univ.image (partitionBlock p)

@[simp]
theorem mem_perfectPartition (p : α ≃ Fin k × Fin r) (e : Finset α) :
    e ∈ perfectPartition p ↔ ∃ i, partitionBlock p i = e := by
  classical
  simp [perfectPartition]

@[simp]
theorem card_perfectPartition (p : α ≃ Fin k × Fin r) (hr : 0 < r) :
    (perfectPartition p).card = k := by
  classical
  rw [perfectPartition, Finset.card_image_of_injective _ (partitionBlock_injective p hr)]
  simp

theorem perfectPartition_pairwiseDisjoint (p : α ≃ Fin k × Fin r) :
    (perfectPartition p : Set (Finset α)).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := (mem_perfectPartition p a).mp ha
  obtain ⟨j, rfl⟩ := (mem_perfectPartition p b).mp hb
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  apply hab
  have hij : i = j := ((mem_partitionBlock p i v).mp hvi).symm.trans
    ((mem_partitionBlock p j v).mp hvj)
  rw [hij]

theorem partitionBlock_trans (p : α ≃ Fin k × Fin r) (τ : Equiv.Perm α) (i : Fin k) :
    partitionBlock (τ.symm.trans p) i = (partitionBlock p i).map τ.toEmbedding := by
  ext v
  simp only [mem_partitionBlock, Finset.mem_map_equiv, Equiv.trans_apply]

theorem mem_perfectPartition_trans (p : α ≃ Fin k × Fin r)
    (τ : Equiv.Perm α) (e : Finset α) :
    e.map τ.toEmbedding ∈ perfectPartition (τ.symm.trans p) ↔
      e ∈ perfectPartition p := by
  simp only [mem_perfectPartition, partitionBlock_trans, Finset.map_inj]

/-- Uniform edges occur equally often among all ordered perfect partitions. -/
theorem partition_degree_eq_of_card_eq [Fintype α] [DecidableEq α] (e f : Finset α)
    (hcard : e.card = f.card) :
    (Finset.univ.filter fun p : α ≃ Fin k × Fin r => e ∈ perfectPartition p).card =
      (Finset.univ.filter fun p : α ≃ Fin k × Fin r => f ∈ perfectPartition p).card := by
  classical
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq e f hcard
  have hbij : Function.Bijective (fun p : α ≃ Fin k × Fin r => τ.symm.trans p) := by
    constructor
    · intro p q hpq
      apply Equiv.ext
      intro x
      have h := congrArg (fun t : α ≃ Fin k × Fin r => t (τ x)) hpq
      simpa using h
    · intro p
      refine ⟨τ.trans p, ?_⟩
      apply Equiv.ext
      intro x
      simp
  apply Finset.card_bijective _ hbij
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hτ, mem_perfectPartition_trans]

/-- An admissible family contains at most `k-1` blocks of any perfect partition. -/
theorem partition_no_matching_bound [DecidableEq α]
    (p : α ≃ Fin k × Fin r) (A : Finset (Finset α))
    (hr : 0 < r)
    (hm : ¬ ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = k ∧
      (M : Set (Finset α)).PairwiseDisjoint id) :
    (A.filter fun e => e ∈ perfectPartition p).card ≤ k - 1 := by
  classical
  have hsub : (A.filter fun e => e ∈ perfectPartition p) ⊆ perfectPartition p :=
    fun _ he => (Finset.mem_filter.mp he).2
  have hle := Finset.card_le_card hsub
  rw [card_perfectPartition p hr] at hle
  have hne : (A.filter fun e => e ∈ perfectPartition p).card ≠ k := by
    intro h
    exact hm ⟨_, Finset.filter_subset _ _, h,
      Set.Pairwise.mono hsub (perfectPartition_pairwiseDisjoint p)⟩
  omega

/-- Exactly `k-1` blocks of a perfect partition avoid a given vertex. -/
theorem partition_avoiding_vertex_count [Fintype α] [DecidableEq α]
    (p : α ≃ Fin k × Fin r) (hr : 0 < r) (v : α) :
    (((Finset.univ.erase v).powersetCard r).filter fun e => e ∈ perfectPartition p).card =
      k - 1 := by
  classical
  have heq : ((Finset.univ.erase v).powersetCard r).filter
      (fun e => e ∈ perfectPartition p) =
      (Finset.univ.erase (p v).1).image (partitionBlock p) := by
    ext e
    constructor
    · intro he
      have he' := Finset.mem_filter.mp he
      obtain ⟨i, rfl⟩ := (mem_perfectPartition p e).mp he'.2
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hi
      have hvnot := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp he'.1).1).2
      apply hvnot
      rw [mem_partitionBlock]
      exact hi.symm
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, card_partitionBlock p i⟩,
        (mem_perfectPartition p _).mpr ⟨i, rfl⟩⟩
      apply Finset.subset_erase.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [mem_partitionBlock]
      exact (Finset.ne_of_mem_erase hi).symm
  rw [heq, Finset.card_image_of_injective _ (partitionBlock_injective p hr)]
  simp

/-- Average over all ordered perfect partitions. Each admissible family contains
at most `k-1` blocks of each partition. The family of all `r`-sets avoiding a fixed
vertex contains exactly `k-1`, and every `r`-set has the same positive incidence
degree. Double counting and cancellation give the claimed bound without division. -/
theorem finset_upper_of_perfect_partitions [Fintype α] [DecidableEq α]
    (A : Finset (Finset α)) (hr : 0 < r) (hk : 0 < k)
    (hα : Fintype.card α = r * k) (hu : (A : Set (Finset α)).Sized r)
    (hm : ¬ ∃ M : Finset (Finset α), M ⊆ A ∧ M.card = k ∧
      (M : Set (Finset α)).PairwiseDisjoint id) :
    A.card ≤ (Fintype.card α - 1).choose r := by
  classical
  let p₀ : α ≃ Fin k × Fin r := Fintype.equivOfCardEq (by simp [hα, Nat.mul_comm])
  let i₀ : Fin k := ⟨0, hk⟩
  let v : α := p₀.symm (i₀, ⟨0, hr⟩)
  let e₀ := partitionBlock p₀ i₀
  let d := (Finset.univ.filter fun p : α ≃ Fin k × Fin r =>
    e₀ ∈ perfectPartition p).card
  have hdpos : 0 < d := by
    apply Finset.card_pos.mpr
    refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (mem_perfectPartition p₀ e₀).mpr ⟨i₀, rfl⟩
  have hdegree (e : Finset α) (he : e.card = r) :
      (Finset.univ.filter fun p : α ≃ Fin k × Fin r => e ∈ perfectPartition p).card =
        d :=
    partition_degree_eq_of_card_eq e e₀ (he.trans (card_partitionBlock p₀ i₀).symm)
  have hA : A.card * d ≤ Fintype.card (α ≃ Fin k × Fin r) * (k - 1) := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_le_card_mul (s := A) (t := Finset.univ) (m := d) (n := k - 1)
        (fun (e : Finset α) (p : α ≃ Fin k × Fin r) => e ∈ perfectPartition p)
        (fun e he => (hdegree e (hu he)).ge)
        (fun p _ => partition_no_matching_bound p A hr hm))
  let B := (Finset.univ.erase v).powersetCard r
  have hB : B.card * d = Fintype.card (α ≃ Fin k × Fin r) * (k - 1) := by
    simpa only [Finset.card_univ] using
      (Finset.card_mul_eq_card_mul (s := B) (t := Finset.univ) (m := d) (n := k - 1)
        (fun (e : Finset α) (p : α ≃ Fin k × Fin r) => e ∈ perfectPartition p)
        (fun e he => hdegree e (Finset.mem_powersetCard.mp he).2)
        (fun p _ => partition_avoiding_vertex_count p hr v))
  have hle := Nat.le_of_mul_le_mul_right (hA.trans_eq hB.symm) hdpos
  simpa [B] using hle

end PerfectPartitions

/-- The no-`k`-matching upper bound when the vertices fit a perfect `r`-partition. -/
theorem edge_bound_at_threshold (r k : ℕ) (H : Hypergraph (Fin (r * k)))
    (hr : 0 < r) (hk : 0 < k)
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (r * k - 1).choose r := by
  rw [← card_toFinsetFamily H.edgeSet]
  simpa using finset_upper_of_perfect_partitions (toFinsetFamily H.edgeSet) hr hk
    (by simp) (toFinsetFamily_sized H.edgeSet r hu)
    (fun hm => hno ((matching_toFinsetFamily_iff H.edgeSet k).mp hm))

/-- At `n = r*k` the clique construction is extremal. -/
theorem extremal_at_threshold (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    extremal (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm ?_ (clique_lower_bound (r * k) r k hr hk (Nat.sub_le _ _))
  apply (extremal_le_iff (r * k) r k _).mpr
  intro H _ hu hno
  exact edge_bound_at_threshold r k H hr hk hu hno

/-- The full maximum formula at `n = r*k`, obtained by perfect-partition averaging. -/
theorem formula_at_threshold (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    extremal (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm ?_ (max_lower_bound (r * k) r k hr hk (Nat.sub_le _ _))
  exact (le_of_eq (extremal_at_threshold r k hr hk)).trans (le_max_left _ _)

end Erdos1020.Bounds
