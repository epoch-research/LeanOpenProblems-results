import FormalConjecturesUtil

/-!
# Counting finite families of lines

Distinct affine lines cannot share an ordered pair of distinct points. Counting the
pairwise disjoint off-diagonals of their intersections with a finite point set gives
a bound on the number of lines containing exactly `k` points. All results are generic
over a division ring and an affine space; in particular they apply to the real plane.

The hypotheses that lines are spans of distinct points do not require those generating
points to belong to the point set. Both `Finset` and finite `Set` interfaces are provided.
-/

namespace Erdos101.Counting

open scoped BigOperators

open Classical in
/-- Convert a filtered finset cardinality to the cardinality of a set intersection. -/
theorem card_filter_mem_eq_ncard_inter {P : Type*} (S : Finset P) (T : Set P) :
    (S.filter fun p => p ∈ T).card = (T ∩ (S : Set P)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

section AffineSpace

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P]

/-- Two spans of pairs that contain the same two distinct points are equal. -/
theorem line_eq_of_two_mem {L M : AffineSubspace K P}
    (hL : ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hM : ∃ a b : P, a ≠ b ∧ M = affineSpan K ({a, b} : Set P))
    {p q : P} (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M)
    (hpq : p ≠ q) : L = M := by
  rcases hL with ⟨a, b, _, rfl⟩
  rcases hM with ⟨c, d, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hpq)

/-- The ordered distinct pairs contributed by different lines are disjoint. -/
theorem pair_count_bound (S : Finset P) (ℒ : Finset (AffineSubspace K P))
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P)) :
    (∑ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard *
      (((L : Set P) ∩ (S : Set P)).ncard - 1)) ≤ S.card * (S.card - 1) := by
  classical
  let T : AffineSubspace K P → Finset P := fun L => S.filter fun p => p ∈ L
  have hdisj : (ℒ : Set (AffineSubspace K P)).PairwiseDisjoint
      (fun L => (T L).offDiag) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro pq hpqL hpqM
    rcases Finset.mem_offDiag.mp hpqL with ⟨hpL, hqL, hpq⟩
    rcases Finset.mem_offDiag.mp hpqM with ⟨hpM, hqM, _⟩
    exact hne (line_eq_of_two_mem (hline L hL) (hline M hM)
      (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hqL).2
      (Finset.mem_filter.mp hpM).2 (Finset.mem_filter.mp hqM).2 hpq)
  have hsubset : ℒ.biUnion (fun L => (T L).offDiag) ⊆ S.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨L, _, hpqL⟩
    exact Finset.offDiag_mono (Finset.filter_subset _ S) hpqL
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at hle
  have hT (L : AffineSubspace K P) :
      (T L).card = ((L : Set P) ∩ (S : Set P)).ncard :=
    card_filter_mem_eq_ncard_inter S (L : Set P)
  simpa only [Finset.offDiag_card, ← Nat.mul_sub_one, hT] using hle

/-- A family of lines containing exactly `k` points of `S` uses `k * (k - 1)`
ordered distinct pairs per line. No lower bound on `k` is needed. -/
theorem line_count_bound (S : Finset P) (ℒ : Finset (AffineSubspace K P)) (k : ℕ)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard = k) :
    k * (k - 1) * ℒ.card ≤ S.card * (S.card - 1) := by
  have hsum : (∑ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard *
      (((L : Set P) ∩ (S : Set P)).ncard - 1)) = ℒ.card * (k * (k - 1)) := by
    apply Finset.sum_const_nat
    intro L hL
    rw [hcard L hL]
  have hle := pair_count_bound S ℒ hline
  rw [hsum] at hle
  simpa only [Nat.mul_comm] using hle

/-- In particular, four-point lines use twelve ordered distinct pairs each. -/
theorem four_point_line_count_bound (S : Finset P) (ℒ : Finset (AffineSubspace K P))
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard = 4) :
    12 * ℒ.card ≤ S.card * (S.card - 1) := by
  simpa using line_count_bound S ℒ 4 hline hcard

/-- Finite-set version of `line_count_bound`, with `Set.ncard` throughout. -/
theorem line_count_bound_of_finite (S : Set P) (ℒ : Set (AffineSubspace K P))
    (hS : S.Finite) (hℒ : ℒ.Finite) (k : ℕ)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ S).ncard = k) :
    k * (k - 1) * ℒ.ncard ≤ S.ncard * (S.ncard - 1) := by
  have hline' : ∀ L ∈ hℒ.toFinset,
      ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P) := by
    simpa only [Set.Finite.mem_toFinset] using hline
  have hcard' : ∀ L ∈ hℒ.toFinset,
      ((L : Set P) ∩ (hS.toFinset : Set P)).ncard = k := by
    simpa only [Set.Finite.mem_toFinset, Set.Finite.coe_toFinset] using hcard
  simpa only [← Set.ncard_eq_toFinset_card] using
    line_count_bound hS.toFinset hℒ.toFinset k hline' hcard'

/-- Finite-set version of the bound for four-point lines. -/
theorem four_point_line_count_bound_of_finite (S : Set P) (ℒ : Set (AffineSubspace K P))
    (hS : S.Finite) (hℒ : ℒ.Finite)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ S).ncard = 4) :
    12 * ℒ.ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using line_count_bound_of_finite S ℒ hS hℒ 4 hline hcard

open Classical in
/-- Through a fixed point of `S`, each `k`-point line uses `k - 1` different
points of `S` other than the fixed point. -/
theorem point_incidence_bound (S : Finset P) (ℒ : Finset (AffineSubspace K P)) (k : ℕ)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard = k)
    {p : P} (hp : p ∈ S) :
    (k - 1) * (ℒ.filter fun L => p ∈ L).card ≤ S.card - 1 := by
  let I := ℒ.filter fun L => p ∈ L
  let T : AffineSubspace K P → Finset P :=
    fun L => (S.filter fun q => q ∈ L).erase p
  have hdisj : (I : Set (AffineSubspace K P)).PairwiseDisjoint T := by
    intro L hL M hM hne
    rcases Finset.mem_filter.mp hL with ⟨hLℒ, hpL⟩
    rcases Finset.mem_filter.mp hM with ⟨hMℒ, hpM⟩
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    rcases Finset.mem_erase.mp hqL with ⟨hqp, hqL⟩
    rcases Finset.mem_erase.mp hqM with ⟨_, hqM⟩
    exact hne (line_eq_of_two_mem (hline L hLℒ) (hline M hMℒ)
      hpL (Finset.mem_filter.mp hqL).2 hpM (Finset.mem_filter.mp hqM).2 hqp.symm)
  have hsubset : I.biUnion T ⊆ S.erase p := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨L, _, hqL⟩
    exact Finset.erase_subset_erase p (Finset.filter_subset _ S) hqL
  have hT : ∀ L ∈ I, (T L).card = k - 1 := by
    intro L hL
    rcases Finset.mem_filter.mp hL with ⟨hLℒ, hpL⟩
    have hpL' : p ∈ S.filter fun q => q ∈ L := Finset.mem_filter.mpr ⟨hp, hpL⟩
    change ((S.filter fun q => q ∈ L).erase p).card = k - 1
    rw [Finset.card_erase_of_mem hpL']
    have hc : (S.filter fun q => q ∈ L).card = k :=
      (card_filter_mem_eq_ncard_inter S (L : Set P)).trans (hcard L hLℒ)
    rw [hc]
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hT,
    Finset.card_erase_of_mem hp] at hle
  simpa only [Nat.mul_comm] using hle

open Classical in
/-- The point-incidence bound for four-point lines. -/
theorem four_point_incidence_bound (S : Finset P) (ℒ : Finset (AffineSubspace K P))
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ (S : Set P)).ncard = 4)
    {p : P} (hp : p ∈ S) :
    3 * (ℒ.filter fun L => p ∈ L).card ≤ S.card - 1 := by
  simpa using point_incidence_bound S ℒ 4 hline hcard hp

/-- Finite-set version of the point-incidence bound. -/
theorem point_incidence_bound_of_finite (S : Set P) (ℒ : Set (AffineSubspace K P))
    (hS : S.Finite) (hℒ : ℒ.Finite) (k : ℕ)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ S).ncard = k)
    {p : P} (hp : p ∈ S) :
    (k - 1) * {L ∈ ℒ | p ∈ L}.ncard ≤ S.ncard - 1 := by
  have hline' : ∀ L ∈ hℒ.toFinset,
      ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P) := by
    simpa only [Set.Finite.mem_toFinset] using hline
  have hcard' : ∀ L ∈ hℒ.toFinset,
      ((L : Set P) ∩ (hS.toFinset : Set P)).ncard = k := by
    simpa only [Set.Finite.mem_toFinset, Set.Finite.coe_toFinset] using hcard
  have hp' : p ∈ hS.toFinset := hS.mem_toFinset.mpr hp
  simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Set.Finite.mem_toFinset,
    Set.Finite.coe_toFinset] using
    point_incidence_bound hS.toFinset hℒ.toFinset k hline' hcard' hp'

/-- Finite-set point-incidence bound for four-point lines. -/
theorem four_point_incidence_bound_of_finite (S : Set P) (ℒ : Set (AffineSubspace K P))
    (hS : S.Finite) (hℒ : ℒ.Finite)
    (hline : ∀ L ∈ ℒ, ∃ a b : P, a ≠ b ∧ L = affineSpan K ({a, b} : Set P))
    (hcard : ∀ L ∈ ℒ, ((L : Set P) ∩ S).ncard = 4)
    {p : P} (hp : p ∈ S) :
    3 * {L ∈ ℒ | p ∈ L}.ncard ≤ S.ncard - 1 := by
  simpa using point_incidence_bound_of_finite S ℒ hS hℒ 4 hline hcard hp

end AffineSpace

end Erdos101.Counting
