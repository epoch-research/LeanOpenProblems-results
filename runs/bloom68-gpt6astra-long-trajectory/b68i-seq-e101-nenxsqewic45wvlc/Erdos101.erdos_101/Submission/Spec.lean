import FormalConjecturesUtil

/-!
# Erdős Problem 101

*Reference:* [erdosproblems.com/101](https://www.erdosproblems.com/101)
-/

namespace Erdos101

open EuclideanGeometry Filter Asymptotics

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.
-/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/-- An explicit name for the set whose natural-number supremum is taken. -/
def candidateCounts (n : ℕ) : Set ℕ :=
  {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

lemma linesWithPointsFor_subset_image (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- In particular, `ncard` of this set is genuine finite cardinality. -/
theorem linesWithPointsFor_finite (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  ((hS.prod hS).image _).subset (linesWithPointsFor_subset_image k S)

/-- A bound valid for every `k`, without any no-five-collinear assumption. -/
theorem linesWithPointsFor_ncard_le_sq (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  calc
    (linesWithPointsFor k S).ncard ≤
        ((fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
      Set.ncard_le_ncard (linesWithPointsFor_subset_image k S) ((hS.prod hS).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hS.prod hS)
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- Any two distinct points on one of the counted lines determine that same line. -/
lemma affineSpan_pair_eq_of_mem_linesWithPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ {p, q} = L := by
  rcases hL.1 with ⟨a, ha, b, hb, hab, rfl⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

/-- Double-count distinct ordered pairs. Pairs belonging to different lines are disjoint.
No collinearity restriction on `S` is needed. -/
theorem linesWithPointsFor_pair_bound (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    k * (k - 1) * (linesWithPointsFor k S).ncard ≤ S.ncard * (S.ncard - 1) := by
  classical
  let T := (linesWithPointsFor_finite k hS).toFinset
  let P := fun L : AffineSubspace ℝ ℝ² =>
    (hS.subset (Set.inter_subset_right (s := (L : Set ℝ²)))).toFinset.offDiag
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ T) :
      (P L).card = k * (k - 1) := by
    have hk : ((L : Set ℝ²) ∩ S).ncard = k :=
      ((linesWithPointsFor_finite k hS).mem_toFinset.mp hL).2
    simp only [P, Finset.offDiag_card, ← Set.ncard_eq_toFinset_card, hk,
      Nat.mul_sub, Nat.mul_one]
  have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL M hM hLM
    apply Finset.disjoint_left.mpr
    intro pq hpL hpM
    have hpL' : pq.1 ∈ (L : Set ℝ²) ∩ S ∧
        pq.2 ∈ (L : Set ℝ²) ∩ S ∧ pq.1 ≠ pq.2 := by
      simpa only [P, Finset.mem_offDiag, Set.Finite.mem_toFinset] using hpL
    have hpM' : pq.1 ∈ (M : Set ℝ²) ∩ S ∧
        pq.2 ∈ (M : Set ℝ²) ∩ S ∧ pq.1 ≠ pq.2 := by
      simpa only [P, Finset.mem_offDiag, Set.Finite.mem_toFinset] using hpM
    have hLeq := affineSpan_pair_eq_of_mem_linesWithPointsFor
      ((linesWithPointsFor_finite k hS).mem_toFinset.mp hL)
      hpL'.1.1 hpL'.2.1.1 hpL'.2.2
    have hMeq := affineSpan_pair_eq_of_mem_linesWithPointsFor
      ((linesWithPointsFor_finite k hS).mem_toFinset.mp hM)
      hpM'.1.1 hpM'.2.1.1 hpM'.2.2
    exact hLM (hLeq.symm.trans hMeq)
  have hsub : T.biUnion P ⊆ hS.toFinset.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hpq
    have hpL' : pq.1 ∈ (L : Set ℝ²) ∩ S ∧
        pq.2 ∈ (L : Set ℝ²) ∩ S ∧ pq.1 ≠ pq.2 := by
      simpa only [P, Finset.mem_offDiag, Set.Finite.mem_toFinset] using hpL
    exact Finset.mem_offDiag.mpr
      ⟨hS.mem_toFinset.mpr hpL'.1.2, hS.mem_toFinset.mpr hpL'.2.1.2, hpL'.2.2⟩
  calc
    k * (k - 1) * (linesWithPointsFor k S).ncard = T.card * (k * (k - 1)) := by
      rw [Set.ncard_eq_toFinset_card _ (linesWithPointsFor_finite k hS)]
      exact Nat.mul_comm _ _
    _ = ∑ L ∈ T, (P L).card := (Finset.sum_const_nat hcard).symm
    _ = (T.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ hS.toFinset.offDiag.card := Finset.card_le_card hsub
    _ = S.ncard * (S.ncard - 1) := by
      rw [Finset.offDiag_card, ← Set.ncard_eq_toFinset_card S hS,
        Nat.mul_sub, Nat.mul_one]

/-- The classical elementary bound `12 t₄ ≤ n(n-1)`, with natural subtraction. -/
theorem twelve_mul_four_point_count_le {S : Set ℝ²} (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using linesWithPointsFor_pair_bound 4 hS

lemma candidateCounts_le_sq {n c : ℕ} (hc : c ∈ candidateCounts n) : c ≤ n ^ 2 := by
  rcases hc with ⟨S, hcard, hS, _, rfl⟩
  simpa [hcard] using linesWithPointsFor_ncard_le_sq 4 hS

/-- Essential before using `le_csSup` over `ℕ`. -/
theorem candidateCounts_bddAbove (n : ℕ) : BddAbove (candidateCounts n) :=
  ⟨n ^ 2, fun _ hc => candidateCounts_le_sq hc⟩

theorem candidateCounts_finite (n : ℕ) : (candidateCounts n).Finite :=
  (Set.finite_Iic (n ^ 2)).subset (fun _ hc => candidateCounts_le_sq hc)

/-- Every admissible configuration contributes a count at most the stated maximum. -/
theorem count_le_numLinesWithFourPointMax {n : ℕ} {S : Set ℝ²}
    (hcard : S.ncard = n) (hS : S.Finite) (hno5 : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax n := by
  exact le_csSup (candidateCounts_bddAbove n) ⟨S, hcard, hS, hno5, rfl⟩

/-- This proof also covers an empty candidate set: `csSup_le'` has no nonemptiness premise. -/
theorem numLinesWithFourPointMax_le_sq (n : ℕ) :
    numLinesWithFourPointMax n ≤ n ^ 2 := by
  exact csSup_le' (fun _ hc => candidateCounts_le_sq hc)

/-- Each candidate obeys the sharper ordered-pair bound. -/
lemma candidateCounts_twelve_mul_le {n c : ℕ} (hc : c ∈ candidateCounts n) :
    12 * c ≤ n * (n - 1) := by
  rcases hc with ⟨S, hcard, hS, _, rfl⟩
  simpa [hcard] using twelve_mul_four_point_count_le hS

lemma candidateCounts_le_pair_bound {n c : ℕ} (hc : c ∈ candidateCounts n) :
    c ≤ n * (n - 1) / 12 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  simpa [Nat.mul_comm] using candidateCounts_twelve_mul_le hc

/-- A uniform upper bound on the supremum, including the empty-candidate case. -/
theorem numLinesWithFourPointMax_le_pair_bound (n : ℕ) :
    numLinesWithFourPointMax n ≤ n * (n - 1) / 12 := by
  exact csSup_le' (fun _ hc => candidateCounts_le_pair_bound hc)

theorem twelve_mul_numLinesWithFourPointMax_le (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  have h := (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp
    (numLinesWithFourPointMax_le_pair_bound n)
  simpa [Nat.mul_comm] using h

theorem numLinesWithFourPointMax_eq_zero_of_candidates_empty {n : ℕ}
    (hC : candidateCounts n = ∅) : numLinesWithFourPointMax n = 0 := by
  change sSup (candidateCounts n) = 0
  rw [hC, csSup_empty]
  rfl

/-- If there is a candidate, the supremum is an attained finite maximum.
No existence assumption is silently needed for any of the upper bounds. -/
theorem numLinesWithFourPointMax_mem_candidates {n : ℕ}
    (hne : (candidateCounts n).Nonempty) :
    numLinesWithFourPointMax n ∈ candidateCounts n :=
  hne.csSup_mem (candidateCounts_finite n)

theorem numLinesWithFourPointMax_attained {n : ℕ}
    (hne : (candidateCounts n).Nonempty) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n := by
  rcases numLinesWithFourPointMax_mem_candidates hne with ⟨S, hcard, hS, hno5, hmax⟩
  exact ⟨S, hcard, hS, hno5, hmax⟩


/-- For a nonnegative real bound, bounding the natural-number supremum is
exactly the same as bounding every admissible configuration of that size.
The nonnegativity hypothesis also handles a possibly empty candidate set. -/
theorem numLinesWithFourPointMax_cast_le_iff {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (numLinesWithFourPointMax n : ℝ) ≤ B ↔
      ∀ S : Set ℝ², S.Finite → NonCollinearFor 5 S → S.ncard = n →
        ((linesWithPointsFor 4 S).ncard : ℝ) ≤ B := by
  constructor
  · intro h S hS hno5 hcard
    have hc : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
        (numLinesWithFourPointMax n : ℝ) := by
      exact_mod_cast count_le_numLinesWithFourPointMax hcard hS hno5
    exact hc.trans h
  · intro h
    by_cases hne : (candidateCounts n).Nonempty
    · obtain ⟨S, hcard, hS, hno5, hmax⟩ := numLinesWithFourPointMax_attained hne
      simpa only [hmax] using h S hS hno5 hcard
    · have hz := numLinesWithFourPointMax_eq_zero_of_candidates_empty
        (Set.not_nonempty_iff_eq_empty.mp hne)
      simpa only [hz, Nat.cast_zero] using hB

/-- A strict violation by the supremum has an actual configuration witness.
No nonemptiness assumption is necessary: an empty candidate set has supremum
zero and cannot strictly exceed the nonnegative bound. -/
theorem lt_numLinesWithFourPointMax_cast_iff {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    B < (numLinesWithFourPointMax n : ℝ) ↔
      ∃ S : Set ℝ², S.Finite ∧ NonCollinearFor 5 S ∧ S.ncard = n ∧
        B < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  classical
  rw [← not_le, numLinesWithFourPointMax_cast_le_iff hB]
  simp only [not_forall, exists_prop, not_le]

/-- Expanding little-o at `atTop : Filter ℕ` gives one natural threshold for
 each positive real epsilon. Both functions are nonnegative, so the norms in
 the definition of little-o become the displayed real quantities. -/
theorem isLittleO_iff_eventual_max_bound :
    (fun n : ℕ => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (numLinesWithFourPointMax n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  simp only [Asymptotics.isLittleO_iff, Filter.eventually_atTop,
    norm_pow, Real.norm_natCast]

/-- Exact uniform-configuration reformulation of little-o.

The threshold `N` depends only on `ε`, not on the configuration. The restriction
is `N ≤ S.ncard`, with `S.Finite` and the exact predicate `NonCollinearFor 5 S`.
All casts and the square on the right are in `ℝ`. -/
theorem isLittleO_iff_uniform_configuration_bound :
    (fun n : ℕ => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Set ℝ²,
        S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
          ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ) ^ 2 := by
  rw [isLittleO_iff_eventual_max_bound]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro S hS hno5 hlarge
    exact (numLinesWithFourPointMax_cast_le_iff
      (mul_nonneg hε.le (sq_nonneg (S.ncard : ℝ)))).mp
        (hN S.ncard hlarge) S hS hno5 rfl
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    apply (numLinesWithFourPointMax_cast_le_iff
      (mul_nonneg hε.le (sq_nonneg (n : ℝ)))).mpr
    intro S hS hno5 hcard
    subst n
    exact hN S hS hno5 hn

/-- The logical negation has one fixed positive epsilon and, for every natural
threshold, a finite no-five-collinear configuration above that threshold with a
*strictly larger* count. It does not assert a witness at every exact cardinality. -/
theorem not_uniform_configuration_bound_iff :
    (¬ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Set ℝ²,
      S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
        ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ) ^ 2) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
        S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
          ε * (S.ncard : ℝ) ^ 2 < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  classical
  simp only [not_forall, exists_prop, not_exists, not_le]

/-- Exact existence criterion for failure of the original-shaped little-o
statement, derived independently from the copied definitions. This is an
 equivalence only; no epsilon or counterexample configuration is asserted. -/
theorem not_isLittleO_iff_exists_arbitrarily_large_configuration :
    (¬ (fun n : ℕ => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ 2)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
        S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
          ε * (S.ncard : ℝ) ^ 2 < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  exact (not_congr isLittleO_iff_uniform_configuration_bound).trans
    not_uniform_configuration_bound_iff


/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
