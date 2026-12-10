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

/-- Every line counted by `linesWithPointsFor` is determined by a pair of points of `S`. -/
theorem linesWithPointsFor_subset_image (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- A finite point set determines only finitely many lines with exactly `k` points. -/
theorem linesWithPointsFor_finite (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  ((hS.prod hS).image _).subset (linesWithPointsFor_subset_image k S)

/-- A coarse bound obtained by counting ordered pairs of points. -/
theorem linesWithPointsFor_ncard_le_sq (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  calc
    _ ≤ ((fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
      Set.ncard_le_ncard (linesWithPointsFor_subset_image k S) ((hS.prod hS).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hS.prod hS)
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- The set of admissible four-point-line counts at a fixed cardinality is bounded above. -/
theorem fourPointLineCounts_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n ^ 2, ?_⟩
  rintro b ⟨S, hcard, hS, hNC, rfl⟩
  simpa [hcard] using linesWithPointsFor_ncard_le_sq 4 S hS

/-- Each admissible point set contributes a count no larger than the defining supremum. -/
theorem linesWithFourPoints_ncard_le_max (S : Set ℝ²) (hS : S.Finite)
    (hNC : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard := by
  apply le_csSup (fourPointLineCounts_bddAbove S.ncard)
  exact ⟨S, rfl, hS, hNC, rfl⟩

/-- The same coarse quadratic bound holds for the maximum, even if its indexing set is empty. -/
theorem numLinesWithFourPointMax_le_sq (n : ℕ) :
    numLinesWithFourPointMax n ≤ n ^ 2 := by
  unfold numLinesWithFourPointMax
  apply csSup_le'
  rintro b ⟨S, hcard, hS, hNC, rfl⟩
  simpa [hcard] using linesWithPointsFor_ncard_le_sq 4 S hS

/-- The supremum is zero or is attained by an admissible set. In particular, no nonemptiness
assumption on the family of admissible sets is needed. -/
theorem numLinesWithFourPointMax_eq_zero_or_attained (n : ℕ) :
    numLinesWithFourPointMax n = 0 ∨
      ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
        (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n := by
  classical
  let counts : Set ℕ := {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}
  by_cases hcounts : counts.Nonempty
  · right
    obtain ⟨S, hcard, hS, hNC, hmax⟩ :=
      Nat.sSup_mem hcounts (fourPointLineCounts_bddAbove n)
    exact ⟨S, hcard, hS, hNC, hmax⟩
  · left
    have hempty : counts = ∅ := Set.not_nonempty_iff_eq_empty.mp hcounts
    change sSup counts = 0
    simp [hempty]

/-- A nonnegative real bound on the maximum is equivalent to that bound on every admissible
set of the given cardinality. Nonnegativity also covers an empty indexing family. -/
theorem numLinesWithFourPointMax_le_real_iff (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (numLinesWithFourPointMax n : ℝ) ≤ b ↔
      ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor 5 S →
        ((linesWithPointsFor 4 S).ncard : ℝ) ≤ b := by
  constructor
  · intro hn S hcard hS hNC
    have hmax : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
        (numLinesWithFourPointMax S.ncard : ℝ) := by
      exact_mod_cast linesWithFourPoints_ncard_le_max S hS hNC
    rw [hcard] at hmax
    exact hmax.trans hn
  · intro h
    rcases numLinesWithFourPointMax_eq_zero_or_attained n with hzero |
      ⟨S, hcard, hS, hNC, hmax⟩
    · simpa [hzero] using hb
    · rw [← hmax]
      exact h S hcard hS hNC

/-- The target little-o assertion is exactly a uniform ε–N estimate on individual finite
point sets with no five collinear points. -/
theorem numLinesWithFourPointMax_isLittleO_iff_uniform :
    ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Set ℝ²,
      S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
      ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ) ^ 2 := by
  constructor
  · intro ho ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.bound hε)
    refine ⟨N, ?_⟩
    intro S hS hNC hcard
    have hmax : (numLinesWithFourPointMax S.ncard : ℝ) ≤
        ε * (S.ncard : ℝ) ^ 2 := by
      simpa [Real.norm_eq_abs] using hN S.ncard hcard
    exact (numLinesWithFourPointMax_le_real_iff S.ncard
      (mul_nonneg hε.le (sq_nonneg _))).mp hmax S rfl hS hNC
  · intro h
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro n hn
    have hmax : (numLinesWithFourPointMax n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      apply (numLinesWithFourPointMax_le_real_iff n
        (mul_nonneg hε.le (sq_nonneg _))).mpr
      intro S hcard hS hNC
      have hcardN : N ≤ S.ncard := by simpa only [hcard] using hn
      simpa only [hcard] using hN S hS hNC hcardN
    simpa [Real.norm_eq_abs] using hmax

/-- Arbitrarily large admissible sets with a fixed positive quadratic density of four-point
lines contradict the target little-o assertion. -/
theorem disproof_from_dense_family
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
      S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
      c * (S.ncard : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 S).ncard : ℝ)) :
    ¬ ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ) ^ 2)) := by
  rcases h with ⟨c, hc, hfam⟩
  intro ho
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.bound (show 0 < c / 2 by linarith))
  obtain ⟨S, hS, hNC, hcard, hlo⟩ := hfam (max N 1)
  have hNle : N ≤ S.ncard := (le_max_left N 1).trans hcard
  have hpos : 0 < S.ncard := by omega
  have hposR : 0 < (S.ncard : ℝ) := by exact_mod_cast hpos
  have hb : (numLinesWithFourPointMax S.ncard : ℝ) ≤
      c / 2 * (S.ncard : ℝ) ^ 2 := by
    simpa [Real.norm_eq_abs] using hN S.ncard hNle
  have hmax : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
      (numLinesWithFourPointMax S.ncard : ℝ) := by
    exact_mod_cast linesWithFourPoints_ncard_le_max S hS hNC
  have hsquare : 0 < (S.ncard : ℝ) ^ 2 := sq_pos_of_pos hposR
  nlinarith

/-- Failure of the target little-o assertion is equivalent to a fixed positive quadratic
four-point-line density on arbitrarily large admissible finite point sets. -/
theorem not_isLittleO_iff_dense_family :
    (¬ ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ) ^ 2))) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
      S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
      c * (S.ncard : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 S).ncard : ℝ) := by
  classical
  constructor
  · intro h
    rw [numLinesWithFourPointMax_isLittleO_iff_uniform] at h
    push Not at h
    rcases h with ⟨c, hc, hfam⟩
    refine ⟨c, hc, ?_⟩
    intro N
    obtain ⟨S, hS, hNC, hcard, hcount⟩ := hfam N
    exact ⟨S, hS, hNC, hcard, hcount.le⟩
  · exact disproof_from_dense_family

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
