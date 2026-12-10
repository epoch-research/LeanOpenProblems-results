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

/-- A finite point set determines only finitely many of the counted lines. -/
theorem linesWithPointsFor_finite (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  apply ((hS.prod hS).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- Any two distinct points on a counted line determine that same line. -/
theorem affineSpan_pair_eq_of_mem_linesWithPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ {p, q} = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

/-- Count ordered pairs of distinct points on each line. Pairs belonging to different
counted lines are disjoint, so their total is at most the number of pairs in `S`. -/
theorem linesWithPointsFor_pair_bound (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    k * (k - 1) * (linesWithPointsFor k S).ncard ≤ S.ncard * (S.ncard - 1) := by
  classical
  let lines := (linesWithPointsFor_finite k S hS).toFinset
  let pointsOn (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
    (hS.subset (Set.inter_subset_right (s := (L : Set ℝ²)))).toFinset
  have hdisj : (lines : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (pointsOn L).offDiag) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro pq hpqL hpqM
    obtain ⟨hpL, hqL, hpq⟩ := Finset.mem_offDiag.mp hpqL
    obtain ⟨hpM, hqM, _⟩ := Finset.mem_offDiag.mp hpqM
    have hpL' : pq.1 ∈ (L : Set ℝ²) ∩ S := by simpa [pointsOn] using hpL
    have hqL' : pq.2 ∈ (L : Set ℝ²) ∩ S := by simpa [pointsOn] using hqL
    have hpM' : pq.1 ∈ (M : Set ℝ²) ∩ S := by simpa [pointsOn] using hpM
    have hqM' : pq.2 ∈ (M : Set ℝ²) ∩ S := by simpa [pointsOn] using hqM
    have hL' : L ∈ linesWithPointsFor k S := by simpa [lines] using hL
    have hM' : M ∈ linesWithPointsFor k S := by simpa [lines] using hM
    exact hne ((affineSpan_pair_eq_of_mem_linesWithPointsFor hL' hpL'.1 hqL'.1 hpq).symm.trans
      (affineSpan_pair_eq_of_mem_linesWithPointsFor hM' hpM'.1 hqM'.1 hpq))
  have hcard : ∀ L ∈ lines, ((pointsOn L).offDiag).card = k * (k - 1) := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor k S := by simpa [lines] using hL
    rw [Finset.offDiag_card, ← Set.ncard_eq_toFinset_card _
      (hS.subset (Set.inter_subset_right (s := (L : Set ℝ²)))), hL'.2, Nat.mul_sub_one]
  have hsub : (lines.biUnion fun L => (pointsOn L).offDiag) ⊆ hS.toFinset.offDiag := by
    apply Finset.biUnion_subset.mpr
    intro L _
    apply Finset.offDiag_mono
    exact Set.Finite.toFinset_subset_toFinset.mpr Set.inter_subset_right
  calc
    k * (k - 1) * (linesWithPointsFor k S).ncard = lines.card * (k * (k - 1)) := by
      rw [Set.ncard_eq_toFinset_card _ (linesWithPointsFor_finite k S hS)]
      exact Nat.mul_comm _ _
    _ = (lines.biUnion fun L => (pointsOn L).offDiag).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hcard]
    _ ≤ hS.toFinset.offDiag.card := Finset.card_le_card hsub
    _ = S.ncard * (S.ncard - 1) := by
      rw [Finset.offDiag_card, ← Set.ncard_eq_toFinset_card S hS, Nat.mul_sub_one]

/-- In particular, every four-point line accounts for twelve ordered pairs. -/
theorem linesWithFourPoints_pair_bound (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using linesWithPointsFor_pair_bound 4 S hS

/-- Equivalently, every four-point line accounts for six unordered pairs. -/
theorem linesWithFourPoints_choose_bound (S : Set ℝ²) (hS : S.Finite) :
    6 * (linesWithPointsFor 4 S).ncard ≤ S.ncard.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have h := linesWithFourPoints_pair_bound S hS
  omega

/-- The candidates in the natural-number supremum are bounded, even by the pair bound. -/
theorem numLinesWithFourPointMax_candidates_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n * (n - 1) / 12, ?_⟩
  rintro m ⟨S, hcard, hfin, _, rfl⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 12)]
  simpa [hcard, Nat.mul_comm] using linesWithFourPoints_pair_bound S hfin

/-- Each admissible configuration is bounded by the natural-number supremum. -/
theorem linesWithFourPoints_le_numLinesWithFourPointMax (n : ℕ) (S : Set ℝ²)
    (hcard : S.ncard = n) (hfin : S.Finite) (hno5 : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax n := by
  exact le_csSup (numLinesWithFourPointMax_candidates_bddAbove n)
    ⟨S, hcard, hfin, hno5, rfl⟩

/-- The sharp pair-counting upper bound for the maximum, with natural-number division. -/
theorem numLinesWithFourPointMax_le_pair_bound (n : ℕ) :
    numLinesWithFourPointMax n ≤ n * (n - 1) / 12 := by
  apply csSup_le'
  rintro m ⟨S, hcard, hfin, _, rfl⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 12)]
  simpa [hcard, Nat.mul_comm] using linesWithFourPoints_pair_bound S hfin

/-- The denominator-free version of the bound on the maximum. -/
theorem numLinesWithFourPointMax_pair_bound (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  have h := (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp
    (numLinesWithFourPointMax_le_pair_bound n)
  simpa [Nat.mul_comm] using h

/-- The unordered-pair version of the bound on the maximum. -/
theorem numLinesWithFourPointMax_choose_bound (n : ℕ) :
    6 * numLinesWithFourPointMax n ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have h := numLinesWithFourPointMax_pair_bound n
  omega

private def parabolaPoint (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t^2]

private theorem parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro x y h
  exact congrArg (fun p : ℝ² => p 0) h

private theorem parabolaPoint_mem_line {x y z : ℝ}
    (hz : parabolaPoint z ∈ affineSpan ℝ {parabolaPoint x, parabolaPoint y}) :
    z = x ∨ z = y := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have h0 := congrArg (fun p : ℝ² => p 0) ht
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  simp [AffineMap.lineMap_apply, parabolaPoint] at h0 h1
  have hf : (z - x) * (z - y) = 0 := by
    calc
      (z - x) * (z - y) =
          (z^2 - (t*(y^2-x^2)+x^2)) - (x+y)*(z-(t*(y-x)+x)) := by ring
      _ = 0 := by rw [h0, h1]; ring
  simpa only [sub_eq_zero] using mul_eq_zero.mp hf

/-- There are admissible point sets of every finite cardinality: take points on a parabola. -/
theorem exists_admissible_set (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S := by
  let f : Fin n → ℝ² := fun i => parabolaPoint (i : ℝ)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast parabolaPoint_injective hij
  refine ⟨Set.range f, ?_, Set.finite_range f, ?_⟩
  · simp [Set.ncard_range_of_injective hf]
  · intro A hA hfin hcard hcol
    obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard hfin).mp (by omega : 1 < A.ncard)
    obtain ⟨i, hi⟩ := hA hp
    obtain ⟨j, hj⟩ := hA hq
    have hsub : A ⊆ {p, q} := by
      intro r hr
      obtain ⟨k, hk⟩ := hA hr
      have hline := hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq
      rw [← hi, ← hj, ← hk] at hline
      rcases parabolaPoint_mem_line hline with he | he
      · apply Set.mem_insert_iff.mpr
        left
        rw [← hk, ← hi]
        exact congrArg parabolaPoint he
      · apply Set.mem_insert_iff.mpr
        right
        apply Set.mem_singleton_iff.mpr
        rw [← hk, ← hj]
        exact congrArg parabolaPoint he
    have hb := Set.ncard_le_ncard hsub
    have hpqcard : ({p, q} : Set ℝ²).ncard = 2 := by simp [hpq]
    omega

/-- If an admissible configuration exists, the bounded natural supremum is attained. -/
theorem numLinesWithFourPointMax_attained_of_nonempty (n : ℕ)
    (h : ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n := by
  obtain ⟨S, hcard, hfin, hno5⟩ := h
  obtain ⟨T, hc, hf, hn, he⟩ := Nat.sSup_mem
    (show {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}.Nonempty from
      ⟨_, S, hcard, hfin, hno5, rfl⟩)
    (numLinesWithFourPointMax_candidates_bddAbove n)
  exact ⟨T, hc, hf, hn, he⟩

/-- The extremal number is an attained maximum, not merely a supremum. -/
theorem numLinesWithFourPointMax_attained (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n :=
  numLinesWithFourPointMax_attained_of_nonempty n (exists_admissible_set n)

/-- A nonnegative real upper bound for all candidates also bounds the maximum. -/
theorem numLinesWithFourPointMax_real_le (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor 5 S →
      ((linesWithPointsFor 4 S).ncard : ℝ) ≤ B) :
    (numLinesWithFourPointMax n : ℝ) ≤ B := by
  by_cases hex : ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S
  · obtain ⟨S, hc, hf, hn, he⟩ := numLinesWithFourPointMax_attained_of_nonempty n hex
    simpa only [he] using h S hc hf hn
  · have hm : numLinesWithFourPointMax n = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply csSup_le'
      rintro m ⟨S, hc, hf, hn, rfl⟩
      exact (hex ⟨S, hc, hf, hn⟩).elim
    simpa only [hm, Nat.cast_zero] using hB

/-- The little-o expression is equivalent to a bound uniform over all admissible
configurations of each sufficiently large cardinality. -/
theorem numLinesWithFourPointMax_isLittleO_iff_uniform :
    ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor 5 S →
          ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (n : ℝ)^2 := by
  simp only [Asymptotics.isLittleO_iff, Filter.eventually_atTop,
    Real.norm_eq_abs, Nat.abs_cast, abs_sq]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h hε
    refine ⟨N, fun n hn S hc hf hno5 => ?_⟩
    exact (Nat.cast_le.mpr
      (linesWithFourPoints_le_numLinesWithFourPointMax n S hc hf hno5)).trans (hN n hn)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact numLinesWithFourPointMax_real_le n _ (mul_nonneg hε.le (sq_nonneg _)) (hN n hn)

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
