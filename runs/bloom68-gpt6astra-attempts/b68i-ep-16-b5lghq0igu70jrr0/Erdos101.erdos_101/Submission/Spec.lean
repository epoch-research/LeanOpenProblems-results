import FormalConjecturesUtil
import Submission.AffineWeb
import Submission.DensityIncrement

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

/- ## Finite counting and equivalent formulations -/

abbrev ExtremalLittleO : Prop :=
  (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)

theorem mem_linesWithPointsFor (k : ℕ) (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ linesWithPointsFor k S ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
      ((L : Set ℝ²) ∩ S).ncard = k := by
  simp [linesWithPointsFor]

theorem lines_subset_pair_image (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
  rintro L ⟨⟨p, hp, q, hq, _, hL⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, hL⟩

theorem lines_finite (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  ((hS.prod hS).image _).subset (lines_subset_pair_image k S)

theorem intersection_finite (S : Set ℝ²) (hS : S.Finite)
    (L : AffineSubspace ℝ ℝ²) : ((L : Set ℝ²) ∩ S).Finite :=
  hS.subset Set.inter_subset_right

/-- Any two distinct points on a determined line span that same line. -/
theorem span_pair_eq_of_mem {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ {p, q} = L := by
  rcases hL with ⟨⟨a, _, b, _, _, rfl⟩, _⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

/-- Distinct determined lines have at most one common point. -/
theorem distinct_lines_inter_subsingleton {k m : ℕ} {S T : Set ℝ²}
    {L M : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    (hM : M ∈ linesWithPointsFor m T) (hLM : L ≠ M) :
    ((L : Set ℝ²) ∩ (M : Set ℝ²)).Subsingleton := by
  rintro p ⟨hpL, hpM⟩ q ⟨hqL, hqM⟩
  by_contra hpq
  exact hLM ((span_pair_eq_of_mem hL hpL hqL hpq).symm.trans
    (span_pair_eq_of_mem hM hpM hqM hpq))

/-- Explicit injectivity of forgetting the line from an incident ordered distinct pair. -/
theorem line_pair_projection_injOn (k : ℕ) (S : Set ℝ²) :
    Set.InjOn (fun t : AffineSubspace ℝ ℝ² × (ℝ² × ℝ²) => t.2)
      {t | t.1 ∈ linesWithPointsFor k S ∧
        t.2 ∈ ((t.1 : Set ℝ²) ∩ S).offDiag} := by
  intro x hx y hy hxy
  change x.2 = y.2 at hxy
  apply Prod.ext _ hxy
  have hL := span_pair_eq_of_mem hx.1 hx.2.1.1 hx.2.2.1.1 hx.2.2.2
  have hM := span_pair_eq_of_mem hy.1 hy.2.1.1 hy.2.2.1.1 hy.2.2.2
  rw [hxy] at hL
  exact hL.symm.trans hM

/-- The ordered distinct pairs belonging to two different lines are disjoint. -/
theorem line_pairs_disjoint {k : ℕ} {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) (hM : M ∈ linesWithPointsFor k S)
    (hLM : L ≠ M) :
    Disjoint (((L : Set ℝ²) ∩ S).offDiag) (((M : Set ℝ²) ∩ S).offDiag) := by
  apply Set.disjoint_left.mpr
  intro pq hpL hpM
  exact hpL.2.2 (distinct_lines_inter_subsingleton hL hM hLM
    ⟨hpL.1.1, hpM.1.1⟩ ⟨hpL.2.1.1, hpM.2.1.1⟩)

/-- Ordered-pair counting. This even holds for `k = 0, 1`, with zero left side.
No non-collinearity hypothesis is needed. -/
theorem lines_pair_counting_bound (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    k * (k - 1) * (linesWithPointsFor k S).ncard ≤ S.ncard * (S.ncard - 1) := by
  classical
  let T := (lines_finite k S hS).toFinset
  let P := fun L : AffineSubspace ℝ ℝ² => (intersection_finite S hS L).toFinset.offDiag
  have hd : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL M hM hLM
    apply Finset.disjoint_left.mpr
    intro pq hpL hpM
    have hLp : pq ∈ ((L : Set ℝ²) ∩ S).offDiag := by simpa [P] using hpL
    have hMp : pq ∈ ((M : Set ℝ²) ∩ S).offDiag := by simpa [P] using hpM
    exact Set.disjoint_left.mp (line_pairs_disjoint
      (by simpa [T] using hL) (by simpa [T] using hM) hLM) hLp hMp
  have hsub : T.biUnion P ⊆ hS.toFinset.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hp⟩ := Finset.mem_biUnion.mp hpq
    have hm : pq ∈ ((L : Set ℝ²) ∩ S).offDiag := by simpa [P] using hp
    simpa only [Finset.mem_offDiag, Set.Finite.mem_toFinset] using
      (show pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 from ⟨hm.1.2, hm.2.1.2, hm.2.2⟩)
  have hc : ∀ L ∈ T, (P L).card = k * (k - 1) := by
    intro L hL
    have hmem : L ∈ linesWithPointsFor k S := by simpa [T] using hL
    dsimp only [P]
    rw [Finset.offDiag_card,
      ← Set.ncard_eq_toFinset_card _ (intersection_finite S hS L), hmem.2, Nat.mul_sub_one]
  calc
    k * (k - 1) * (linesWithPointsFor k S).ncard = T.card * (k * (k - 1)) := by
      rw [Set.ncard_eq_toFinset_card _ (lines_finite k S hS)]
      exact Nat.mul_comm _ _
    _ = (T.biUnion P).card :=
      ((Finset.card_biUnion hd).trans (Finset.sum_const_nat hc)).symm
    _ ≤ hS.toFinset.offDiag.card := Finset.card_le_card hsub
    _ = S.ncard * (S.ncard - 1) := by
      rw [Finset.offDiag_card, ← Set.ncard_eq_toFinset_card S hS, Nat.mul_sub_one]

/-- In particular, each four-point line consumes twelve ordered distinct pairs. -/
theorem twelve_mul_four_lines_le (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using lines_pair_counting_bound 4 S hS

/-- A coarse bound, also useful for the boundedness of the supremum. -/
theorem lines_ncard_le_square (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  calc
    (linesWithPointsFor k S).ncard ≤
        ((fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
      Set.ncard_le_ncard (lines_subset_pair_image k S) ((hS.prod hS).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hS.prod hS)
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- The natural numbers actually realized by admissible configurations of size `n`. -/
noncomputable def feasibleCounts (n : ℕ) : Set ℕ :=
  {m | ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
    (linesWithPointsFor 4 S).ncard = m}

theorem max_eq_sSup (n : ℕ) :
    numLinesWithFourPointMax n = sSup (feasibleCounts n) := by
  simp [numLinesWithFourPointMax, feasibleCounts, and_left_comm]

theorem feasibleCounts_bddAbove (n : ℕ) : BddAbove (feasibleCounts n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro m ⟨S, hcard, hfin, _, rfl⟩
  simpa [hcard] using lines_ncard_le_square 4 S hfin

theorem feasibleCounts_nonempty_iff (n : ℕ) :
    (feasibleCounts n).Nonempty ↔
      ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S := by
  constructor
  · rintro ⟨m, S, hcard, hfin, hnc, _⟩
    exact ⟨S, hcard, hfin, hnc⟩
  · rintro ⟨S, hcard, hfin, hnc⟩
    exact ⟨_, S, hcard, hfin, hnc, rfl⟩

/-- The empty configuration is admissible; this handles the `n = 0` edge case. -/
theorem empty_nonCollinearFor : NonCollinearFor 5 (∅ : Set ℝ²) := by
  intro A hA _ hcard
  have hAempty : A = ∅ := Set.subset_empty_iff.mp hA
  simp [hAempty] at hcard

theorem linesWithPointsFor_empty (k : ℕ) :
    linesWithPointsFor k (∅ : Set ℝ²) = ∅ := by
  ext L
  simp [linesWithPointsFor]

theorem zero_mem_feasibleCounts_zero : 0 ∈ feasibleCounts 0 := by
  exact ⟨∅, by simp, Set.finite_empty, empty_nonCollinearFor,
    by simp [linesWithPointsFor_empty]⟩

/-- Conditional attainment: a nonempty bounded set of natural numbers contains its supremum.
No existence of a configuration of each size is assumed silently. -/
theorem max_attained_of_nonempty (n : ℕ) (hne : (feasibleCounts n).Nonempty) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n := by
  rw [max_eq_sSup]
  exact Nat.sSup_mem hne (feasibleCounts_bddAbove n)

/-- A version of conditional attainment phrased directly in terms of feasibility. -/
theorem max_attained_of_feasible (n : ℕ)
    (h : ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n :=
  max_attained_of_nonempty n ((feasibleCounts_nonempty_iff n).mpr h)

/-- If there are no feasible counts, the natural-number supremum is zero. -/
theorem max_eq_zero_of_empty (n : ℕ) (h : feasibleCounts n = ∅) :
    numLinesWithFourPointMax n = 0 := by
  rw [max_eq_sSup, h]
  exact csSup_empty

theorem four_lines_le_max (S : Set ℝ²) (hS : S.Finite) (hnc : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard := by
  rw [max_eq_sSup]
  exact le_csSup (feasibleCounts_bddAbove S.ncard) ⟨S, rfl, hS, hnc, rfl⟩

/-- The factor-12 estimate also bounds the supremum, including the empty-feasible-set case. -/
theorem twelve_mul_max_le (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  by_cases hne : (feasibleCounts n).Nonempty
  · obtain ⟨S, hcard, hfin, _, hmax⟩ := max_attained_of_nonempty n hne
    simpa only [hcard, hmax] using twelve_mul_four_lines_le S hfin
  · rw [max_eq_zero_of_empty n (Set.not_nonempty_iff_eq_empty.mp hne)]
    simp

theorem max_zero : numLinesWithFourPointMax 0 = 0 := by
  have h := twelve_mul_max_le 0
  omega

/-- For a nonnegative real bound, bounding the supremum is exactly bounding every
admissible configuration. This equivalence does not require a feasibility assumption. -/
theorem max_cast_le_iff (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (numLinesWithFourPointMax n : ℝ) ≤ B ↔
      ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor 5 S →
        ((linesWithPointsFor 4 S).ncard : ℝ) ≤ B := by
  constructor
  · intro h S hcard hfin hnc
    have hle : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
        (numLinesWithFourPointMax S.ncard : ℝ) := by
      exact_mod_cast four_lines_le_max S hfin hnc
    exact hle.trans (by simpa only [hcard] using h)
  · intro h
    by_cases hne : (feasibleCounts n).Nonempty
    · obtain ⟨S, hcard, hfin, hnc, hmax⟩ := max_attained_of_nonempty n hne
      simpa only [hmax] using h S hcard hfin hnc
    · rw [max_eq_zero_of_empty n (Set.not_nonempty_iff_eq_empty.mp hne)]
      simpa using hB

/-- Expanding little-o for this nonnegative sequence. -/
theorem statement_iff_max_epsilon : ExtremalLittleO ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (numLinesWithFourPointMax n : ℝ) ≤ ε * (n : ℝ)^2 := by
  simp [ExtremalLittleO, Asymptotics.isLittleO_iff, Filter.eventually_atTop]

/-- The conjectural target is equivalent to a *uniform* epsilon bound over all
admissible finite point sets. This proves an equivalence, not either side. -/
theorem statement_iff_uniform_epsilon : ExtremalLittleO ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Set ℝ²,
      S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
      ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ)^2 := by
  rw [statement_iff_max_epsilon]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro S hfin hnc hcard
    exact (max_cast_le_iff S.ncard _ (mul_nonneg hε.le (sq_nonneg _))).mp
      (hN S.ncard hcard) S rfl hfin hnc
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    apply (max_cast_le_iff n _ (mul_nonneg hε.le (sq_nonneg _))).mpr
    intro S hcard hfin hnc
    have hlarge : N ≤ S.ncard := by simpa only [hcard] using hn
    simpa only [hcard] using hN S hfin hnc hlarge


/- Auxiliary feasibility and attainment results. -/



/-- The standard real parabola, regarded as a curve in the Euclidean plane. -/
noncomputable def parabolaPoint (t : ℝ) : ℝ² := !₂[t, t ^ 2]

@[simp] theorem parabolaPoint_zero (t : ℝ) : parabolaPoint t 0 = t := rfl

@[simp] theorem parabolaPoint_one (t : ℝ) : parabolaPoint t 1 = t ^ 2 := rfl

theorem parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro s t h
  exact congrArg (fun p : ℝ² => p 0) h

/-- Collinearity forces the two-dimensional difference determinant to vanish. -/
theorem collinear_det_eq_zero {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (show p ∈ ({p, q, r} : Set ℝ²) by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Exact algebraic factorization of the determinant of three parabola points. -/
theorem parabola_determinant (a b c : ℝ) :
    (parabolaPoint b 0 - parabolaPoint a 0) *
        (parabolaPoint c 1 - parabolaPoint a 1) -
      (parabolaPoint b 1 - parabolaPoint a 1) *
        (parabolaPoint c 0 - parabolaPoint a 0) =
      (b - a) * (c - a) * (c - b) := by
  simp only [parabolaPoint_zero, parabolaPoint_one]
  ring

/-- Three distinct parameters give three non-collinear parabola points. -/
theorem parabola_not_collinear {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ {parabolaPoint a, parabolaPoint b, parabolaPoint c} := by
  intro h
  have hd := collinear_det_eq_zero h
  rw [parabola_determinant] at hd
  exact (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)) hd

/-- Equivalently, any three distinct parabola points are affinely independent. -/
theorem parabola_affineIndependent {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![parabolaPoint a, parabolaPoint b, parabolaPoint c] :=
  affineIndependent_iff_not_collinear_set.mpr (parabola_not_collinear hab hac hbc)

theorem parabola_nonTrilinear : NonTrilinear (Set.range parabolaPoint) := by
  rintro p ⟨a, rfl⟩ q ⟨b, rfl⟩ r ⟨c, rfl⟩ hab hbc hac
  exact parabola_not_collinear
    (fun h => hab (congrArg parabolaPoint h))
    (fun h => hac (congrArg parabolaPoint h))
    (fun h => hbc (congrArg parabolaPoint h))

/-- A set with no collinear triple has no collinear `k`-point subset for `k ≥ 3`. -/
theorem nonCollinearFor_of_nonTrilinear {S : Set ℝ²} (hS : NonTrilinear S)
    {k : ℕ} (hk : 3 ≤ k) : NonCollinearFor k S := by
  intro A hAS hAfin hcard hcol
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
    (Set.two_lt_ncard_iff hAfin).mp (by omega : 2 < A.ncard)
  exact hS (hAS hp) (hAS hq) (hAS hr) hpq hqr hpr
    (hcol.subset (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hp, hq, hr⟩))

/-- An explicit `n`-point configuration: parameters `0, …, n - 1` on the parabola. -/
noncomputable def parabolaConfiguration (n : ℕ) : Set ℝ² :=
  Set.range (fun i : Fin n => parabolaPoint (i : ℕ))

theorem parabolaConfiguration_finite (n : ℕ) : (parabolaConfiguration n).Finite :=
  Set.finite_range _

theorem parabolaConfiguration_ncard (n : ℕ) : (parabolaConfiguration n).ncard = n := by
  have hinj : Function.Injective (fun i : Fin n => parabolaPoint (i : ℕ)) := by
    intro i j hij
    apply Fin.ext
    exact Nat.cast_injective (parabolaPoint_injective hij)
  exact (Set.ncard_range_of_injective hinj).trans (Nat.card_fin n)

theorem parabolaConfiguration_subset (n : ℕ) :
    parabolaConfiguration n ⊆ Set.range parabolaPoint := by
  rintro p ⟨i, rfl⟩
  exact ⟨(i : ℕ), rfl⟩

theorem parabolaConfiguration_nonTrilinear (n : ℕ) :
    NonTrilinear (parabolaConfiguration n) :=
  Set.Triplewise.mono (parabolaConfiguration_subset n) parabola_nonTrilinear

theorem parabolaConfiguration_nonCollinearFor (n k : ℕ) (hk : 3 ≤ k) :
    NonCollinearFor k (parabolaConfiguration n) :=
  nonCollinearFor_of_nonTrilinear (parabolaConfiguration_nonTrilinear n) hk

/-- Feasibility for every cardinality, including `n = 0`, with no collinear triple. -/
theorem exists_finite_no_three_collinear (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 3 S :=
  ⟨parabolaConfiguration n, parabolaConfiguration_ncard n,
    parabolaConfiguration_finite n, parabolaConfiguration_nonCollinearFor n 3 (by decide)⟩

/-- In particular, the admissibility condition used by `feasibleCounts` is feasible. -/
theorem exists_finite_admissible (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S :=
  ⟨parabolaConfiguration n, parabolaConfiguration_ncard n,
    parabolaConfiguration_finite n, parabolaConfiguration_nonCollinearFor n 5 (by decide)⟩

theorem feasibleCounts_nonempty (n : ℕ) : (feasibleCounts n).Nonempty :=
  (feasibleCounts_nonempty_iff n).mpr (exists_finite_admissible n)

/-- The maximum is attained for every `n`, with no feasibility hypothesis. -/
theorem max_attained (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n :=
  max_attained_of_nonempty n (feasibleCounts_nonempty n)

/-- Negating the uniform epsilon statement gives arbitrarily large finite
admissible configurations with a fixed positive quadratic lower bound.
This is an equivalence only, not a proof that counterexamples exist. -/
theorem not_statement_iff_counterexamples : ¬ ExtremalLittleO ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
      S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
        ε * (S.ncard : ℝ)^2 < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  classical
  rw [statement_iff_uniform_epsilon]
  simp only [not_forall, not_exists, not_le, exists_prop]

/-- The equivalent non-strict lower-bound formulation. In the reverse direction
we halve epsilon and require at least one point before recovering a strict bound. -/
theorem not_statement_iff_counterexamples_le : ¬ ExtremalLittleO ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
      S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
        ε * (S.ncard : ℝ)^2 ≤ ((linesWithPointsFor 4 S).ncard : ℝ) := by
  rw [not_statement_iff_counterexamples]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, ?_⟩
    intro N
    obtain ⟨S, hfin, hnc, hlarge, hcount⟩ := h N
    exact ⟨S, hfin, hnc, hlarge, hcount.le⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / 2, half_pos hε, ?_⟩
    intro N
    obtain ⟨S, hfin, hnc, hlarge, hcount⟩ := h (max N 1)
    refine ⟨S, hfin, hnc, (le_max_left N 1).trans hlarge, ?_⟩
    have hpos : 0 < (S.ncard : ℝ) := by
      exact_mod_cast (show 0 < S.ncard by omega)
    exact (mul_lt_mul_of_pos_right (by linarith : ε / 2 < ε)
      (pow_pos hpos 2)).trans_le hcount

/- ## Conditional density-increment reduction -/

noncomputable def fourLineDensity (S : Set ℝ²) : ℝ :=
  ((linesWithPointsFor 4 S).ncard : ℝ) / (S.ncard : ℝ) ^ 2

theorem fourLineDensity_le_one (S : Set ℝ²) (hfin : S.Finite) :
    fourLineDensity S ≤ 1 := by
  by_cases hn : S.ncard = 0
  · simp [fourLineDensity, hn]
  · have hn₀ : 0 < (S.ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (div_le_one (sq_pos_of_pos hn₀)).mpr
    exact_mod_cast lines_ncard_le_square 4 S hfin

/-- A uniform geometric density increment would settle the conjecture. The
increment is an explicit hypothesis, not an established fact. Constants may
depend on the lower density, but not on the configuration's cardinality. -/
theorem statement_of_uniform_density_increment
    (increment : ∀ δ : ℝ, 0 < δ → ∃ c a : ℝ, ∃ N : ℕ,
      0 < c ∧ c ≤ 1 ∧ 1 < a ∧
      ∀ S : Set ℝ², S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
        δ ≤ fourLineDensity S →
        ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ NonCollinearFor 5 T ∧
          c * (S.ncard : ℝ) ≤ (T.ncard : ℝ) ∧
          a * fourLineDensity S ≤ fourLineDensity T) : ExtremalLittleO := by
  apply statement_iff_uniform_epsilon.mpr
  intro δ hδ
  obtain ⟨c, a, N, hc, hc₁, ha, hstep⟩ := increment δ hδ
  have hstep' : ∀ S : Set ℝ², (S.Finite ∧ NonCollinearFor 5 S) →
      (N : ℝ) ≤ (S.ncard : ℝ) → δ ≤ fourLineDensity S →
      ∃ T : Set ℝ², (T.Finite ∧ NonCollinearFor 5 T) ∧
        c * (S.ncard : ℝ) ≤ (T.ncard : ℝ) ∧
        a * fourLineDensity S ≤ fourLineDensity T := by
    intro S hS hlarge hd
    obtain ⟨T, _, hfin, hnc, hsize, hden⟩ :=
      hstep S hS.1 hS.2 (by exact_mod_cast hlarge) hd
    exact ⟨T, ⟨hfin, hnc⟩, hsize, hden⟩
  obtain ⟨M, hM⟩ := DensityIncrement.eventually_density_lt
    (fun S : Set ℝ² => (S.ncard : ℝ)) fourLineDensity
    (fun S => S.Finite ∧ NonCollinearFor 5 S)
    hc hc₁ ha hδ (Nat.cast_nonneg N)
    (fun S hS => fourLineDensity_le_one S hS.1) hstep'
  obtain ⟨K, hK⟩ := exists_nat_ge (max M 1)
  refine ⟨K, ?_⟩
  intro S hfin hnc hlarge
  have hKS : (K : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hlarge
  have hMS : M ≤ (S.ncard : ℝ) := (le_max_left M 1).trans (hK.trans hKS)
  have hn₀ : 0 < (S.ncard : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_right M 1).trans (hK.trans hKS))
  exact ((div_lt_iff₀ (sq_pos_of_pos hn₀)).mp (hM S ⟨hfin, hnc⟩ hMS)).le

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
