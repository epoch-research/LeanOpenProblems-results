import FormalConjecturesUtil
import Submission.Thin
import Submission.PairSums
import Submission.SixSiteMaximum

/-!
# Erdős Problem 104

*References:*
- [erdosproblems.com/104](https://www.erdosproblems.com/104)
- [El84] Elekes, G., *{$n$} points in the plane can determine $n^{3/2}$ unit circles*. Combinatorica
  (1984), 131.
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
- [Er81d] Erdős, P., *Some applications of graph theory and combinatorial methods to number theory
  and geometry*. Algebraic methods in graph theory, Vol. I, II (Szeged, 1978) (1981), 137-148.
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
- [HaMe86] Harborth, Heiko and Mengersen, Ingrid, *Point sets with many unit circles*. Discrete
  Math. (1986), 193--197.
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The number of distinct unit circles containing at least three points of `P`. -/
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The set of unit-circle counts attained by configurations of `n` points in the plane. -/
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The maximum number of qualifying unit circles attained by a configuration of `n` points. -/
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/-- The elementary quadratic bound from ordered pairs of points. -/
theorem unitCircleCount_pair_bound (P : Finset ℝ²) :
    unitCircleCount P ≤ P.card * (P.card - 1) / 3 := by
  have h := richUnitCircles_pair_bound P (k := 3) (by decide)
  change unitCircleCount P * 6 ≤ P.card * (P.card - 1) * 2 at h
  omega

theorem maxUnitCircleCount_pair_bound (n : ℕ) :
    maxUnitCircleCount n ≤ n * (n - 1) / 3 := by
  apply csSup_le'
  rintro b ⟨P, rfl, rfl⟩
  exact unitCircleCount_pair_bound P

theorem possibleUnitCircleCounts_bddAbove (n : ℕ) : BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n * (n - 1) / 3, ?_⟩
  rintro b ⟨P, rfl, rfl⟩
  exact unitCircleCount_pair_bound P

/-- Elekes's lower bound: distinct three-letter sums give distinct qualifying
circles on the configuration of all two-letter sums. -/
theorem maxUnitCircleCount_choose_two (m : ℕ) :
    m.choose 3 ≤ maxUnitCircleCount (m.choose 2) := by
  obtain ⟨P, hP, hcount⟩ := exists_subsetSum_configuration m 2 (by decide)
  apply hcount.trans
  apply le_csSup (possibleUnitCircleCounts_bddAbove _)
  exact ⟨P, hP, rfl⟩

theorem exists_maximizer (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n := by
  apply Nat.sSup_mem _ (possibleUnitCircleCounts_bddAbove n)
  obtain ⟨Q, hQ⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨_, Q, hQ, rfl⟩

theorem ordinaryMaximum_le_maxUnitCircleCount (n : ℕ) :
    ordinaryMaximum n ≤ maxUnitCircleCount n := by
  apply csSup_le'
  rintro m ⟨Q, hQ, rfl⟩
  obtain ⟨P, hQP, hP⟩ := Infinite.exists_superset_card_eq Q n hQ
  have hsub : ordinaryUnitCircles Q ⊆ richUnitCircles P 3 := by
    intro c hc
    refine ⟨hc.1, hc.2.ge.trans ?_⟩
    exact Set.ncard_le_ncard (show {x ∈ (Q : Set ℝ²) | x ∈ c} ⊆ {x ∈ (P : Set ℝ²) | x ∈ c}
      from fun x hx => ⟨hQP hx.1, hx.2⟩) (P.finite_toSet.sep _)
  exact (Set.ncard_le_ncard hsub (richUnitCircles_finite P (by decide))).trans
    (le_csSup (possibleUnitCircleCounts_bddAbove n) (show unitCircleCount P ∈ _ from ⟨P, hP, rfl⟩))

/-- It suffices to obtain a subquadratic bound for circles with exactly three
witnesses. Bounded occupancies reduce to this case by thinning, and large
occupancies are controlled by the pair bound. -/
theorem erdos_104_iff_ordinary :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ((fun n : ℕ => (ordinaryMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) := by
  simp only [Asymptotics.isLittleO_iff, Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  constructor
  · intro h ε hε
    filter_upwards [h hε] with n hn
    exact le_trans (by exact_mod_cast ordinaryMaximum_le_maxUnitCircleCount n) hn
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
    let K := k + 3
    have hK : 3 ≤ K := by omega
    have hεK : (4 : ℝ) ≤ ε * (K * (K-1) : ℕ) := by
      have hke := (div_lt_iff₀ hε).mp hk
      have h1 : 1 ≤ K-1 := by omega
      have hKK : k ≤ K * (K-1) := by
        calc k ≤ K := by omega
             _ = K * 1 := (Nat.mul_one _).symm
             _ ≤ K * (K-1) := Nat.mul_le_mul_left _ h1
      have hkK : (k : ℝ) ≤ (K * (K-1) : ℕ) := by exact_mod_cast hKK
      linarith [mul_le_mul_of_nonneg_left hkK hε.le]
    have hsmall : 0 < (ε/2)/(2:ℝ)^K := by positivity
    filter_upwards [h hsmall] with n hn
    obtain ⟨P, hP, hM⟩ := exists_maximizer n
    have hsplit := rich_le_ordinary_add_tail P hK
    change unitCircleCount P ≤ _ at hsplit
    rw [hM, hP] at hsplit
    have hsplit' : (maxUnitCircleCount n : ℝ) ≤ 2^K * (ordinaryMaximum n : ℝ) +
        ((richUnitCircles P K).ncard : ℝ) := by exact_mod_cast hsplit
    have hpair := richUnitCircles_pair_bound P (by omega : 2 ≤ K)
    have hpair' : ((richUnitCircles P K).ncard : ℝ) * (K*(K-1) : ℕ) ≤ (n : ℝ)^2 * 2 := by
      rw [hP] at hpair
      rw [sq]
      exact_mod_cast hpair.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    have hkpos : 0 < (K * (K-1) : ℕ) := Nat.mul_pos (by omega) (by omega)
    have hkpos' : (0 : ℝ) < (K * (K-1) : ℕ) := by exact_mod_cast hkpos
    have htail : ((richUnitCircles P K).ncard : ℝ) ≤ (ε/2) * (n : ℝ)^2 := by
      apply le_of_mul_le_mul_right _ hkpos'
      nlinarith [mul_le_mul_of_nonneg_right hεK (sq_nonneg (n : ℝ))]
    have hbounded : (2:ℝ)^K * (ordinaryMaximum n : ℝ) ≤ (ε/2) * (n : ℝ)^2 := by
      have hpos : (0:ℝ) < 2^K := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hn
      linarith
    linarith

/-- Equivalently, triangles in the graph of pairs on ordinary unit circles must be subcubic. -/
theorem erdos_104_iff_shadow :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^2)) ↔
    ((fun n : ℕ => (shadowMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^3)) :=
  erdos_104_iff_ordinary.trans ordinary_iff_shadow

/-- The exceptional triangles where circle witnesses share additional sites
contribute only a quadratic error to the cubic shadow-triangle estimate. -/
theorem erdos_104_iff_sixSite :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^2)) ↔
    ((fun n : ℕ => (sixSiteMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^3)) :=
  erdos_104_iff_shadow.trans shadow_iff_sixSite

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
