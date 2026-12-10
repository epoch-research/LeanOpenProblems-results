import FormalConjecturesUtil
import Submission.Counting
import Submission.Duality
import Submission.FiniteExample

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

/-
Elementary counting and asymptotic reductions

The maximum is attained and satisfies the quadratic pair-counting bound. The
following criteria isolate the additional estimate or construction needed to
settle the conjecture; they do not assert that either criterion holds.
-/

lemma unitCircleCount_three_mul_le (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) :=
  UnitCircleBounds.three_mul_unit_circles_ncard_le P

lemma unitCircleCount_le_sq (P : Finset ℝ²) :
    unitCircleCount P ≤ P.card ^ 2 :=
  UnitCircleBounds.unit_circles_ncard_le_sq P

lemma possibleUnitCircleCounts_nonempty (n : ℕ) :
    (possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Finset.exists_card_eq (α := ℝ²) n
  exact ⟨unitCircleCount P, P, hP, rfl⟩

lemma possibleUnitCircleCounts_bddAbove (n : ℕ) :
    BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa [hP] using unitCircleCount_le_sq P

lemma exists_unitCircleCount_eq_max (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n := by
  exact Nat.sSup_mem (possibleUnitCircleCounts_nonempty n)
    (possibleUnitCircleCounts_bddAbove n)

lemma unitCircleCount_le_max (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card :=
  le_csSup (possibleUnitCircleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

lemma three_mul_maxUnitCircleCount_le (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  obtain ⟨P, hP, hmax⟩ := exists_unitCircleCount_eq_max n
  simpa [hP, hmax] using unitCircleCount_three_mul_le P

lemma maxUnitCircleCount_littleO_iff_uniform :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.bound hε)
    refine ⟨N, fun P hP => ?_⟩
    have hb := hN P.card hP
    simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast] at hb
    exact (Nat.cast_le.mpr (unitCircleCount_le_max P)).trans hb
  · intro h
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hmax⟩ := exists_unitCircleCount_eq_max n
    have hb := hN P (hP ▸ hn)
    simpa only [hP, hmax, Real.norm_eq_abs, abs_pow, Nat.abs_cast] using hb

lemma not_littleO_of_quadratic_configurations
    (c : ℝ) (hc : 0 < c)
    (h : ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧
      c * (P.card : ℝ) ^ 2 ≤ (unitCircleCount P : ℝ)) :
    ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro ho
  obtain ⟨N, hN⟩ := maxUnitCircleCount_littleO_iff_uniform.mp ho (c / 2) (by positivity)
  obtain ⟨P, hP, hlower⟩ := h (max N 1)
  have hupper := hN P (le_trans (le_max_left _ _) hP)
  have hp : 0 < (P.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hP))
  have hpos : 0 < c * (P.card : ℝ) ^ 2 := mul_pos hc (sq_pos_of_pos hp)
  nlinarith

lemma not_littleO_of_linear_quadratic_configurations
    (A m₀ : ℕ) (hA : 0 < A)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ P : Finset ℝ²,
      P.card ≤ A * m ∧ m ^ 2 ≤ unitCircleCount P) :
    ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  apply not_littleO_of_quadratic_configurations (1 / (A : ℝ) ^ 2) (by positivity)
  intro N
  obtain ⟨P, hP, hcount⟩ := h (max N m₀) (le_max_right _ _)
  have hcard : max N m₀ ≤ P.card := by
    have hb := unitCircleCount_le_sq P
    nlinarith
  refine ⟨P, (le_max_left N m₀).trans hcard, ?_⟩
  have hsq : (P.card : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 * (max N m₀ : ℕ) ^ 2 := by
    have hb := Nat.pow_le_pow_left hP 2
    have hb' : (P.card : ℝ) ^ 2 ≤ ((A * max N m₀ : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hb
    simpa only [Nat.cast_mul, mul_pow] using hb'
  have hlow : ((max N m₀ : ℕ) : ℝ) ^ 2 ≤ (unitCircleCount P : ℝ) := by
    exact_mod_cast hcount
  have hmul := mul_le_mul_of_nonneg_left hlow (sq_nonneg (A : ℝ))
  have hdiv : (P.card : ℝ) ^ 2 / (A : ℝ) ^ 2 ≤ (unitCircleCount P : ℝ) :=
    (div_le_iff₀ (sq_pos_of_pos hAr)).2 (by nlinarith)
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hdiv


/-- The same count in the dual formulation using unit distances to centers. -/
lemma unitCircleCount_eq_rich_centers (P : Finset ℝ²) :
    unitCircleCount P =
      {q : ℝ² | 3 ≤ {p ∈ (P : Set ℝ²) | dist p q = 1}.ncard}.ncard :=
  UnitCircleBounds.unit_circles_ncard_eq_rich_centers P

/-- Every distinct three-fold witness of an arrangement gives a distinct counted circle. -/
lemma card_le_unitCircleCount_of_three_incident (P Q : Finset ℝ²)
    (h : ∀ q ∈ Q, ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1) :
    Q.card ≤ unitCircleCount P :=
  UnitCircleBounds.card_le_unit_circles_ncard_of_three P Q h

/-- An unbounded family of linearly many circle centers and quadratically many
three-fold witnesses would disprove the conjecture. No such family is asserted here. -/
lemma not_littleO_of_circle_arrangements
    (A m₀ : ℕ) (hA : 0 < A)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ P Q : Finset ℝ²,
      P.card ≤ A * m ∧ m ^ 2 ≤ Q.card ∧
      ∀ q ∈ Q, ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1) :
    ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply not_littleO_of_linear_quadratic_configurations A m₀ hA
  intro m hm
  obtain ⟨P, Q, hP, hQ, hinc⟩ := h m hm
  exact ⟨P, hP, hQ.trans (card_le_unitCircleCount_of_three_incident P Q hinc)⟩


/-- A finite lower bound, not an asymptotic counterexample. -/
lemma nine_point_configuration :
    ∃ P : Finset ℝ², P.card = 9 ∧ 18 ≤ unitCircleCount P :=
  ⟨UnitCircleExample.centers, UnitCircleExample.centers_card,
    UnitCircleExample.eighteen_le_circle_count⟩

lemma eighteen_le_maxUnitCircleCount_nine : 18 ≤ maxUnitCircleCount 9 := by
  obtain ⟨P, hP, hcount⟩ := nine_point_configuration
  have hb := unitCircleCount_le_max P
  rw [hP] at hb
  exact hcount.trans hb


/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
