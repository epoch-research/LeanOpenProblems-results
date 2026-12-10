import FormalConjecturesUtil
import Submission.PairGeometry
import Submission.PairCounting
import Submission.PairSums
import Submission.ExactThree
import Submission.PathReduction
import Submission.KeyBound
import Submission.OrthocenterKeys
import Submission.Partners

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

/-- The count in `unitCircleCount` is the cardinality of a finite set. -/
theorem richUnitCircles_finite (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite :=
  richObjectsIn_finite P {s : Sphere ℝ² | s.radius = 1} (fun s p ↦ p ∈ s)
    (by decide : 2 ≤ 3) @unitSpheresThroughPair_finite

/-- Each counted circle accounts for at least three pairs, and each pair for at most two circles. -/
theorem three_mul_unitCircleCount_le (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) :=
  three_mul_richObjectsIn_ncard_le P {s : Sphere ℝ² | s.radius = 1} (fun s p ↦ p ∈ s)
    @unitSpheresThroughPair_finite @unitSpheresThroughPair_ncard_le_two

theorem possibleUnitCircleCounts_bddAbove (n : ℕ) : BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n * (n - 1), ?_⟩
  rintro k ⟨P, rfl, rfl⟩
  have := three_mul_unitCircleCount_le P
  omega

theorem maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hne : (possibleUnitCircleCounts n).Nonempty := ⟨_, S, hS, rfl⟩
  exact Nat.sSup_mem hne (possibleUnitCircleCounts_bddAbove n)

theorem unitCircleCount_le_max (P : Finset ℝ²) : unitCircleCount P ≤ maxUnitCircleCount P.card :=
  le_csSup (possibleUnitCircleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

theorem three_mul_maxUnitCircleCount_le (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  obtain ⟨P, rfl, hP⟩ := maxUnitCircleCount_attained n
  rw [← hP]
  exact three_mul_unitCircleCount_le P

/-- On a quadratic sequence of sizes one obtains at least a cubic number in the parameter. -/
theorem cube_le_maxUnitCircleCount (t : ℕ) : t ^ 3 ≤ maxUnitCircleCount (3 * t ^ 2) := by
  rw [← PairSums.card_points]
  exact (PairSums.le_rich_circle_ncard_of_finite t (richUnitCircles_finite _)).trans
    (unitCircleCount_le_max _)

/-- The `O(n √n)` upper bound for a single prescribed orthocenter has the right
exponent: the pair-sum construction realizes the lower bound with orthocenter zero. -/
theorem cube_le_orthCount_zero (t : ℕ) :
    t ^ 3 ≤ OrthocenterKeys.orthCount {0} (PairSums.points t) := by
  rw [← PairSums.card_circles]
  apply OrthocenterKeys.card_le_orthCount
  intro s hs
  obtain ⟨hρ, p, hp, q, hq, r, hr, hpq, hpr, hqr, hps, hqs, hrs, he⟩ :=
    PairSums.witnesses_sum_of_mem_circles hs
  exact ⟨hρ, p, hp, q, hq, r, hr, hpq, hpr, hqr, hps, hqs, hrs, by simp [he]⟩

/-- An equivalent density formulation using only natural-number inequalities. -/
theorem subquadratic_iff_uniform :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card → k * unitCircleCount P ≤ P.card ^ 2 := by
  rw [Asymptotics.isLittleO_iff_nat_mul_le]
  simp only [Real.norm_natCast, norm_pow, Filter.eventually_atTop]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun P hP ↦ ?_⟩
    have hk : k * maxUnitCircleCount P.card ≤ P.card ^ 2 := by exact_mod_cast hN P.card hP
    exact (Nat.mul_le_mul_left k (unitCircleCount_le_max P)).trans hk
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨P, rfl, hc⟩ := maxUnitCircleCount_attained n
    rw [← hc]
    exact_mod_cast hN P hn

/-- The same little-o conjecture results if one counts only unit circles containing
exactly three of the given points. -/
theorem subquadratic_iff_exactThree :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → k * ExactThree.exactThreeCount P ≤ P.card ^ 2 := by
  rw [subquadratic_iff_uniform]
  refine ⟨?_, ExactThree.uniform_rich_of_uniform_exactThree⟩
  intro h k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun P hP ↦ le_trans (Nat.mul_le_mul_left k ?_) (hN P hP)⟩
  exact Set.ncard_le_ncard (fun _ hs ↦ ⟨hs.1, hs.2.ge⟩) (richUnitCircles_finite P)

/-- If the conjecture fails, deleting circles carrying any bounded menu of chord
lengths still leaves quadratic density of endpoint pairs with linear path multiplicity. -/
theorem many_primitive_paths_of_not_subquadratic
    (hbad : ¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2))) :
    ∃ K : ℕ, 0 < K ∧ ∀ d N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ ∀ D : Finset ℝ, D.card ≤ d →
      P.card ^ 3 ≤ K * PathReduction.pathEnergy D P ∧
        P.card ^ 2 ≤ 8 * K * (PathReduction.frequentPairs D P (P.card / (2 * K))).card :=
  PathReduction.many_paths_of_not_uniform (fun h ↦ hbad (subquadratic_iff_exactThree.mpr h))

/-- An energy formulation of the conjecture. Even if the forbidden chord lengths can
vary with the configuration, a uniform subcubic bound is necessary and sufficient. -/
theorem subquadratic_iff_pathEnergy (D : Finset ℝ² → Finset ℝ) {d : ℕ} (hD : ∀ P, (D P).card ≤ d) :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → k * PathReduction.pathEnergy (D P) P ≤ P.card ^ 3 := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := subquadratic_iff_exactThree.mp h (k * 12)
    refine ⟨N, fun P hP ↦ ?_⟩
    calc
      _ ≤ k * (12 * ExactThree.exactThreeCount P * P.card) :=
        Nat.mul_le_mul_left k (PathReduction.pathEnergy_le (D P) P)
      _ = (k * 12 * ExactThree.exactThreeCount P) * P.card := by ring
      _ ≤ P.card ^ 2 * P.card := Nat.mul_le_mul_right _ (hN P hP)
      _ = P.card ^ 3 := by ring
  · intro h
    by_contra hbad
    obtain ⟨K, _, hK⟩ := many_primitive_paths_of_not_subquadratic hbad
    obtain ⟨N, hN⟩ := h (K + 1)
    obtain ⟨P, hP, hP'⟩ := hK d (max N 1)
    obtain ⟨hn, hn'⟩ := max_le_iff.mp hP
    have hlo := (hP' (D P) (hD P)).1
    have hhi := hN P hn
    rw [Nat.add_mul, Nat.one_mul] at hhi
    have hpos : 0 < P.card ^ 3 := by positivity
    have he : PathReduction.pathEnergy (D P) P = 0 := by omega
    rw [he, Nat.mul_zero] at hlo
    omega

/-- A hypothetical quadratic family retains positive exact-three density even after
removing the circles hit by an arbitrary linear-size list of displacement–witness keys. -/
theorem many_unhit_of_not_subquadratic
    (hbad : ¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2))) :
    ∃ K : ℕ, 0 < K ∧ ∀ d N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧
      ∀ J : Finset (ℝ² × ℝ²), J.card ≤ d * P.card →
        P.card ^ 2 < K * (WitnessKeys.remainder J P).ncard :=
  WitnessKeys.dense_remainder_of_not_uniform (fun h ↦ hbad (subquadratic_iff_exactThree.mpr h))

/-- The conjecture is equivalent to being able to cover all but an arbitrarily small
quadratic remainder using linear-size lists; the list may depend on the input. -/
theorem subquadratic_iff_keyCover :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, ∃ d N : ℕ, ∀ P : Finset ℝ², N ≤ P.card → ∃ J : Finset (ℝ² × ℝ²),
      J.card ≤ d * P.card ∧ k * (WitnessKeys.remainder J P).ncard ≤ P.card ^ 2 := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := subquadratic_iff_exactThree.mp h k
    refine ⟨0, N, fun P hP ↦ ⟨∅, by simp, ?_⟩⟩
    have hsub : WitnessKeys.remainder ∅ P ⊆ ExactThree.exactThreeCircles P := Set.sdiff_subset
    exact (Nat.mul_le_mul_left k
      (Set.ncard_le_ncard hsub (ExactThree.exactThreeCircles_finite P))).trans (hN P hP)
  · intro h
    by_contra hbad
    obtain ⟨K, _, hK⟩ := many_unhit_of_not_subquadratic hbad
    obtain ⟨d, N, hN⟩ := h K
    obtain ⟨P, hP, hP'⟩ := hK d N
    obtain ⟨J, hJ, hJ'⟩ := hN P hP
    exact (hP' J hJ).not_ge hJ'

/-- If the unrestricted conjecture fails, there are arbitrarily large point sets
for which even a menu of order `√n` orthocenters (with a sufficiently small constant)
misses a positive quadratic number of exact-three circles. -/
theorem many_orthocenters_of_not_subquadratic
    (hbad : ¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2))) :
    ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ ∀ L : Finset ℝ²,
      2 * k * (24 * L.card + 35) ≤ Nat.sqrt P.card →
        P.card ^ 2 < 2 * k * (ExactThree.exactThreeCircles P \ OrthocenterKeys.orthSpheres L P).ncard := by
  have h : ¬∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      k * ExactThree.exactThreeCount P ≤ P.card ^ 2 :=
    fun h ↦ hbad (subquadratic_iff_exactThree.mpr h)
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hkpos : 0 < k := by
    obtain ⟨P, _, hP⟩ := hk 1
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hP
  refine ⟨k, hkpos, fun N ↦ ?_⟩
  obtain ⟨P, hPN, hP⟩ := hk N
  refine ⟨P, hPN, fun L hL ↦ ?_⟩
  have hdrop : 2 * k * OrthocenterKeys.orthCount L P ≤ P.card ^ 2 := calc
    _ ≤ 2 * k * ((24 * L.card + 35) * P.card * Nat.sqrt P.card) :=
      Nat.mul_le_mul_left _ (OrthocenterKeys.orthCount_le_sqrt L P)
    _ = (2 * k * (24 * L.card + 35)) * Nat.sqrt P.card * P.card := by ring
    _ ≤ Nat.sqrt P.card * Nat.sqrt P.card * P.card := by gcongr
    _ ≤ P.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sqrt_le _)
  have hsum : k * ExactThree.exactThreeCount P ≤
      k * (ExactThree.exactThreeCircles P \ OrthocenterKeys.orthSpheres L P).ncard +
        k * OrthocenterKeys.orthCount L P := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard_sdiff_add_ncard _ _ (OrthocenterKeys.orthSpheres_finite L P))
  rw [mul_assoc] at hdrop ⊢
  omega

/-- Adjoining the orthocenters of triangles whose three complementary unit circles
are ordinary turns all three complements into distinct additional rich circles. -/
theorem ordinary_partner_gain (P Q : Finset ℝ²) :
    3 * Partners.hardCount Q P + unitCircleCount P ≤ unitCircleCount (P ∪ Q) ∧
      3 * Partners.hardCount Q P ≤ P.card * (Q \ P).card := by
  have he (A : Finset ℝ²) : (Partners.richFin A).card = unitCircleCount A := Partners.card_richFin A
  simpa only [he] using Partners.hardCount_gain Q P

private theorem density_step {n n' m m' k : ℕ} (hk : 4 ≤ k)
    (h : n ^ 2 < k * m) (hn : 2*n' ≤ 3*n) (hm : 3*m ≤ m') : n' ^ 2 < (k-1)*m' := by
  have hcoeff : 9*k ≤ 4*(k-1)*3 := by omega
  have h' : 4*n' ^ 2 < 4*((k-1)*m') := calc
    _ = (2*n') ^ 2 := by ring
    _ ≤ (3*n) ^ 2 := Nat.pow_le_pow_left hn 2
    _ = 9*n ^ 2 := by ring
    _ < 9*(k*m) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = (9*k)*m := by ring
    _ ≤ (4*(k-1)*3)*m := Nat.mul_le_mul_right _ hcoeff
    _ = 4*(k-1)*(3*m) := by ring
    _ ≤ 4*(k-1)*m' := Nat.mul_le_mul_left _ hm
    _ = _ := by ring
  omega

/-- If the conjecture fails, some arbitrarily large positive-density examples resist
every augmentation by at most half as many new points: not even two thirds of the
rich circles can be certified using ordinary complements with the added orthocenters.
Otherwise augmentation would strictly improve the least recurring density index. -/
theorem resistant_of_not_subquadratic
    (hbad : ¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2))) :
    ∃ k : ℕ, ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ P.card ^ 2 < k * unitCircleCount P ∧
      ∀ Q : Finset ℝ², 2 * (Q \ P).card ≤ P.card → 3 * Partners.hardCount Q P < 2 * unitCircleCount P := by
  classical
  have hex : ¬ ∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card → k * unitCircleCount P ≤ P.card ^ 2 :=
    fun h ↦ hbad (subquadratic_iff_uniform.mpr h)
  push Not at hex
  let k := Nat.find hex
  have hk : ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ P.card ^ 2 < k * unitCircleCount P := Nat.find_spec hex
  have hk₄ : 4 ≤ k := by
    obtain ⟨P,_,hP⟩ := hk 0
    have h₃ := (three_mul_unitCircleCount_le P).trans
      (show P.card * (P.card-1) ≤ P.card^2 by rw [sq]; gcongr; omega)
    by_contra! hle
    exact hP.not_ge ((Nat.mul_le_mul_right _ (show k ≤ 3 by omega)).trans h₃)
  have hprev : ¬ ∀ N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ P.card ^ 2 < (k-1) * unitCircleCount P :=
    Nat.find_min hex (show k-1 < k by omega)
  push Not at hprev
  obtain ⟨N₀, hN₀⟩ := hprev
  refine ⟨k, fun N ↦ ?_⟩
  obtain ⟨P,hN,hP⟩ := hk (max N N₀)
  obtain ⟨hN,h₀⟩ := max_le_iff.mp hN
  refine ⟨P,hN,hP,fun Q hQ ↦ ?_⟩
  by_contra! hcov
  have hh := (ordinary_partner_gain P Q).1
  have hu := Finset.card_sdiff_add_card Q P
  rw [Finset.union_comm] at hu
  exact (hN₀ (P ∪ Q) (h₀.trans (Finset.card_le_card Finset.subset_union_left))).not_gt
    (density_step hk₄ hP (show 2 * (P ∪ Q).card ≤ 3*P.card by omega) (by omega))

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
