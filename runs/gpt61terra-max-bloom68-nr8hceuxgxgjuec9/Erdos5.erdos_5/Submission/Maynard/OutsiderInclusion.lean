import Submission.Maynard.OutsiderEdges
import Submission.Maynard.FullPrimeInner
import Submission.Maynard.MobiusInterval

/-!
# Inclusion–exclusion for outside-prime distances

The distance restrictions in the outside Selberg transform can be expanded
by Möbius inversion.  The result expresses the restricted transform as a
finite sum of the already bounded all-coordinate prime transforms at lcms of
the original vector with divisors of the shift distances.  The formula is
exact and retains every sign; no averaging or outsider estimate is assumed.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.OutsiderInclusion

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.MobiusInterval Maynard.OutsiderDiagonal
open Maynard.OutsiderEdges Maynard.FullPrimeInner
open GPY.DivisorHarmonic

/-- Coordinatewise lcm of divisor vectors. -/
def vectorLcm {k : ℕ} (u a : Fin k → ℕ) : Fin k → ℕ :=
  fun i => Nat.lcm (u i) (a i)

theorem vectorLcm_dvd_iff {k : ℕ} (u a d : Fin k → ℕ) :
    VectorDvd (vectorLcm u a) d ↔ VectorDvd u d ∧ VectorDvd a d := by
  simp [VectorDvd, vectorLcm, Nat.lcm_dvd_iff, forall_and]

/-- Each coordinate divides the corresponding outside-shift distance. -/
def DistanceDivides {k : ℕ} (h : Fin k → ℕ) (s : ℕ) (a : Fin k → ℕ) : Prop :=
  ∀ i, a i ∣ Nat.dist s (h i)

instance distanceDividesDecidable {k : ℕ} (h : Fin k → ℕ) (s : ℕ) (a : Fin k → ℕ) :
    Decidable (DistanceDivides h s a) := by
  unfold DistanceDivides
  infer_instance

/-- A scalar coprimality indicator is a finite Möbius divisor sum. -/
theorem coprime_indicator_eq_moebius {R d t : ℕ} (hd : 0 < d) (hdR : d ≤ R) :
    (∑ a ∈ Finset.Icc 1 R,
      if a ∣ d ∧ a ∣ t then ((μ a : ℤ) : ℝ) else 0) =
        if Nat.Coprime t d then 1 else 0 := by
  classical
  let g := Nat.gcd d t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hd
  have hgR : g ≤ R := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d t)).trans hdR
  have hfilter : (Finset.Icc 1 R).filter (fun a => a ∣ d ∧ a ∣ t) = g.divisors := by
    ext a
    constructor
    · intro ha
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (Finset.mem_filter.mp ha).2, hg.ne'⟩
    · intro ha
      have hadvd := (Nat.mem_divisors.mp ha).1
      have hboth := Nat.dvd_gcd_iff.mp hadvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hadvd hg, (Nat.le_of_dvd hg hadvd).trans hgR⟩, hboth⟩
  rw [← Finset.sum_filter, hfilter, sum_moebius_divisors]
  have hiff : g = 1 ↔ Nat.Coprime t d := by
    simp [g, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  simp [hiff]

/-- The vector distance indicator is the product of the scalar Möbius
indicators, equivalently one sum over the coordinate divisor box. -/
theorem distance_indicator_eq_moebius {k R : ℕ} (h d : Fin k → ℕ) (s : ℕ)
    (hd : ∀ i, 0 < d i) (hdR : ∀ i, d i ≤ R) :
    (∑ a ∈ boxTuples k R,
      if VectorDvd a d ∧ DistanceDivides h s a then vectorMu a else 0) =
        if DistanceAllowed h s d then 1 else 0 := by
  classical
  calc
    _ = ∑ a ∈ boxTuples k R, ∏ i : Fin k,
        if a i ∣ d i ∧ a i ∣ Nat.dist s (h i) then ((μ (a i) : ℤ) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ i : Fin k, a i ∣ d i ∧ a i ∣ Nat.dist s (h i)) ↔
          VectorDvd a d ∧ DistanceDivides h s a := by
        simp [VectorDvd, DistanceDivides, forall_and]
      by_cases hv : VectorDvd a d ∧ DistanceDivides h s a
      · rw [if_pos hv, if_pos (hiff.mpr hv)]
        rfl
      · rw [if_neg hv, if_neg (fun hh => hv (hiff.mp hh))]
    _ = ∏ i : Fin k, ∑ a ∈ Finset.Icc 1 R,
        if a ∣ d i ∧ a ∣ Nat.dist s (h i) then ((μ a : ℤ) : ℝ) else 0 := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun i a => if a ∣ d i ∧ a ∣ Nat.dist s (h i) then ((μ a : ℤ) : ℝ) else 0)
    _ = ∏ i : Fin k, if Nat.Coprime (Nat.dist s (h i)) (d i) then (1 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact coprime_indicator_eq_moebius (hd i) (hdR i)
    _ = _ := by
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies, Finset.prod_const_one]
      rfl

/-- The outside-prime transform as a finite signed sum of unrestricted
all-coordinate transforms at coordinatewise lcms. -/
theorem outsideInner_eq_moebius_lcm {k R : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i) (hbound : ∀ d ∈ D, ∀ i, d i ≤ R) :
    outsideInner D coeff h s u =
      ∑ a ∈ boxTuples k R, if DistanceDivides h s a then
        vectorMu a * fullPrimeInner D coeff (vectorLcm u a) else 0 := by
  classical
  rw [outsideInner_eq_sum]
  calc
    _ = ∑ d ∈ D, ∑ a ∈ boxTuples k R,
        if VectorDvd u d ∧ VectorDvd a d ∧ DistanceDivides h s a then
          (coeff d / vectorPhi d) * vectorMu a else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hind := distance_indicator_eq_moebius h d s (hpos d hd) (hbound d hd)
      by_cases hud : VectorDvd u d
      · simp only [hud, true_and]
        have hpoint : (if DistanceAllowed h s d then coeff d / vectorPhi d else 0) =
            (coeff d / vectorPhi d) * (if DistanceAllowed h s d then (1 : ℝ) else 0) := by
          split_ifs <;> simp
        rw [hpoint, ← hind, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hv : VectorDvd a d ∧ DistanceDivides h s a <;> simp [hv]
      · simp only [hud, false_and, if_false]
        symm
        apply Finset.sum_eq_zero
        intro a ha
        simp [hud]
    _ = ∑ a ∈ boxTuples k R, ∑ d ∈ D,
        if VectorDvd u d ∧ VectorDvd a d ∧ DistanceDivides h s a then
          (coeff d / vectorPhi d) * vectorMu a else 0 := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hdist : DistanceDivides h s a
      · simp only [hdist, and_true, if_true]
        unfold fullPrimeInner
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [vectorLcm_dvd_iff]
        by_cases hv : VectorDvd u d ∧ VectorDvd a d <;> simp [hv, mul_comm]
      · simp [hdist]

/-- A full prime inner transform vanishes off the down-closed valid support. -/
theorem fullPrimeInner_eq_zero_of_not_valid {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) {u : Fin k → ℕ}
    (hu : u ∉ validVectors k R W) :
    fullPrimeInner (validVectors k R W) coeff u = 0 := by
  unfold fullPrimeInner
  apply Finset.sum_eq_zero
  intro d hd
  have hnot : ¬ VectorDvd u d := fun hud => hu (valid_of_vectorDvd hd hud)
  simp [hnot]

/-- Restrict the Möbius expansion to valid divisor vectors. -/
theorem outsideInner_eq_valid_moebius_lcm {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) :
    outsideInner (validVectors k R W) coeff h s u =
      ∑ a ∈ validVectors k R W, if DistanceDivides h s a then
        vectorMu a * fullPrimeInner (validVectors k R W) coeff (vectorLcm u a) else 0 := by
  classical
  let D := validVectors k R W
  have hp : ∀ d ∈ D, ∀ i, 0 < d i := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ D, ∀ i, d i ≤ R := by
    intro d hd i
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)).2
  rw [outsideInner_eq_moebius_lcm D coeff h s u hp hb]
  symm
  apply Finset.sum_subset (fun a ha => (Finset.mem_filter.mp ha).1)
  intro a ha hnot
  have hnotlcm : vectorLcm u a ∉ D := by
    intro hlcm
    have hdvd : VectorDvd a (vectorLcm u a) := fun i => Nat.dvd_lcm_right _ _
    exact hnot (valid_of_vectorDvd hlcm hdvd)
  have hz := fullPrimeInner_eq_zero_of_not_valid coeff hnotlcm
  by_cases hdist : DistanceDivides h s a <;> simp [hdist, hz]

#print axioms coprime_indicator_eq_moebius
#print axioms distance_indicator_eq_moebius
#print axioms outsideInner_eq_moebius_lcm
#print axioms fullPrimeInner_eq_zero_of_not_valid
#print axioms outsideInner_eq_valid_moebius_lcm

end Maynard.OutsiderInclusion
