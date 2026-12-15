import Submission.Maynard.DetectorLimit
import Submission.Maynard.SmoothWitness
import Submission.Maynard.Admissible
import Submission.GPY.Detector

/-!
# An unconditional fixed-tuple Maynard theorem and bounded gaps

The explicit smooth 10,000-dimensional test has score greater than `41/10`.
At the fixed-power level `R = floor(X^(1/4-1/200))`, the verified mass and
prime-log asymptotics give a strictly positive Maynard detector.  Thus every
fixed admissible 10,000-element tuple has arbitrarily large translates with
at least two prime entries.  A factorial-wheel tuple gives an explicit,
nonoptimized bound for infinitely many consecutive prime gaps.

This fixed-tuple theorem does not imply Pintz's moving-tuple interval and
is not the full normalized prime-gap limit-point theorem.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.BoundedGaps

open Maynard.DetectorLimit Maynard.SmoothWitness Maynard.PresieveResidue
open Maynard.GrowingWheel Maynard.Admissible Maynard.SimplexScale Maynard.PiecewiseTest
open GPY.SelbergBridge

/-- A bounded continuous test with a strict positive detector margin for
`δ = 1/200` and one required extra prime. -/
theorem exists_detector_witness :
    ∃ F : (Fin 10000 → ℝ) →ᵇ ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      Function.support F ⊆ simplex 10000 ∧
      unitMass 10000 F < ((1 / 4 : ℝ) - 1 / 200) *
        ∑ i : Fin 10000, unitSliceJ 9999 F i := by
  obtain ⟨f, hdiff, hcompact, hsupp, hbounds, hmass, hslices, hscore⟩ :=
    exists_smooth_score_gt_four
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hbounds x).1]
    exact (hbounds x).2
  let F : (Fin 10000 → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hdiff.continuous 1 hnorm
  have hcoe : (⇑F : (Fin 10000 → ℝ) → ℝ) = f := rfl
  have hraw : (41 / 10 : ℝ) * unitMass 10000 f <
      ∑ i : Fin 10000, unitSliceJ 9999 f i := (lt_div_iff₀ hmass).mp hscore
  have hmargin : unitMass 10000 f < ((1 / 4 : ℝ) - 1 / 200) *
      ∑ i : Fin 10000, unitSliceJ 9999 f i := by nlinarith
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa only [hcoe] using hbounds
  · rw [hcoe]
    exact (subset_tsupport f).trans hsupp
  · simpa only [hcoe] using hmargin

/-- An admissible tuple admits a reduced residue for every explicit wheel. -/
noncomputable def tupleResidue {k : ℕ} (h : Fin k → ℕ)
    (hadm : Admissible (Finset.univ.image h)) (X : ℕ) : ℕ :=
  Classical.choose (exists_reduced_residue_for_tuple h hadm (wheel_properties X).1)

theorem tupleResidue_reduced {k : ℕ} (h : Fin k → ℕ)
    (hadm : Admissible (Finset.univ.image h)) (X : ℕ) :
    ∀ i, Nat.Coprime (tupleResidue h hadm X + h i) (wheel X) :=
  (Classical.choose_spec (exists_reduced_residue_for_tuple h hadm (wheel_properties X).1)).2

/-- **DHL(10000,2), tuple form:** every fixed injective admissible tuple of
10,000 natural shifts has arbitrarily large translations containing at
least two prime entries. -/
theorem dhl_10000_2_count (h : Fin 10000 → ℕ) (hinj : Function.Injective h)
    (hadm : Admissible (Finset.univ.image h)) :
    ∀ N : ℕ, ∃ n ≥ N,
      1 < (Finset.univ.filter (fun i : Fin 10000 => (n + h i).Prime)).card := by
  let H := (Finset.univ : Finset (Fin 10000)).sup h
  have hbound : ∀ i, h i ≤ H := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨F, hF, hsupp, hscore⟩ := exists_detector_witness
  let v : ℕ → ℕ := tupleResidue h hadm
  have hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h i) (wheel X) :=
    Filter.Eventually.of_forall (tupleResidue_reduced h hadm)
  have hscore' : ((1 : ℕ) : ℝ) * unitMass 10000 F <
      ((1 / 4 : ℝ) - 1 / 200) * ∑ i : Fin 10000, unitSliceJ 9999 F i := by
    simpa using hscore
  have hevent := eventually_more_than_r_primes_of_score 9999 H 1 (1 / 200 : ℝ)
    (by norm_num) (by norm_num) h hinj hbound v hred F hF hsupp hscore'
  intro N
  obtain ⟨X, ⟨⟨n, hn, hres, hw, hcard⟩, hX⟩⟩ :=
    (hevent.and (eventually_ge_atTop N)).exists
  exact ⟨n, (le_trans hX (Finset.mem_Ioc.mp hn).1.le), hcard⟩

/-- The corresponding two distinct prime-coordinate form. -/
theorem dhl_10000_2_tuple (h : Fin 10000 → ℕ) (hinj : Function.Injective h)
    (hadm : Admissible (Finset.univ.image h)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ i j : Fin 10000, i ≠ j ∧
      (n + h i).Prime ∧ (n + h j).Prime := by
  intro N
  obtain ⟨n, hn, hcard⟩ := dhl_10000_2_count h hinj hadm N
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  exact ⟨n, hn, i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- **DHL(10000,2), set form:** every admissible set of exactly 10,000
natural shifts has arbitrarily large translates containing two distinct
primes. -/
theorem dhl_10000_2 (S : Finset ℕ) (hcard : S.card = 10000) (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime := by
  let e : Fin 10000 ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let h : Fin 10000 → ℕ := fun i => (e i).1
  have hinj : Function.Injective h := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have himage : Finset.univ.image h = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    · intro hx
      refine Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp [h]
  have hadm' : Admissible (Finset.univ.image h) := by rw [himage]; exact hadm
  intro N
  obtain ⟨n, hn, i, j, hij, hpi, hpj⟩ := dhl_10000_2_tuple h hinj hadm' N
  refine ⟨n, hn, h i, (e i).2, h j, (e j).2, ?_, hpi, hpj⟩
  exact fun heq => hij (hinj heq)

/-- A simple fixed admissible tuple: the first `k` multiples of `k!`. -/
def factorialTuple (k : ℕ) (i : Fin k) : ℕ := k.factorial * i.val

theorem factorialTuple_injective (k : ℕ) : Function.Injective (factorialTuple k) := by
  intro i j hij
  apply Fin.ext
  exact Nat.mul_left_cancel (Nat.factorial_pos k) hij

theorem factorialTuple_admissible (k : ℕ) :
    Admissible (Finset.univ.image (factorialTuple k)) := by
  apply factorial_multiples_admissible k (Finset.univ.image (factorialTuple k))
  · rw [Finset.card_image_of_injective _ (factorialTuple_injective k)]
    simp
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_mul_right _ _

theorem factorialTuple_le (k : ℕ) (i : Fin k) : factorialTuple k i ≤ k.factorial * (k - 1) := by
  unfold factorialTuple
  exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt i.isLt)

/-- There are arbitrarily late consecutive prime gaps of size at most the
explicit (very nonoptimal) constant `10000! * 9999`. -/
theorem cofinal_bounded_prime_gaps :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ Nat.factorial 10000 * 9999 := by
  intro N
  let h := factorialTuple 10000
  have hinj : Function.Injective h := factorialTuple_injective 10000
  have hadm : Admissible (Finset.univ.image h) := factorialTuple_admissible 10000
  have hbound : ∀ i : Fin 10000, h i ≤ Nat.factorial 10000 * 9999 := by
    intro i
    simpa only [show 10000 - 1 = 9999 by norm_num] using factorialTuple_le 10000 i
  obtain ⟨n, hn, i, j, hij, hpi, hpj⟩ :=
    dhl_10000_2_tuple h hinj hadm (Nat.nth Nat.Prime N)
  have hneq : h i ≠ h j := fun heq => hij (hinj heq)
  rcases lt_or_gt_of_ne hneq with hij' | hji'
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpi hpj
      (show n + h i < n + h j by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    exact ⟨m, hNm, hgap.trans (by have := hbound j; omega)⟩
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpj hpi
      (show n + h j < n + h i by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    exact ⟨m, hNm, hgap.trans (by have := hbound i; omega)⟩

#print axioms exists_detector_witness
#print axioms tupleResidue_reduced
#print axioms dhl_10000_2_count
#print axioms dhl_10000_2_tuple
#print axioms dhl_10000_2
#print axioms factorialTuple_admissible
#print axioms cofinal_bounded_prime_gaps

end Maynard.BoundedGaps
