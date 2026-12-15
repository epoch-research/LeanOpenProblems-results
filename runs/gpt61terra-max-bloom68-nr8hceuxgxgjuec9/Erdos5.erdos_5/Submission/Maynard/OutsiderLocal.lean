import Submission.Maynard.OutsiderReduction
import Submission.Maynard.SeparatedLocal

/-!
# Exact local form for an outside prime

For a wheel-separated tuple, the reduced root for an extra prime at shift `s`
exists precisely when the coordinate lcm moduli are pairwise coprime and each
is coprime to the corresponding shift distance `|s-hᵢ|`.  This is an exact
finite identity.  It exposes the arithmetic quadratic form that remains to
be averaged over outside shifts; no asymptotic or upper bound is asserted.
-/

open Finset Set
open scoped BigOperators

namespace Maynard.OutsiderLocal

open Maynard.MultiSieve Maynard.MultiCRT Maynard.MultiProgressions
open Maynard.Presieve Maynard.PresieveLocal Maynard.SeparatedLocal
open Maynard.OutsiderBV

/-- A common divisor of a translated value and a shift distance divides the
other translated value. -/
theorem dvd_other_shift_of_dvd_distance {p n a b : ℕ}
    (hpa : p ∣ n + a) (hdist : p ∣ Nat.dist a b) : p ∣ n + b := by
  rcases le_total a b with hab | hba
  · have hd : p ∣ (n + b) - (n + a) := by
      simpa only [Nat.add_sub_add_left, Nat.dist_eq_sub_of_le hab] using hdist
    have he : n + b = (n + a) + ((n + b) - (n + a)) := by omega
    rw [he]
    exact dvd_add hpa hd
  · have hd : p ∣ (n + a) - (n + b) := by
      simpa only [Nat.add_sub_add_left, Nat.dist_eq_sub_of_le_right hba] using hdist
    have he : (n + a) - ((n + a) - (n + b)) = n + b := by omega
    simpa only [he] using Nat.dvd_sub hpa hd

/-- If `q` divides `n+a`, coprimality of `n+s` to `q` depends only on the
shift distance `|s-a|`. -/
theorem coprime_shift_iff_distance {n a s q : ℕ} (hq : q ∣ n + a) :
    Nat.Coprime (n + s) q ↔ Nat.Coprime (Nat.dist s a) q := by
  constructor
  · intro hc
    apply Nat.coprime_of_dvd
    intro p hp hpdist hpq
    have hpa : p ∣ n + a := hpq.trans hq
    have hps : p ∣ n + s := dvd_other_shift_of_dvd_distance hpa (by
      simpa only [Nat.dist_comm] using hpdist)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hps hpq)
  · intro hc
    apply Nat.coprime_of_dvd
    intro p hp hps hpq
    have hpa : p ∣ n + a := hpq.trans hq
    have hpdist : p ∣ Nat.dist s a := dvd_shift_distance hps hpa
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpdist hpq)

/-- Coordinate lcms are unchanged by adding a first divisor equal to one. -/
theorem outsider_coordLcm {k : ℕ} (d e : Fin k → ℕ) :
    coordLcm (extendVector 1 d) (extendVector 1 e) = extendVector 1 (coordLcm d e) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [coordLcm, extendVector]
  | succ j => simp [coordLcm, extendVector]

theorem outsider_commonModulus {k : ℕ} (d e : Fin k → ℕ) :
    commonModulus (extendVector 1 d) (extendVector 1 e) = commonModulus d e := by
  rw [commonModulus_extend, Nat.lcm_one_left]

theorem outsider_system_iff {k : ℕ} (s : ℕ) (h d e : Fin k → ℕ) (n : ℕ) :
    DividesShifts (outsiderShifts s h)
      (coordLcm (extendVector 1 d) (extendVector 1 e)) n ↔
        DividesShifts h (coordLcm d e) n := by
  rw [outsider_coordLcm]
  exact outsider_divides_iff s h (coordLcm d e) n

/-- On a soluble pairwise-coprime system, the outsider reduced-root condition
is exactly coordinatewise coprimality to the shift distances. -/
theorem outsider_coprime_iff_distances {k : ℕ} (s : ℕ) (h d e : Fin k → ℕ)
    (hpair : PairwiseCoordinates d e) {n : ℕ}
    (hn : DividesShifts h (coordLcm d e) n) :
    Nat.Coprime (n + s) (commonModulus d e) ↔
      ∀ i : Fin k, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i) := by
  rw [commonModulus_eq_prod d e hpair, Nat.coprime_prod_right_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' (fun i => coprime_shift_iff_distance (hn i))

/-- The exact outside-prime root indicator after the old shifts have been
separated by `W`. -/
theorem outsider_reducedRoots_card {k W : ℕ} (s : ℕ) (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    (reducedSystemRoots (outsiderShifts s h) (extendVector 1 d) (extendVector 1 e) 0).card =
      if PairwiseCoordinates d e ∧
          (∀ i, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i)) then 1 else 0 := by
  classical
  have hq : 0 < commonModulus (extendVector 1 d) (extendVector 1 e) := by
    rw [outsider_commonModulus]
    exact commonModulus_pos d e hd he
  have hiff : (reducedSystemRoots (outsiderShifts s h)
      (extendVector 1 d) (extendVector 1 e) 0).Nonempty ↔
      PairwiseCoordinates d e ∧
        (∀ i, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i)) := by
    rw [reduced_roots_nonempty_iff_solution _ _ _ _ hq]
    constructor
    · rintro ⟨n, hn, hc⟩
      have hn' := (outsider_system_iff s h d e n).mp hn
      have hpair := pairwise_of_solution h d e hsep hcop hn'
      have hc' : Nat.Coprime (n + s) (commonModulus d e) := by
        simpa only [outsiderShifts, Fin.cons_zero, outsider_commonModulus] using hc
      exact ⟨hpair, (outsider_coprime_iff_distances s h d e hpair hn').mp hc'⟩
    · rintro ⟨hpair, hdist⟩
      obtain ⟨n, hn⟩ := solution_of_pairwise h d e hd he hpair
      have hc := (outsider_coprime_iff_distances s h d e hpair hn).mpr hdist
      refine ⟨n, (outsider_system_iff s h d e n).mpr hn, ?_⟩
      simpa only [outsiderShifts, Fin.cons_zero, outsider_commonModulus] using hc
  by_cases hp : PairwiseCoordinates d e ∧
      (∀ i, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i))
  · have hn := hiff.mpr hp
    have hpos := Finset.card_pos.mpr hn
    have hle := reducedSystemRoots_card_le_one (outsiderShifts s h)
      (extendVector 1 d) (extendVector 1 e) 0
    have hc : (reducedSystemRoots (outsiderShifts s h)
        (extendVector 1 d) (extendVector 1 e) 0).card = 1 := by omega
    simp [hp, hc]
  · have hn : ¬ (reducedSystemRoots (outsiderShifts s h)
        (extendVector 1 d) (extendVector 1 e) 0).Nonempty := fun hne => hp (hiff.mp hne)
    have hz : (reducedSystemRoots (outsiderShifts s h)
        (extendVector 1 d) (extendVector 1 e) 0).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hp, hz]

/-- The finite quadratic form left by the outside prime. -/
noncomputable def outsiderLocalForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e ∧
      (∀ i, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i)) then
      coeff d * coeff e / ((commonModulus d e).totient : ℝ) else 0

/-- With a reduced wheel residue, the exact outside main term is the
explicit quadratic form times `X/φ(W)`. -/
theorem outsiderMain_eq_form_of_reduced {k W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ i, d i))
    (hsep : SeparatesDifferences h W) (hred : Nat.Coprime (v + s) W) :
    outsiderMain X W v D coeff h s =
      ((X : ℝ) / (W.totient : ℝ)) * outsiderLocalForm D coeff h s := by
  classical
  have hp' : ∀ d ∈ extendSupport 1 D, ∀ i, 0 < d i := by
    intro d hd i
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    induction i using Fin.cases with
    | zero => simp [extendVector]
    | succ j => simpa [extendVector] using hpos e he j
  have hc' : ∀ d ∈ extendSupport 1 D, Nat.Coprime W (∏ i, d i) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    simpa only [extendVector_product, one_mul] using hcop e he
  have hred' : Nat.Coprime (v + outsiderShifts s h (0 : Fin (k + 1))) W := by
    simpa [outsiderShifts] using hred
  unfold outsiderMain
  rw [prePrimeMain_eq hW X v _ _ _ _ hp' hc' hred']
  unfold primeMain extendSupport
  rw [Finset.sum_image (extendVector_injective 1).injOn]
  simp_rw [Finset.sum_image (extendVector_injective 1).injOn]
  unfold outsiderLocalForm
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hce (f : Fin k → ℕ) : extendCoeff coeff (extendVector 1 f) = coeff f := by
    simp [extendCoeff, extendVector]
  simp only [hce]
  have hc := coprime_commonModulus W d e (hcop d hd) (hcop e he)
  unfold primeLocal
  rw [outsider_reducedRoots_card s h d e (hpos d hd) (hpos e he) hsep hc,
    outsider_commonModulus]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] <;> ring

/-- A nonreduced pre-sieve residue contributes no prime local main term.
This holds for arbitrary finite support and coefficients: every purported
reduced root would force the selected shift to be coprime to the wheel. -/
theorem prePrimeMain_eq_zero_of_not_reduced {k W : ℕ} (hW : 0 < W)
    (X v : ℕ) (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (i : Fin k) (hnot : ¬ Nat.Coprime (v + h i) W) :
    prePrimeMain X W v D coeff h i = 0 := by
  classical
  have hzero (d e : Fin k → ℕ) :
      reducedSystemRoots (extendShifts W v h) (extendVector W d)
        (extendVector W e) i.succ = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨n, hn⟩
    have hn' := Finset.mem_filter.mp hn
    have hsys := (Finset.mem_filter.mp hn'.1).2
    have hmod := ((extend_system_iff hW v h d e n).mp hsys).1
    have hWdvd : W ∣ commonModulus (extendVector W d) (extendVector W e) := by
      rw [commonModulus_extend]
      exact Nat.dvd_lcm_left _ _
    have hc : Nat.Coprime (n + h i) W := by
      have hc' := Nat.Coprime.of_dvd_right hWdvd hn'.2
      simpa only [extendShifts, Fin.cons_succ] using hc'
    exact hnot ((coprime_congr (hmod.add_right (h i))).mp hc)
  unfold prePrimeMain primeMain extendSupport
  rw [Finset.sum_image (extendVector_injective W).injOn]
  simp_rw [Finset.sum_image (extendVector_injective W).injOn]
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro e he
  simp only [primeLocal, hzero, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]

/-- Unified exact outsider formula, including the vanishing of nonreduced
wheel classes.  No sign or asymptotic claim is made for the local form. -/
theorem outsiderMain_eq_form {k W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ i, d i))
    (hsep : SeparatesDifferences h W) :
    outsiderMain X W v D coeff h s =
      if Nat.Coprime (v + s) W then
        ((X : ℝ) / (W.totient : ℝ)) * outsiderLocalForm D coeff h s else 0 := by
  classical
  by_cases hred : Nat.Coprime (v + s) W
  · simpa only [if_pos hred] using
      outsiderMain_eq_form_of_reduced hW X v D coeff h s hpos hcop hsep hred
  · rw [if_neg hred]
    unfold outsiderMain
    apply prePrimeMain_eq_zero_of_not_reduced hW
    simpa only [outsiderShifts, Fin.cons_zero] using hred

#print axioms prePrimeMain_eq_zero_of_not_reduced
#print axioms outsiderMain_eq_form

#print axioms dvd_other_shift_of_dvd_distance
#print axioms coprime_shift_iff_distance
#print axioms outsider_reducedRoots_card
#print axioms outsiderMain_eq_form_of_reduced

end Maynard.OutsiderLocal
