import Submission.Erdos975Model
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Data.ZMod.Basic

/-!
# A second eligible cubic for the strengthened divisor model

The polynomial is `10 * (X^3 - X) - 1`.  Its reduction modulo 3 is
irreducible; its lack of roots modulo 2, 3, 5, and 7 matches the local
exclusions in the non-polynomial countermodel.
-/
open Polynomial

namespace Erdos975CubicTen

theorem irreducible_from_map
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {f : R[X]} (hf : f.IsPrimitive)
    (hlc : φ f.leadingCoeff ≠ 0) (hi : Irreducible (f.map φ)) : Irreducible f := by
  constructor
  · intro h
    exact hi.not_isUnit (h.map (Polynomial.mapRingHom φ))
  · intro a b hab
    have hmul : φ (a.leadingCoeff * b.leadingCoeff) ≠ 0 := by
      simpa [← Polynomial.leadingCoeff_mul, ← hab] using hlc
    have hla : φ a.leadingCoeff ≠ 0 := by
      intro hz
      apply hmul
      simp [map_mul, hz]
    have hlb : φ b.leadingCoeff ≠ 0 := by
      intro hz
      apply hmul
      simp [map_mul, hz]
    have hm : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    rcases hi.isUnit_or_isUnit hm with ha | hb
    · left
      have hdeg : a.natDegree = 0 := by
        have h := Polynomial.natDegree_eq_zero_of_isUnit ha
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hla] at h
      have hc : Polynomial.C (a.coeff 0) ∣ f := by
        rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg, hab]
        exact dvd_mul_right a b
      have hu := hf (a.coeff 0) hc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.isUnit_C.mpr hu
    · right
      have hdeg : b.natDegree = 0 := by
        have h := Polynomial.natDegree_eq_zero_of_isUnit hb
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hlb] at h
      have hc : Polynomial.C (b.coeff 0) ∣ f := by
        rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg, hab]
        exact dvd_mul_left b a
      have hu := hf (b.coeff 0) hc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.isUnit_C.mpr hu

noncomputable def g : ℤ[X] := C 10 * (X ^ 3 - X) - 1

theorem deg_g : g.natDegree = 3 := by
  have h1 : ((X : ℤ[X]) ^ 3 - X).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  have h2 : (C (10 : ℤ) * ((X : ℤ[X]) ^ 3 - X)).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (10:ℤ) ≠ 0), h1]
  unfold g
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact h2
  · change (1 : ℤ[X]).natDegree < (C (10:ℤ) * ((X:ℤ[X]) ^ 3 - X)).natDegree
    rw [h2]
    norm_num

theorem lc_g : g.leadingCoeff = 10 := by
  rw [Polynomial.leadingCoeff, deg_g]
  norm_num [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

theorem prim_g : g.IsPrimitive := by
  intro a ha
  have hcoeff := (Polynomial.C_dvd_iff_dvd_coeff a g).mp ha 0
  have hconst : g.coeff 0 = -1 := by
    norm_num [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  rw [hconst] at hcoeff
  exact isUnit_of_dvd_unit hcoeff (isUnit_neg_one)

theorem mod_g : g.map (Int.castRingHom (ZMod 3)) =
    (X ^ 3 - X - 1 : (ZMod 3)[X]) := by
  have hten : (10 : ZMod 3) = 1 := by decide
  have hten' : (10 : (ZMod 3)[X]) = 1 := by
    calc
      (10 : (ZMod 3)[X]) = C (10 : ZMod 3) := by
        exact (map_ofNat (Polynomial.C : ZMod 3 →+* (ZMod 3)[X]) 10).symm
      _ = C 1 := by rw [hten]
      _ = 1 := by simp
  simp [g, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, hten']

theorem deg_mod : (X ^ 3 - X - 1 : (ZMod 3)[X]).natDegree = 3 := by
  have h1 : ((X : (ZMod 3)[X]) ^ 3 - X).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

theorem mod_irred : Irreducible (X ^ 3 - X - 1 : (ZMod 3)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [deg_mod]
  · intro x
    have heval : (X ^ 3 - X - 1 : (ZMod 3)[X]).eval x = x ^ 3 - x - 1 := by simp
    rw [Polynomial.IsRoot, heval]
    fin_cases x <;> decide

theorem irreducible_g : Irreducible g := by
  apply irreducible_from_map (Int.castRingHom (ZMod 3)) prim_g
  · rw [lc_g]
    change (10 : ZMod 3) ≠ 0
    decide
  · rw [mod_g]
    exact mod_irred


theorem local_exclusions :
    (∀ x : ZMod 2, 10 * (x ^ 3 - x) - 1 ≠ 0) ∧
    (∀ x : ZMod 3, 10 * (x ^ 3 - x) - 1 ≠ 0) ∧
    (∀ x : ZMod 5, 10 * (x ^ 3 - x) - 1 ≠ 0) ∧
    (∀ x : ZMod 7, 10 * (x ^ 3 - x) - 1 ≠ 0) := by
  constructor
  · intro x; fin_cases x <;> decide
  constructor
  · intro x; fin_cases x <;> decide
  constructor
  · intro x; fin_cases x <;> decide
  · intro x; fin_cases x <;> decide


/-- Unlike the model's CRT system, this polynomial has no root modulo 13. -/
theorem no_root_thirteen (x : ZMod 13) : 10 * (x ^ 3 - x) - 1 ≠ 0 := by
  fin_cases x <;> decide

theorem admissible :
    g.natDegree ≠ 0 ∧ Irreducible g ∧
    (∀ᶠ z : ℤ in Filter.atTop, 1 ≤ g.eval z) := by
  refine ⟨by rw [deg_g]; omega, irreducible_g, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℤ)] with z hz
  have hz2 : z ≤ z ^ 2 := by nlinarith
  have hz3 : z ^ 2 ≤ z ^ 3 := by
    have hm := mul_nonneg (sq_nonneg z) (show 0 ≤ z - 1 by omega)
    nlinarith
  simp only [g, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  nlinarith

#print axioms local_exclusions
#print axioms no_root_thirteen
#print axioms irreducible_g
#print axioms admissible
end Erdos975CubicTen
