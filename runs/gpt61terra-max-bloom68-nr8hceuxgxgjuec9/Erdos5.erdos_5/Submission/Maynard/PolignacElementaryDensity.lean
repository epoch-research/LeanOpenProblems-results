import Submission.Maynard.PolignacDensity
import Submission.GPY.TotientHarmonic

/-!
# A small numeral-only density bound for strong Polignac numbers

For a primorial `q = k#`, Euler's totient product satisfies
`q/φ(q) ≤ k`: its prime factors `p/(p-1)` are a subproduct of the telescoping
product over *all* integers from 2 through `k`.  This yields the concrete
lower-density coefficient `1/(1475*1476)`, far larger than the crude bound
obtained by estimating `q` itself.
-/

open Filter Finset Set Real
open scoped Topology BigOperators

set_option maxRecDepth 32768

namespace Maynard.PolignacElementaryDensity

open Maynard.PolignacDensity GPY.TotientHarmonic

/-- Euler's inverse local density factor, written for all natural inputs. -/
noncomputable def inverseFactor (n : ℕ) : ℝ := (1 - (n : ℝ)⁻¹)⁻¹

theorem inverseFactor_eq (n : ℕ) (hn : 2 ≤ n) :
    inverseFactor n = (n : ℝ) / ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp [inverseFactor]
  field_simp

theorem inverseFactor_ge_one (n : ℕ) (hn : 2 ≤ n) : 1 ≤ inverseFactor n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 1 := by linarith
  rw [inverseFactor_eq n hn]
  apply (le_div_iff₀ hp).2
  linarith

/-- The full integer product telescopes to its upper endpoint. -/
theorem full_inverse_product (m : ℕ) :
    (∏ n ∈ Finset.Icc 2 (m + 1), inverseFactor n) = (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Nat.cast_add, Nat.cast_one]
      rw [Finset.prod_Icc_succ_top (by omega) inverseFactor, ih]
      rw [inverseFactor_eq _ (by omega)]
      push_cast
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsub : (m : ℝ) + 1 + 1 - 1 = (m : ℝ) + 1 := by ring
      rw [hsub]
      field_simp

/-- The inverse totient density of a primorial is at most its cutoff. -/
theorem primorial_inverse_density_le (k : ℕ) (hk : 1 ≤ k) :
    (primorial k : ℝ) / ((primorial k).totient : ℝ) ≤ k := by
  let S := (primorial k).primeFactors
  let T := Finset.Icc 2 k
  have hsub : S ⊆ T := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ≤ k := hprime.dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, hpk⟩
  have hprod : (∏ p ∈ S, inverseFactor p) ≤ ∏ p ∈ T, inverseFactor p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hp
      exact (inverseFactor_ge_one p (Finset.mem_Icc.mp (hsub hp)).1).trans' (by norm_num)
    · intro p hp hpnot
      exact inverseFactor_ge_one p (Finset.mem_Icc.mp hp).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfull := full_inverse_product m
  rw [totient_ratio_eq_product _ (primorial_pos _)]
  change (∏ p ∈ S, inverseFactor p) ≤ ((m + 1 : ℕ) : ℝ)
  simpa only [T, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, hfull] using hprod

/-- The explicit symbolic coefficient is at least `1 / 2,177,100`. -/
theorem densityCoefficient_numeral_lower :
    1 / (2177100 : ℝ) ≤ densityCoefficient := by
  have hq : (0 : ℝ) < densityWheel := by exact_mod_cast primorial_pos 1476
  have hφ : (0 : ℝ) < densityWheel.totient := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos 1476)
  have hratio : (densityWheel : ℝ) / densityWheel.totient ≤ 1476 :=
    primorial_inverse_density_le 1476 (by norm_num)
  have hden : 0 < 1475 * ((densityWheel : ℝ) / densityWheel.totient) :=
    mul_pos (by norm_num) (div_pos hq hφ)
  have hdenle : 1475 * ((densityWheel : ℝ) / densityWheel.totient) ≤ 2177100 := by
    calc
      _ ≤ (1475 : ℝ) * 1476 := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = _ := by norm_num
  have heq : densityCoefficient = 1 / (1475 * ((densityWheel : ℝ) / densityWheel.totient)) := by
    dsimp [densityCoefficient]
    field_simp
  rw [heq]
  exact one_div_le_one_div_of_le hden hdenle

/-- A fixed elementary numerical density holds at all sufficiently large
scales for numbers repeated infinitely often as consecutive prime gaps. -/
theorem polignac_density_one_over_4354200 :
    ∀ᶠ X : ℕ in atTop, (1 : ℝ) / 4354200 ≤ (polignacCount X : ℝ) / (X : ℝ) := by
  have h := polignac_positive_lower_density (1 / 4354200) (by norm_num)
  have hlower := densityCoefficient_numeral_lower
  filter_upwards [h] with X hX
  linarith

#print axioms full_inverse_product
#print axioms primorial_inverse_density_le
#print axioms densityCoefficient_numeral_lower
#print axioms polignac_density_one_over_4354200

end Maynard.PolignacElementaryDensity
