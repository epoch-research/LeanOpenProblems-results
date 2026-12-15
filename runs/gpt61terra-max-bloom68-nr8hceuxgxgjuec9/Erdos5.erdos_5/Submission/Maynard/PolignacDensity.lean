import Submission.Maynard.PolignacTuples
import Submission.Maynard.GreedyDifferenceCover
import Submission.Maynard.CoprimeBlockCount

/-!
# Positive lower density of strong Polignac numbers

A strong Polignac number is a positive integer occurring infinitely often as
an actual consecutive prime gap.  Every 1,476 distinct residues coprime to the
primorial through 1,476 contain a strong Polignac difference.  An ordered
greedy covering and the exact complete-block totient count therefore give a
finite inequality, and hence an explicit positive lower asymptotic density.
The primorial and totient are left symbolic; no numerical evaluation is needed.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.PolignacDensity

open Maynard.StrongPolignac Maynard.PolignacTuples
open Maynard.GreedyDifferenceCover Maynard.NaturalDifferenceDensity
open Maynard.CoprimeBlockCount GPY.SingularSubsets

/-- The strong Polignac numbers, i.e. repeated consecutive prime gaps. -/
def polignacSet : Set ℕ := {d | IsPolignac d}

/-- Number of strong Polignac numbers in `[0,X]`. -/
noncomputable def polignacCount (X : ℕ) : ℕ := countUpTo polignacSet X

/-- The fixed primorial wheel used in the positive-density estimate. -/
def densityWheel : ℕ := primorial 1476

/-- An explicit positive lower density, not evaluated numerically. -/
noncomputable def densityCoefficient : ℝ :=
  (densityWheel.totient : ℝ) / (1475 * (densityWheel : ℝ))

/-- The density coefficient is strictly positive. -/
theorem densityCoefficient_pos : 0 < densityCoefficient := by
  have hq : 0 < densityWheel := primorial_pos 1476
  have hφ : (0 : ℝ) < densityWheel.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hqr : (0 : ℝ) < densityWheel := by exact_mod_cast hq
  exact div_pos hφ (mul_pos (by norm_num) hqr)

/-- Finite explicit lower bound: every full wheel block contributes
`φ(q)` eligible shifts, and at most 1,475 greedy representatives cover the
eligible shifts by strong Polignac differences. -/
theorem polignac_count_finite (X : ℕ) :
    (X / densityWheel) * densityWheel.totient ≤
      1475 * (polignacCount X + 1) := by
  classical
  let A := (Finset.Icc 0 X).filter (fun a => densityWheel.Coprime a)
  have hA : ∀ x ∈ A, x ≤ X := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hpair : ∀ U : Finset ℕ, U ⊆ A → U.card = 1476 →
      ∃ x ∈ U, ∃ y ∈ U, x < y ∧ y - x ∈ polignacSet := by
    intro U hUA hcard
    apply coprime_tuple_has_polignac_difference U hcard
    intro a ha
    exact (Finset.mem_filter.mp (hUA ha)).2
  have hcover := eligible_card_le_difference_count polignacSet A X 1476
    (by norm_num) hA hpair
  have hblocks := card_coprime_up_to_lower densityWheel X
  exact hblocks.trans (by simpa only [Nat.reduceSub, polignacCount] using hcover)

/-- A real linear lower bound with an explicit bounded error, valid at every
scale. -/
theorem polignac_count_linear (X : ℕ) :
    densityCoefficient * (X : ℝ) - (1 + (densityWheel.totient : ℝ) / 1475) ≤
      (polignacCount X : ℝ) := by
  have hq : 0 < densityWheel := primorial_pos 1476
  have hqr : (0 : ℝ) < densityWheel := by exact_mod_cast hq
  have hφ : (0 : ℝ) ≤ densityWheel.totient := by positivity
  have hqX : X ≤ densityWheel * (X / densityWheel + 1) := by
    have hmod := Nat.mod_lt X hq
    have hdiv := Nat.mod_add_div X densityWheel
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqXr : (X : ℝ) ≤ (densityWheel : ℝ) * ((X / densityWheel : ℕ) + 1) := by
    exact_mod_cast hqX
  have hdiv : (X : ℝ) / (densityWheel : ℝ) ≤ (X / densityWheel : ℕ) + 1 := by
    apply (div_le_iff₀ hqr).2
    rw [mul_comm]
    exact hqXr
  have hprod := mul_le_mul_of_nonneg_right hdiv hφ
  have hfinite : ((X / densityWheel : ℕ) : ℝ) * densityWheel.totient ≤
      1475 * ((polignacCount X : ℝ) + 1) := by
    exact_mod_cast polignac_count_finite X
  dsimp [densityCoefficient]
  have heq : (densityWheel.totient : ℝ) / (1475 * (densityWheel : ℝ)) * (X : ℝ) =
      ((X : ℝ) / (densityWheel : ℝ)) * (densityWheel.totient : ℝ) / 1475 := by
    field_simp
  rw [heq]
  linarith

/-- Every lower density strictly below the explicit positive coefficient is
achieved eventually.  In particular the strong Polignac numbers have
positive lower asymptotic density among all natural numbers. -/
theorem polignac_positive_lower_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      densityCoefficient - ε ≤ (polignacCount X : ℝ) / (X : ℝ) := by
  let B : ℝ := 1 + (densityWheel.totient : ℝ) / 1475
  have hlim : Tendsto (fun X : ℕ => B / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const hε] with X hX hsmall
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlinear := polignac_count_linear X
  change densityCoefficient * (X : ℝ) - B ≤ (polignacCount X : ℝ) at hlinear
  have hdiv : densityCoefficient - B / (X : ℝ) ≤
      (polignacCount X : ℝ) / (X : ℝ) := by
    apply (le_div_iff₀ hXpos).2

    have hXne : (X : ℝ) ≠ 0 := hXpos.ne'
    field_simp
    linarith
  linarith

/-- A completely numeral-only (very small) lower bound for the coefficient.
The power is not expanded: the elementary primorial bound and `φ(q) ≥ 1`
suffice. -/
theorem densityCoefficient_explicit_lower :
    1 / (1475 * (4 : ℝ) ^ 1476) ≤ densityCoefficient := by
  have hq : 0 < densityWheel := primorial_pos 1476
  have hqr : (0 : ℝ) < densityWheel := by exact_mod_cast hq
  have hφ : (1 : ℝ) ≤ densityWheel.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hqbound : (densityWheel : ℝ) ≤ (4 : ℝ) ^ 1476 := by
    have h : densityWheel ≤ 4 ^ 1476 := primorial_le_four_pow 1476
    exact_mod_cast h
  have hden : 0 < 1475 * (densityWheel : ℝ) := mul_pos (by norm_num) hqr
  have hdenbound : 1475 * (densityWheel : ℝ) ≤ 1475 * (4 : ℝ) ^ 1476 :=
    mul_le_mul_of_nonneg_left hqbound (by norm_num)
  calc
    1 / (1475 * (4 : ℝ) ^ 1476) ≤ 1 / (1475 * (densityWheel : ℝ)) :=
      one_div_le_one_div_of_le hden hdenbound
    _ ≤ (densityWheel.totient : ℝ) / (1475 * (densityWheel : ℝ)) :=
      div_le_div_of_nonneg_right hφ hden.le
    _ = densityCoefficient := rfl

/-- A concrete numeral-only positive density works eventually; this is a
weaker but fully explicit corollary of the symbolic coefficient bound. -/
theorem polignac_numerical_positive_density :
    ∀ᶠ X : ℕ in atTop,
      1 / (2950 * (4 : ℝ) ^ 1476) ≤ (polignacCount X : ℝ) / (X : ℝ) := by
  let ε : ℝ := 1 / (2950 * (4 : ℝ) ^ 1476)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbound := densityCoefficient_explicit_lower
  have heq : 1 / (1475 * (4 : ℝ) ^ 1476) = 2 * ε := by
    dsimp [ε]
    ring
  rw [heq] at hbound
  filter_upwards [polignac_positive_lower_density ε hε] with X hX
  linarith


#print axioms densityCoefficient_pos
#print axioms polignac_count_finite
#print axioms polignac_count_linear
#print axioms polignac_positive_lower_density
#print axioms densityCoefficient_explicit_lower
#print axioms polignac_numerical_positive_density

end Maynard.PolignacDensity
