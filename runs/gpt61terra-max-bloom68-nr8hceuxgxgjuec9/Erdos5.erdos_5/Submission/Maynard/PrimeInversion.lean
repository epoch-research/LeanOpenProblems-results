import Submission.Maynard.WeightedMobius
import Submission.Maynard.CoefficientInversion

/-!
# Exact transformation of Maynard's prime-coordinate variables

The `y^(m)` variables of the prime form are expressed exactly in terms of
the prescribed mass `y` data.  The kernel factors coordinatewise into the
weighted Möbius divisor intervals, and forces the selected coordinate of
the dual vector to be one.  This is the finite algebraic identity before
isolating the dominant slice or estimating any error.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeInversion

open Maynard.MultiMass Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.PrimeKernel Maynard.PrimeDiagonal
open Maynard.WeightedMobius GPY.DivisorHarmonic

/-- Product of the coordinate weights `μ(dᵢ)dᵢ/φ(dᵢ)`. -/
noncomputable def vectorWeightedMu {k : ℕ} (d : Fin k → ℕ) : ℝ :=
  ∏ j, weightedMu (d j)

/-- The transformed coefficient divided by its coordinate-totient product. -/
theorem coefficient_div_vectorPhi {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) :
    coefficient Y y d / vectorPhi d =
      vectorWeightedMu d *
        ∑ r ∈ Y, if VectorDvd d r then y r / vectorPhi r else 0 := by
  unfold coefficient vectorPhi vectorWeightedMu
  simp only [weightedMu_apply]
  rw [Finset.prod_div_distrib]
  ring

/-- The single-coordinate interval with the divisor fixed at one. -/
theorem sum_weightedMu_interval_one {R r : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (u : ℕ) :
    (∑ d ∈ Finset.Icc 1 R,
      if u ∣ d ∧ d ∣ r ∧ d = 1 then weightedMu d else 0) =
        if u = 1 then 1 else 0 := by
  classical
  have hR : 1 ≤ R := hr.trans_le hrR
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  calc
    _ = if u ∣ 1 ∧ 1 ∣ r ∧ (1 : ℕ) = 1 then weightedMu 1 else 0 := by
      apply Finset.sum_eq_single_of_mem 1 h1
      intro d hd hd1
      simp [hd1]
    _ = _ := by simp [Nat.dvd_one, weightedMu_apply]

/-- The coordinatewise interval kernel appearing in `y^(m)`. -/
noncomputable def primeIntervalKernel {k : ℕ} (i : Fin k)
    (u r : Fin k → ℕ) : ℝ := by
  classical
  exact ∏ j : Fin k,
    if j = i then (if u j = 1 then 1 else 0)
    else (if u j ∣ r j then ((μ (r j) : ℤ) : ℝ) * (u j : ℝ) / ((r j).totient : ℝ) else 0)

/-- Factoring the weighted divisor-interval kernel coordinate by coordinate. -/
theorem vector_weighted_interval {k R : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j ≤ R)
    (hsq : Squarefree (∏ j, r j)) :
    (∑ d ∈ boxTuples k R,
      if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then vectorWeightedMu d else 0) =
        primeIntervalKernel i u r := by
  classical
  have hcoord : ∀ j : Fin k, Squarefree (r j) := by
    intro j
    exact Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j)) hsq
  calc
    _ = ∑ d ∈ boxTuples k R, ∏ j : Fin k,
        if u j ∣ d j ∧ d j ∣ r j ∧ (j = i → d j = 1) then weightedMu (d j) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ j : Fin k, u j ∣ d j ∧ d j ∣ r j ∧ (j = i → d j = 1)) ↔
          VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 := by
        constructor
        · intro h
          exact ⟨fun j => (h j).1, fun j => (h j).2.1, (h i).2.2 rfl⟩
        · rintro ⟨h₁, h₂, h₃⟩ j
          exact ⟨h₁ j, h₂ j, fun hj => hj ▸ h₃⟩
      by_cases h : VectorDvd u d ∧ VectorDvd d r ∧ d i = 1
      · rw [if_pos h, if_pos (hiff.mpr h)]
        rfl
      · rw [if_neg h, if_neg (fun z => h (hiff.mp z))]
    _ = ∏ j : Fin k, ∑ d ∈ Finset.Icc 1 R,
        if u j ∣ d ∧ d ∣ r j ∧ (j = i → d = 1) then weightedMu d else 0 := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun j d => if u j ∣ d ∧ d ∣ r j ∧ (j = i → d = 1) then weightedMu d else 0)
    _ = primeIntervalKernel i u r := by
      unfold primeIntervalKernel
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using sum_weightedMu_interval_one (hr i) (hrR i) (u i)
      · simp only [hji, false_implies, and_true, if_false]
        exact sum_weightedMu_divisor_interval (hr j) (hrR j) (hcoord j) (u j)

/-- The same interval identity over the actual down-closed valid support. -/
theorem valid_weighted_interval {k R W : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hr : r ∈ validVectors k R W) :
    (∑ d ∈ validVectors k R W,
      if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then vectorWeightedMu d else 0) =
        primeIntervalKernel i u r := by
  classical
  have hbox : validVectors k R W ⊆ boxTuples k R := fun d hd =>
    (Finset.mem_filter.mp hd).1
  have hrbox' := Fintype.mem_piFinset.mp (hbox hr)
  have hpos : ∀ j, 0 < r j := fun j => (Finset.mem_Icc.mp (hrbox' j)).1
  have hbound : ∀ j, r j ≤ R := fun j => (Finset.mem_Icc.mp (hrbox' j)).2
  have hsq := (mem_validVectors_iff.mp hr).2.2.1
  calc
    _ = ∑ d ∈ boxTuples k R,
        if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then vectorWeightedMu d else 0 := by
      apply Finset.sum_subset hbox
      intro d hd hnot
      by_cases h : VectorDvd u d ∧ VectorDvd d r ∧ d i = 1
      · exact (hnot (valid_of_vectorDvd hr h.2.1)).elim
      · simp [h]
    _ = _ := vector_weighted_interval i u r hpos hbound hsq

/-- Exact finite expression of the prime dual variables in terms of the
chosen mass `y` data. -/
theorem primeDualY_coefficient_expansion {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (i : Fin k) (u : Fin k → ℕ) :
    primeDualY (validVectors k R W) (coefficient Y y) i u =
      vectorMu u * vectorG u *
        ∑ r ∈ Y, (y r / vectorPhi r) * primeIntervalKernel i u r := by
  classical
  let D := validVectors k R W
  unfold primeDualY
  congr 1
  calc
    _ = ∑ d ∈ D, ∑ r ∈ Y,
        if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [coefficient_div_vectorPhi Y y d]
      rw [Finset.mul_sum]
      by_cases hud : VectorDvd u d ∧ d i = 1
      · simp only [hud, if_true]
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hdr : VectorDvd d r <;> simp [hud.1, hud.2, hdr, mul_comm]
      · simp only [hud, if_false]
        apply Eq.symm
        apply Finset.sum_eq_zero
        intro r hr
        have hn : ¬ (VectorDvd u d ∧ VectorDvd d r ∧ d i = 1) :=
          fun h => hud ⟨h.1, h.2.2⟩
        simp [hn]
    _ = ∑ r ∈ Y, ∑ d ∈ D,
        if VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by rw [Finset.sum_comm]
    _ = ∑ r ∈ Y, (y r / vectorPhi r) * primeIntervalKernel i u r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← valid_weighted_interval i u r (hY hr), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : VectorDvd u d ∧ VectorDvd d r ∧ d i = 1 <;> simp [h]

/-- In particular this is the exact prime transformation of the actual
normalized-log samples. -/
theorem primeDualY_sampledCoefficient {k R W : ℕ}
    (F : (Fin k → ℝ) → ℝ) (i : Fin k) (u : Fin k → ℕ) :
    primeDualY (validVectors k R W) (sampledCoefficient R W F) i u =
      vectorMu u * vectorG u *
        ∑ r ∈ validVectors k R W,
          (sampledY R F r / vectorPhi r) * primeIntervalKernel i u r := by
  exact primeDualY_coefficient_expansion (validVectors k R W) (sampledY R F)
    (fun _ h => h) i u

#print axioms coefficient_div_vectorPhi
#print axioms sum_weightedMu_interval_one
#print axioms vector_weighted_interval
#print axioms valid_weighted_interval
#print axioms primeDualY_coefficient_expansion
#print axioms primeDualY_sampledCoefficient

end Maynard.PrimeInversion
