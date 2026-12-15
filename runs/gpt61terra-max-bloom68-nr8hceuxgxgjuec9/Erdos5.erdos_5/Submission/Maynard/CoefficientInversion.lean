import Submission.Maynard.MobiusInterval

/-!
# Exact inversion of the multidimensional Maynard coefficients

The inverse-form coefficients in `CoefficientSupport` and the forward
Selberg variables in `DualDiagonal` are genuine finite inverses on the
product-squarefree support.  In particular, the dual variable of the
sampled weights is exactly the sampled test on valid divisor vectors and
zero elsewhere.  This is an algebraic identity, with no asymptotics.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.CoefficientInversion

open Maynard.MultiMass Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.MobiusInterval GPY.DivisorHarmonic

/-- Positive coordinates give a nonzero vector denominator. -/
theorem vectorDen_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    0 < vectorDen d := by
  unfold vectorDen
  exact Finset.prod_pos (fun i hi => by exact_mod_cast hd i)

/-- The inverse coefficient divided by the coordinate product. -/
theorem coefficient_div_vectorDen {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    coefficient Y y d / vectorDen d =
      vectorMu d * ∑ r ∈ Y, if VectorDvd d r then y r / vectorPhi r else 0 := by
  have hden := (vectorDen_pos hd).ne'
  unfold coefficient vectorMu vectorPhi vectorDen at *
  rw [Finset.prod_mul_distrib]
  field_simp

/-- The Möbius interval sum may be taken over the actual valid support,
since every coordinatewise divisor of a valid vector is valid. -/
theorem valid_moebius_interval {k R W : ℕ} (u r : Fin k → ℕ)
    (hr : r ∈ validVectors k R W) :
    (∑ d ∈ validVectors k R W,
      if VectorDvd u d ∧ VectorDvd d r then vectorMu d else 0) =
        if u = r then vectorMu u else 0 := by
  classical
  have hbox : validVectors k R W ⊆ boxTuples k R := fun d hd =>
    (Finset.mem_filter.mp hd).1
  have hrbox : r ∈ boxTuples k R := hbox hr
  have hrbox' := Fintype.mem_piFinset.mp hrbox
  have hpos : ∀ i, 0 < r i := fun i => (Finset.mem_Icc.mp (hrbox' i)).1
  have hbound : ∀ i, r i ≤ R := fun i => (Finset.mem_Icc.mp (hrbox' i)).2
  have hsq := (mem_validVectors_iff.mp hr).2.2.1
  calc
    _ = ∑ d ∈ boxTuples k R,
        if VectorDvd u d ∧ VectorDvd d r then vectorMu d else 0 := by
      apply Finset.sum_subset hbox
      intro d hd hnot
      by_cases h : VectorDvd u d ∧ VectorDvd d r
      · exact (hnot (valid_of_vectorDvd hr h.2)).elim
      · simp [h]
    _ = _ := vector_moebius_interval u r hpos hbound hsq

/-- Reordering the forward transform of an inverse coefficient produces
the finite divisor-interval kernel. -/
theorem dualY_coefficient_expansion {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) :
    dualY (validVectors k R W) (coefficient Y y) u =
      vectorMu u * vectorPhi u *
        ∑ r ∈ Y, (y r / vectorPhi r) *
          (if u = r then vectorMu u else 0) := by
  classical
  let D := validVectors k R W
  have hexpand : ∀ d ∈ D,
      coefficient Y y d / vectorDen d =
        vectorMu d * ∑ r ∈ Y, if VectorDvd d r then y r / vectorPhi r else 0 := by
    intro d hd
    exact coefficient_div_vectorDen Y y ((mem_validVectors_iff.mp hd).1)
  unfold dualY
  congr 1
  calc
    _ = ∑ d ∈ D, ∑ r ∈ Y,
        if VectorDvd u d ∧ VectorDvd d r then
          (y r / vectorPhi r) * vectorMu d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hexpand d hd]
      rw [Finset.mul_sum]
      by_cases hud : VectorDvd u d
      · simp only [hud, if_true]
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hdr : VectorDvd d r <;> simp [hud, hdr, mul_comm]
      · simp only [hud, if_false]
        apply Eq.symm
        apply Finset.sum_eq_zero
        intro r hr
        simp [hud]
    _ = ∑ r ∈ Y, ∑ d ∈ D,
        if VectorDvd u d ∧ VectorDvd d r then
          (y r / vectorPhi r) * vectorMu d else 0 := by rw [Finset.sum_comm]
    _ = ∑ r ∈ Y, (y r / vectorPhi r) *
          (if u = r then vectorMu u else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← valid_moebius_interval u r (hY hr), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : VectorDvd u d ∧ VectorDvd d r <;> simp [h]

/-- Exact finite Möbius inversion: the dual variables of the inverse-form
coefficients are precisely the prescribed `y` values on `Y`, and vanish
outside `Y`. -/
theorem dualY_coefficient {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) :
    dualY (validVectors k R W) (coefficient Y y) u =
      if u ∈ Y then y u else 0 := by
  classical
  rw [dualY_coefficient_expansion Y y hY u]
  by_cases hu : u ∈ Y
  · rw [if_pos hu]
    have hsum : (∑ r ∈ Y, (y r / vectorPhi r) *
        (if u = r then vectorMu u else 0)) =
          (y u / vectorPhi u) * vectorMu u := by
      calc
        _ = (y u / vectorPhi u) * (if u = u then vectorMu u else 0) := by
          apply Finset.sum_eq_single_of_mem u hu
          intro r hr hru
          have hur : u ≠ r := Ne.symm hru
          simp [hur]
        _ = _ := by simp
    rw [hsum]
    have hvalid := hY hu
    have hsq := (mem_validVectors_iff.mp hvalid).2.2.1
    have hmu := vectorMu_sq_eq_one_of_divisor hsq (fun i => dvd_rfl)
    have hbox : u ∈ boxTuples k R := (Finset.mem_filter.mp hvalid).1
    have hphi := (vectorPhi_pos_of_mem_box hbox).ne'
    field_simp
    rw [hmu]
    ring
  · rw [if_neg hu]
    have hsum : (∑ r ∈ Y, (y r / vectorPhi r) *
        (if u = r then vectorMu u else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hur : u ≠ r := fun h => hu (h ▸ hr)
      simp [hur]
    rw [hsum, mul_zero]

/-- In particular the sampled coefficients recover the test at its
normalized-log sample, on the valid support, and zero off that support. -/
theorem dualY_sampledCoefficient {k R W : ℕ}
    (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℕ) :
    dualY (validVectors k R W) (sampledCoefficient R W F) u =
      if u ∈ validVectors k R W then sampledY R F u else 0 := by
  exact dualY_coefficient (validVectors k R W) (sampledY R F) (fun _ h => h) u

#print axioms coefficient_div_vectorDen
#print axioms valid_moebius_interval
#print axioms dualY_coefficient_expansion
#print axioms dualY_coefficient
#print axioms dualY_sampledCoefficient

end Maynard.CoefficientInversion
