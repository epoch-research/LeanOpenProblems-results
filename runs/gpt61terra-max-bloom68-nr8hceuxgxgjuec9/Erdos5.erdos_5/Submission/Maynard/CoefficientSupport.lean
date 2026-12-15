import Submission.Maynard.PresieveMargin
import Submission.Maynard.SmoothWitness
import Submission.GPY.DivisorHarmonic

/-!
# The multidimensional Maynard coefficient family

For a finite family of `y`-variables supported on positive divisor vectors,
define Maynard's inverse-form coefficients

`λ_d = (∏ μ(dᵢ)dᵢ) ∑_{r: dᵢ ∣ rᵢ} y_r / ∏ φ(rᵢ)`.

This module proves the exact support inheritance: a squarefree product
cutoff and coprimality to the pre-sieve modulus pass from `r` to `d`.
It also records the concrete sampling of a simplex test at normalized
logarithms.  No arithmetic main-term asymptotic is asserted here.
-/

open Finset Filter
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.CoefficientSupport

open Maynard.MultiSieve Maynard.MultiMass GPY.DivisorHarmonic

/-- Coordinatewise divisibility of divisor vectors. -/
def VectorDvd {k : ℕ} (d r : Fin k → ℕ) : Prop := ∀ i, d i ∣ r i

instance vectorDvdDecidable {k : ℕ} (d r : Fin k → ℕ) : Decidable (VectorDvd d r) := by
  unfold VectorDvd
  infer_instance


/-- All positive divisor vectors in the product cutoff with squarefree
product coprime to the pre-sieve modulus. -/
noncomputable def validVectors (k R W : ℕ) : Finset (Fin k → ℕ) :=
  (boxTuples k R).filter (fun d =>
    (∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Nat.Coprime W (∏ i, d i))

theorem mem_validVectors_iff {k R W : ℕ} {d : Fin k → ℕ} :
    d ∈ validVectors k R W ↔
      (∀ i, 0 < d i) ∧ (∏ i, d i) ≤ R ∧
        Squarefree (∏ i, d i) ∧ Nat.Coprime W (∏ i, d i) := by
  classical
  simp only [validVectors, Finset.mem_filter, boxTuples, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hbox, hR, hsq, hcop⟩
    exact ⟨fun i => (hbox i).1, hR, hsq, hcop⟩
  · rintro ⟨hpos, hR, hsq, hcop⟩
    refine ⟨?_, hR, hsq, hcop⟩
    intro i
    have hp : 0 < ∏ j, d j := Finset.prod_pos (fun j hj => hpos j)
    have hdi : d i ≤ ∏ j, d j :=
      Nat.le_of_dvd hp (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    exact ⟨hpos i, hdi.trans hR⟩

/-- Coordinatewise divisibility implies divisibility of the products. -/
theorem vectorProduct_dvd {k : ℕ} {d r : Fin k → ℕ} (h : VectorDvd d r) :
    (∏ i, d i) ∣ ∏ i, r i :=
  Finset.prod_dvd_prod_of_dvd d r (fun i hi => h i)

/-- A coordinatewise divisor of a valid vector is valid. -/
theorem valid_of_vectorDvd {k R W : ℕ} {d r : Fin k → ℕ}
    (hr : r ∈ validVectors k R W) (hdr : VectorDvd d r) :
    d ∈ validVectors k R W := by
  have hr' := mem_validVectors_iff.mp hr
  have hprod := vectorProduct_dvd hdr
  have hpos (i : Fin k) : 0 < d i :=
    Nat.pos_of_ne_zero (fun hz => by
      have : d i ∣ r i := hdr i
      rw [hz, zero_dvd_iff] at this
      exact (hr'.1 i).ne' this)
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i hi => hr'.1 i)
  have hle : (∏ i, d i) ≤ R := (Nat.le_of_dvd hp hprod).trans hr'.2.1
  exact mem_validVectors_iff.mpr ⟨hpos, hle,
    Squarefree.squarefree_of_dvd hprod hr'.2.2.1,
    Nat.Coprime.of_dvd_right hprod hr'.2.2.2⟩

/-- Maynard's inverse-form coefficient, using a finite `y` support. -/
noncomputable def coefficient {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ := by
  classical
  exact (∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)) *
    ∑ r ∈ Y, if VectorDvd d r then
      y r / ∏ i, ((r i).totient : ℝ) else 0

/-- Any coefficient outside the allowed product-squarefree, coprime cutoff
vanishes, provided the `y`-support is allowed. -/
theorem coefficient_zero_of_not_valid {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) {d : Fin k → ℕ}
    (hd : d ∉ validVectors k R W) : coefficient Y y d = 0 := by
  classical
  unfold coefficient
  have hsum : (∑ r ∈ Y, if VectorDvd d r then
      y r / ∏ i, ((r i).totient : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hnot : ¬ VectorDvd d r := fun h => hd (valid_of_vectorDvd (hY hr) h)
    simp [hnot]
  rw [hsum, mul_zero]

/-- Sampling a real test at normalized logarithmic divisor coordinates. -/
noncomputable def sampledY {k : ℕ} (R : ℕ)
    (F : (Fin k → ℝ) → ℝ) (r : Fin k → ℕ) : ℝ :=
  F (fun i => Real.log (r i : ℝ) / Real.log (R : ℝ))

/-- The concrete Maynard weights attached to a test function, product
cutoff and pre-sieve modulus. -/
noncomputable def sampledCoefficient {k : ℕ} (R W : ℕ)
    (F : (Fin k → ℝ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  coefficient (validVectors k R W) (sampledY R F) d

theorem sampledCoefficient_zero_of_not_valid {k R W : ℕ}
    (F : (Fin k → ℝ) → ℝ) {d : Fin k → ℕ}
    (hd : d ∉ validVectors k R W) : sampledCoefficient R W F d = 0 :=
  coefficient_zero_of_not_valid (validVectors k R W) (sampledY R F) (fun _ h => h) hd

/-- A bounded nonnegative real test gives bounded sampled `y`-variables. -/
theorem sampledY_abs_le_one {k R : ℕ} (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (r : Fin k → ℕ) :
    |sampledY R F r| ≤ 1 := by
  unfold sampledY
  rw [abs_of_nonneg (hF _).1]
  exact (hF _).2

#print axioms mem_validVectors_iff
#print axioms vectorProduct_dvd
#print axioms valid_of_vectorDvd
#print axioms coefficient_zero_of_not_valid
#print axioms sampledCoefficient_zero_of_not_valid
#print axioms sampledY_abs_le_one

end Maynard.CoefficientSupport
