import Mathlib

/-!
# A harmonic bound for squarefree divisor multiplicities

This is the elementary divisor estimate used after Cauchy–Schwarz in GPY.
For a squarefree `q`, `A^ω(q)` counts ordered `A`-tuples of positive
integers with product `q`.  Expanding the harmonic sum to the `A`th power
and dropping the product restriction gives

`∑_{q ≤ Y, squarefree} A^ω(q)/q ≤ (1 + log Y)^A`.

The proof needs no prime number theorem and is valid for all natural `A,Y`,
including `A = 0` and `Y = 0`.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace GPY.DivisorHarmonic

/-- All `A`-tuples whose entries are in `[1,Y]`. -/
noncomputable def boxTuples (A Y : ℕ) : Finset (Fin A → ℕ) :=
  Fintype.piFinset (fun _ : Fin A => Finset.Icc 1 Y)

/-- The product map on a tuple. -/
def tupleProduct {A : ℕ} (f : Fin A → ℕ) : ℕ := ∏ i, f i

/-- If `1 ≤ q ≤ Y`, the factor tuples of product `q` are exactly the fiber
of the product map inside the `Y`-box. -/
theorem factorTuples_eq_box_fiber (A Y q : ℕ) (hq : q ∈ Finset.Icc 1 Y) :
    Nat.finMulAntidiag A q = (boxTuples A Y).filter (fun f => tupleProduct f = q) := by
  classical
  have hq' := Finset.mem_Icc.mp hq
  have hqpos : 0 < q := by omega
  ext f
  constructor
  · intro hf
    apply Finset.mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      have hfi0 := Nat.ne_zero_of_mem_finMulAntidiag hf i
      have hfid := Nat.dvd_of_mem_finMulAntidiag hf i
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hfi0,
        (Nat.le_of_dvd hqpos hfid).trans hq'.2⟩
    · exact (Nat.mem_finMulAntidiag.mp hf).1
  · intro hf
    apply Nat.mem_finMulAntidiag.mpr
    exact ⟨(Finset.mem_filter.mp hf).2, hqpos.ne'⟩

/-- The sum over all factor tuples in the box is a power of the harmonic sum. -/
theorem sum_box_reciprocal_product (A Y : ℕ) :
    (∑ f ∈ boxTuples A Y, 1 / (tupleProduct f : ℝ)) =
      (∑ n ∈ Finset.Icc 1 Y, 1 / (n : ℝ)) ^ A := by
  classical
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro f hf
  simp [tupleProduct, Nat.cast_prod, Finset.prod_inv_distrib]

/-- Finite harmonic majorant for powers of the number of prime factors of
squarefree integers. -/
theorem sum_squarefree_factorWeight_le_harmonic (A Y : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Y).filter Squarefree,
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ))) ≤ (harmonic Y : ℝ) ^ A := by
  classical
  let T := (Finset.Icc 1 Y).filter Squarefree
  let B := boxTuples A Y
  let P : (Fin A → ℕ) → ℕ := tupleProduct
  let w : (Fin A → ℕ) → ℝ := fun f => 1 / (P f : ℝ)
  have hfiber (q : ℕ) (hq : q ∈ T) :
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ)) =
        ∑ f ∈ B.filter (fun f => P f = q), w f := by
    have hq' := Finset.mem_filter.mp hq
    have hs : Squarefree q := hq'.2
    have he := factorTuples_eq_box_fiber A Y q hq'.1
    rw [← he]
    have hsum : (∑ f ∈ Nat.finMulAntidiag A q, w f) =
        ((Nat.finMulAntidiag A q).card : ℝ) * (1 / (q : ℝ)) := by
      calc
        _ = ∑ _f ∈ Nat.finMulAntidiag A q, 1 / (q : ℝ) := by
          apply Finset.sum_congr rfl
          intro f hf
          have hp : tupleProduct f = q := (Nat.mem_finMulAntidiag.mp hf).1
          change 1 / (tupleProduct f : ℝ) = 1 / (q : ℝ)
          rw [hp]
        _ = _ := by simp
    rw [hsum, Nat.card_finMulAntidiag_of_squarefree hs]
    ring
  have hmajor :
      (∑ f ∈ B.filter (fun f => P f ∈ T), w f) ≤ ∑ f ∈ B, w f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro f hf hnot
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hsum : (∑ f ∈ B, w f) = (harmonic Y : ℝ) ^ A := by
    have hh : (∑ n ∈ Finset.Icc 1 Y, 1 / (n : ℝ)) = (harmonic Y : ℝ) := by
      simp [harmonic_eq_sum_Icc, one_div]
    change (∑ f ∈ boxTuples A Y, 1 / (tupleProduct f : ℝ)) = (harmonic Y : ℝ) ^ A
    rw [sum_box_reciprocal_product, hh]
  calc
    _ = ∑ q ∈ T, ∑ f ∈ B.filter (fun f => P f = q), w f := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hfiber q hq
    _ = ∑ f ∈ B.filter (fun f => P f ∈ T), w f :=
      Finset.sum_fiberwise_eq_sum_filter B T P w
    _ ≤ ∑ f ∈ B, w f := hmajor
    _ = _ := hsum

/-- The explicit `log`-power form corresponding to GPY equation (9.13). -/
theorem sum_squarefree_factorWeight_le_log (A Y : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Y).filter Squarefree,
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ))) ≤
      (1 + Real.log (Y : ℝ)) ^ A := by
  apply (sum_squarefree_factorWeight_le_harmonic A Y).trans
  apply pow_le_pow_left₀
  · have hh : (harmonic Y : ℝ) = ∑ n ∈ Finset.Icc 1 Y, (n : ℝ)⁻¹ := by
      simp [harmonic_eq_sum_Icc]
    rw [hh]
    exact Finset.sum_nonneg (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  · exact harmonic_le_one_add_log Y

#print axioms factorTuples_eq_box_fiber
#print axioms sum_box_reciprocal_product
#print axioms sum_squarefree_factorWeight_le_harmonic
#print axioms sum_squarefree_factorWeight_le_log

end GPY.DivisorHarmonic
