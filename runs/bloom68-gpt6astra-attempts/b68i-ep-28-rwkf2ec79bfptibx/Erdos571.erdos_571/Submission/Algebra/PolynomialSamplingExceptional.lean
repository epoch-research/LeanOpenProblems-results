/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.PolynomialSamplingBasic

/-!
# Exceptional polynomial loci in finite coefficient spaces

Schwartz–Zippel in Mathlib uses `Fin n` variables. Here it is reindexed to an
arbitrary finite variable type, including the product indexing the coefficients
of a box-polynomial family. The bound is stated without division, and therefore
also handles the zero-variable case without special conventions.
-/

noncomputable section

namespace Erdos571Proof.PolynomialSampling

open Finset

open Classical in
/-- The zero locus of a polynomial in a finite affine space. -/
def exceptionalSet {I K : Type*} [Fintype I] [Fintype K] [CommSemiring K]
    (Δ : MvPolynomial I K) : Finset (I → K) :=
  Finset.univ.filter (fun c => MvPolynomial.eval c Δ = 0)

@[simp] theorem mem_exceptionalSet {I K : Type*} [Fintype I] [Fintype K] [CommSemiring K]
    (Δ : MvPolynomial I K) (c : I → K) :
    c ∈ exceptionalSet Δ ↔ MvPolynomial.eval c Δ = 0 := by
  classical
  simp [exceptionalSet]

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Schwartz–Zippel over a finite field, for any finite variable type.
In probability notation this is `Pr[Δ = 0] ≤ totalDegree Δ / card K`. -/
theorem schwartz_zippel_card {I K : Type*} [Fintype I] [Fintype K] [Field K]
    (Δ : MvPolynomial I K) (hΔ : Δ ≠ 0) :
    (exceptionalSet Δ).card * Fintype.card K ≤
      Δ.totalDegree * Fintype.card (I → K) := by
  classical
  let e := Fintype.equivFin I
  let Δ' := MvPolynomial.renameEquiv K e Δ
  have hΔ' : Δ' ≠ 0 := by
    intro hz
    apply hΔ
    apply (MvPolynomial.renameEquiv K e).injective
    simpa [Δ'] using hz
  have hdeg : Δ'.totalDegree = Δ.totalDegree := MvPolynomial.totalDegree_renameEquiv e Δ
  have hcard : (exceptionalSet Δ).card =
      ((Fintype.piFinset (fun _ : Fin (Fintype.card I) => (Finset.univ : Finset K))).filter
        (fun c => MvPolynomial.eval c Δ' = 0)).card := by
    apply Finset.card_equiv (Equiv.arrowCongr e (Equiv.refl K))
    intro c
    simp [exceptionalSet, Δ', MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename,
      Function.comp_def]
  have hz := MvPolynomial.schwartz_zippel_totalDegree hΔ' (Finset.univ : Finset K)
  have hz' : ((exceptionalSet Δ).card : ℚ≥0) / (Fintype.card K : ℚ≥0) ^ Fintype.card I ≤
      (Δ.totalDegree : ℚ≥0) / Fintype.card K := by
    simpa only [Finset.card_univ, ← hcard, hdeg] using hz
  have hzQ := NNRat.coe_le_coe.mpr hz'
  simp only [NNRat.coe_div, NNRat.coe_natCast, NNRat.coe_pow] at hzQ
  have hq : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hzmul := (div_le_div_iff₀ (pow_pos hq _) hq).mp hzQ
  simpa only [Fintype.card_fun] using (show
    (exceptionalSet Δ).card * Fintype.card K ≤
      Δ.totalDegree * Fintype.card K ^ Fintype.card I by exact_mod_cast hzmul)

open Classical in
/-- If `card K ≥ 4 * totalDegree Δ`, at most one quarter of the coefficient
choices lie on the exceptional hypersurface. -/
theorem exceptional_card_le_quarter {I K : Type*} [Fintype I] [Fintype K] [Field K]
    (Δ : MvPolynomial I K) (hΔ : Δ ≠ 0) (hsize : 4 * Δ.totalDegree ≤ Fintype.card K) :
    4 * (exceptionalSet Δ).card ≤ Fintype.card (I → K) := by
  have hz := schwartz_zippel_card Δ hΔ
  have hmult := Nat.mul_le_mul_right (Fintype.card (I → K)) hsize
  have hq : 0 < Fintype.card K := Fintype.card_pos
  nlinarith

end Erdos571Proof.PolynomialSampling
