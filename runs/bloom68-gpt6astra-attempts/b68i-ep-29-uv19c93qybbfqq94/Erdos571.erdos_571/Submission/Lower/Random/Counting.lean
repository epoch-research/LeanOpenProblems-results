import Submission.Lower.FiniteField.Graph

/-!
# Exact finite evaluation counts

Surjective coefficient-linear evaluation has equal-sized fibers. Applied to
one or two distinct endpoint tuples, this proves precisely the independent
edge probabilities needed by the second moment argument.
-/

noncomputable section

namespace Submission.Lower.Random

open Erdos571.Rooted MvPolynomial
open Submission.Lower.Generic Submission.Lower.FiniteField
open scoped BigOperators

open Classical in
/-- Every fiber of a surjective additive map has the same cardinality. -/
theorem card_eq_mul_fiber {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    Fintype.card A = Fintype.card B * Fintype.card {a : A // f a = y} := by
  classical
  have hfib (z : B) : Fintype.card {a : A // f a = z} =
      Fintype.card {a : A // f a = y} :=
    Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective hf z y)
  calc
    Fintype.card A = Fintype.card (Σ z, {a : A // f a = z}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ z, Fintype.card {a : A // f a = z} := Fintype.card_sigma
    _ = ∑ _z : B, Fintype.card {a : A // f a = y} :=
      Finset.sum_congr rfl fun z _ => hfib z
    _ = _ := by simp

variable (F : Graph) {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Simultaneous evaluation, with independent coefficient blocks for all `a`
polynomials. -/
def evaluation (z : I → EndpointCoord F → K) :
    (Coeff F → K) →ₗ[K] (Fin F.a × I → K) where
  toFun c ij := polynomialValue F c ij.1 (z ij.2)
  map_add' c d := by
    ext ij
    simp [polynomialValue, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    ext ij
    simp [polynomialValue, Finset.mul_sum, mul_assoc]

/-- Interpolation over any field proves all specified values are attainable. -/
theorem evaluation_surjective (z : I → EndpointCoord F → K) (hz : Function.Injective z)
    (hd : Fintype.card I - 1 ≤ degree F) : Function.Surjective (evaluation F z) := by
  intro y
  have hs (i : Fin F.a) := boxEval_surjective z hz hd (fun j => y (i, j))
  choose c hc using hs
  refine ⟨fun im => c im.1 im.2, ?_⟩
  funext ⟨i, j⟩
  exact congrFun (hc i) j

open Classical in
/-- Exact cardinal identity for the event that all selected edges are present. -/
theorem card_coeff_eq_mul_vanishing [Fintype K]
    (z : I → EndpointCoord F → K) (hz : Function.Injective z)
    (hd : Fintype.card I - 1 ≤ degree F) :
    Fintype.card (Coeff F → K) = Fintype.card K ^ (F.a * Fintype.card I) *
      Fintype.card {c : Coeff F → K // ∀ j, EdgeCondition F c (z j)} := by
  classical
  have h := card_eq_mul_fiber (evaluation F z).toAddMonoidHom
    (evaluation_surjective F z hz hd) 0
  have heq : (fun c : Coeff F → K => evaluation F z c = 0) =
      (fun c => ∀ j, EdgeCondition F c (z j)) := by
    funext c
    apply propext
    simp only [funext_iff, evaluation, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply, Prod.forall, EdgeCondition]
    exact forall_comm
  simpa only [LinearMap.toAddMonoidHom_coe, heq, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin] using h

open Classical in
/-- The finite sum of an event indicator is the exact sample-space size times
`q^(-a*|I|)`, expressed with ordinary real division. -/
theorem sum_vanishing [Fintype K]
    (z : I → EndpointCoord F → K) (hz : Function.Injective z)
    (hd : Fintype.card I - 1 ≤ degree F) :
    (∑ c : Coeff F → K, if ∀ j, EdgeCondition F c (z j) then (1 : ℝ) else 0) =
      (Fintype.card (Coeff F → K) : ℝ) / (Fintype.card K : ℝ) ^ (F.a * Fintype.card I) := by
  classical
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  have h := card_coeff_eq_mul_vanishing F z hz hd
  have hr : (Fintype.card (Coeff F → K) : ℝ) =
      (Fintype.card K : ℝ) ^ (F.a * Fintype.card I) *
        Fintype.card {c : Coeff F → K // ∀ j, EdgeCondition F c (z j)} := by
    exact_mod_cast h
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply (eq_div_iff (ne_of_gt (pow_pos hq _))).mpr
  nlinarith [hr]

end Submission.Lower.Random
