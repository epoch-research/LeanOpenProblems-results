import Submission.Lower.Random.Counting
import Submission.Lower.Random.Moments

/-! # First and second moments of actual polynomial-graph edge counts -/

noncomputable section

namespace Submission.Lower.Random

open Erdos571.Rooted
open Submission.Lower.Generic Submission.Lower.FiniteField
open scoped BigOperators

variable (F : Graph) {K : Type*} [Field K] [Fintype K]

/-- An edge indicator, taking ordinary real values zero or one. -/
def edgeIndicator (c : Coeff F → K) (z : EndpointCoord F → K) : ℝ := by
  classical
  exact if EdgeCondition F c z then 1 else 0

omit [Fintype K] in
@[simp] theorem edgeIndicator_mul_self (c : Coeff F → K) (z : EndpointCoord F → K) :
    edgeIndicator F c z * edgeIndicator F c z = edgeIndicator F c z := by
  classical
  unfold edgeIndicator
  split_ifs <;> norm_num

open Classical in
/-- The indicator sum counts unordered edges, not oriented darts. -/
theorem sum_edgeIndicator (c : Coeff F → K) :
    ∑ z, edgeIndicator F c z = ((graph F c).edgeFinset.card : ℝ) := by
  classical
  rw [card_edges, Fintype.card_subtype]
  exact Finset.sum_boole _ _

/-- Exact one-edge probability `q^(-a)`. -/
theorem sum_edgeIndicator_one (z : EndpointCoord F → K) :
    ∑ c : Coeff F → K, edgeIndicator F c z =
      (Fintype.card (Coeff F → K) : ℝ) * ((Fintype.card K : ℝ) ^ F.a)⁻¹ := by
  classical
  have h := sum_vanishing F (fun _ : Unit => z)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp)
  simpa [edgeIndicator, div_eq_mul_inv] using h

/-- Exact joint probability `q^(-2a)` for two distinct candidate edges. -/
theorem sum_edgeIndicator_two (hb : 0 < F.b) (z w : EndpointCoord F → K) (hzw : z ≠ w) :
    ∑ c : Coeff F → K, edgeIndicator F c z * edgeIndicator F c w =
      (Fintype.card (Coeff F → K) : ℝ) * (((Fintype.card K : ℝ) ^ F.a)⁻¹) ^ 2 := by
  classical
  let points : Bool → EndpointCoord F → K := fun s => if s then w else z
  have hi : Function.Injective points := by
    intro s t h
    cases s <;> cases t <;> simp_all [points]
  have hd : Fintype.card Bool - 1 ≤ degree F := by
    have : 0 < degree F := Nat.mul_pos (Nat.succ_pos _) hb
    simpa using Nat.succ_le_of_lt this
  have h := sum_vanishing F points hi hd
  have he (c : Coeff F → K) :
      edgeIndicator F c z * edgeIndicator F c w =
        if ∀ j, EdgeCondition F c (points j) then (1 : ℝ) else 0 := by
    by_cases hz : EdgeCondition F c z <;> by_cases hw : EdgeCondition F c w <;>
      simp [edgeIndicator, points, Bool.forall_bool, hz, hw]
  simp_rw [he]
  simpa [pow_mul, div_eq_mul_inv, inv_pow, Bool.forall_bool] using h

/-- The exact first moment, expressed without division in the exponent. -/
theorem sum_edgeCount (hab : F.a ≤ 2 * F.b) :
    ∑ c : Coeff F → K, (∑ z, edgeIndicator F c z) =
      (Fintype.card (Coeff F → K) : ℝ) * (Fintype.card K : ℝ) ^ (2 * F.b - F.a) := by
  rw [Finset.sum_comm]
  simp only [sum_edgeIndicator_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hex : (Fintype.card (EndpointCoord F → K) : ℝ) *
      ((Fintype.card K : ℝ) ^ F.a)⁻¹ = (Fintype.card K : ℝ) ^ (2 * F.b - F.a) := by
    rw [Fintype.card_fun, card_endpointCoord, Nat.cast_pow,
      ← pow_sub₀ _ hq hab]
  calc
    _ = (Fintype.card (Coeff F → K) : ℝ) *
        ((Fintype.card (EndpointCoord F → K) : ℝ) * ((Fintype.card K : ℝ) ^ F.a)⁻¹) := by ring
    _ = _ := by rw [hex]

open Classical in
/-- The variance of the ordinary simple-edge count is at most its mean.
This includes `a = b`; strict inequality is not used. -/
theorem variance_edgeCount (hb : 0 < F.b) (hab : F.a ≤ 2 * F.b) :
    ∑ c : Coeff F → K,
        (((graph F c).edgeFinset.card : ℝ) - (Fintype.card K : ℝ) ^ (2 * F.b - F.a)) ^ 2 ≤
      (Fintype.card (Coeff F → K) : ℝ) * (Fintype.card K : ℝ) ^ (2 * F.b - F.a) := by
  classical
  have h := variance_sum_indicators (edgeIndicator F (K := K))
    (((Fintype.card K : ℝ) ^ F.a)⁻¹) (edgeIndicator_mul_self F)
    (sum_edgeIndicator_one F) (sum_edgeIndicator_two F hb)
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hex : (Fintype.card (EndpointCoord F → K) : ℝ) *
      ((Fintype.card K : ℝ) ^ F.a)⁻¹ = (Fintype.card K : ℝ) ^ (2 * F.b - F.a) := by
    rw [Fintype.card_fun, card_endpointCoord, Nat.cast_pow,
      ← pow_sub₀ _ hq hab]
  simpa only [hex, sum_edgeIndicator] using h

end Submission.Lower.Random
