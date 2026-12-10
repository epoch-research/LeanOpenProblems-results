import Submission.Proof.KlooOrbit57Base
import Mathlib.Tactic.Ring

/-! # Fourth moment from ordered differences in the plane

With the counting measure on both sides, orthogonality costs `q²`. Grouping the
square of a Fourier coefficient by the difference of its two points and applying
orthogonality once more gives the exact fourth moment.
-/

namespace Erdos970.Research.Sheet57

open Finset
open scoped ComplexConjugate

section Counts
variable {K : Type*} [AddGroup K] [DecidableEq K] (H : Finset (K × K))

@[simp] theorem diffCount_zero : diffCount H 0 = H.card := by
  simp only [diffCount, sub_eq_zero, ← diag_eq_filter, diag_card]

/-- Every ordered pair contributes to exactly one difference. -/
theorem sum_diffCount [Fintype K] : ∑ d, diffCount H d = H.card ^ 2 := by
  calc
    _ = (H ×ˢ H).card := (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
    _ = _ := by simp [pow_two]

/-- Off the diagonal, `r² ≤ 2r`; on the diagonal the contribution is `|H|²`. -/
theorem diffCount_energy_le [Fintype K] (hdiff : ∀ d ≠ 0, diffCount H d ≤ 2) :
    ∑ d, diffCount H d ^ 2 ≤ 3 * H.card ^ 2 := by
  calc
    _ ≤ ∑ d, ((if d = 0 then H.card ^ 2 else 0) + 2 * diffCount H d) := by
      refine sum_le_sum fun d _ => ?_
      split_ifs with hd
      · subst d; simp
      · simpa only [zero_add, pow_two] using Nat.mul_le_mul_right (diffCount H d) (hdiff d hd)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_diffCount]; simp; omega

end Counts

section Fourier
variable {q : ℕ} [NeZero q]
local notation "P" => ZMod q × ZMod q

/-- The orthogonality kernel is `q²` at the origin and zero elsewhere. -/
theorem klooPhase_orthogonality (d : P) :
    ∑ w, klooPhase w d = if d = 0 then (q : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [klooPhase, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  by_cases h₁ : d.1 = 0 <;> by_cases h₂ : d.2 = 0 <;> simp [Prod.ext_iff, h₁, h₂, pow_two]

private theorem klooPhase_mul_conj (w x y : P) :
    klooPhase w x * conj (klooPhase w y) = klooPhase w (x - y) := by
  have hc (a : ZMod q) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  rw [klooPhase, klooPhase, hc, ← AddChar.map_add_eq_mul, klooPhase]
  congr 1
  change _ = w.1 * (x.1 - y.1) + w.2 * (x.2 - y.2)
  ring

/-- The squared norm is the Fourier transform of the difference multiplicities. -/
theorem fourierSum_norm_sq (H : Finset P) (w : P) :
    (‖fourierSum H w‖ : ℂ) ^ 2 = ∑ d, (diffCount H d : ℂ) * klooPhase w d := by
  calc
    _ = fourierSum H w * conj (fourierSum H w) := (Complex.mul_conj' _).symm
    _ = ∑ p ∈ H ×ˢ H, klooPhase w (p.1 - p.2) := by
      rw [fourierSum, map_sum, sum_mul_sum, sum_product]; simp_rw [klooPhase_mul_conj]
    _ = _ := by
      simpa only [diffCount, sum_const, nsmul_eq_mul] using
        (sum_fiberwise' (H ×ˢ H) (fun p => p.1 - p.2) (klooPhase w)).symm

private theorem kloo_weighted_parseval (r : P → ℕ) :
    (∑ w, (∑ d, (r d : ℂ) * klooPhase w d) * conj (∑ e, (r e : ℂ) * klooPhase w e)) =
      (q : ℂ) ^ 2 * ∑ d, (r d : ℂ) ^ 2 := by
  have expand (w : P) :
      (∑ d, (r d : ℂ) * klooPhase w d) * conj (∑ e, (r e : ℂ) * klooPhase w e) =
      ∑ d, ∑ e, ((r d : ℂ) * (r e : ℂ)) * klooPhase w (d - e) := by
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    rw [map_mul, map_natCast, ← klooPhase_mul_conj]; ring
  simp_rw [expand]
  calc
    _ = ∑ d, ∑ e, ((r d : ℂ) * (r e : ℂ)) * ∑ w, klooPhase w (d - e) := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]; simp_rw [mul_sum]
    _ = _ := by
      simp only [klooPhase_orthogonality, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq,
        mem_univ, if_true, ← sum_mul, ← sq]
      ring

/-- Fourth moment of the unnormalized set Fourier transform, in real norms. -/
theorem fourierSum_fourth_moment (H : Finset P) :
    ∑ w, ‖fourierSum H w‖ ^ 4 = (q : ℝ) ^ 2 * ∑ d, (diffCount H d : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h (w : P) : (‖fourierSum H w‖ : ℂ) ^ 4 =
      (∑ d, (diffCount H d : ℂ) * klooPhase w d) * conj (∑ e, (diffCount H e : ℂ) * klooPhase w e) := by
    rw [← fourierSum_norm_sq]; simp; ring
  simp_rw [h]
  exact kloo_weighted_parseval (diffCount H)

/-- The energy estimate with multiplicity at most two away from zero. -/
theorem fourierSum_fourth_moment_le (H : Finset P) (hdiff : ∀ d ≠ 0, diffCount H d ≤ 2) :
    ∑ w, ‖fourierSum H w‖ ^ 4 ≤ (q : ℝ) ^ 2 * (3 * (H.card : ℝ) ^ 2) := by
  rw [fourierSum_fourth_moment]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast diffCount_energy_le H hdiff

end Fourier
end Erdos970.Research.Sheet57
