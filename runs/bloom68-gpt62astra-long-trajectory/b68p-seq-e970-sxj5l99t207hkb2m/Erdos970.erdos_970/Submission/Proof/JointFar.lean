import Submission.Proof.BufferPressure

/-! # Far-prime rows on a square-length interval

All primes above `x` use the same weight level `x`, even when the row length
`x² / p` is less than one. The cube prefix contains the primes needed at
this level, and the boundary cost is proportional to the number of labels.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint
open Finset Real
noncomputable section

/-- Common-level allowance on the row of `p` at length `x²`. -/
def farCap (x p : ℕ) : ℝ :=
  2 * ((x : ℝ) ^ 2 / p) / log x + 256 * (x : ℝ) / (log x) ^ 2

/-- The prime labels of `n` strictly above the square cut. -/
def farSet (x n : ℕ) : Finset ℕ := n.primeFactors.filter (x < ·)

/-- The common level works for any prime above the square cut. -/
theorem far_cube_row_of_prime {x p : ℕ} (hx : 1 < x) (hp : p.Prime) (hxp : x < p) (a : ℤ) :
    ((liv (Pressure.cube ((x : ℝ) ^ 2)) p a (x ^ 2)).card : ℝ) ≤ farCap x p := by
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  let z := ((x : ℝ) ^ 2) ^ (1 / 3 : ℝ)
  have hcuts : sqrt x ≤ z ∧ z ≤ x := by
    dsimp only [z]
    rw [sqrt_eq_rpow, ← rpow_natCast_mul x.cast_nonneg]
    exact ⟨rpow_le_rpow_of_exponent_le hx'.le (by norm_num), rpow_le_self_of_one_le hx'.le (by norm_num)⟩
  have hcut : ⌊z⌋₊ < p := ((Nat.floor_mono hcuts.2).trans_eq (Nat.floor_natCast x)).trans_lt hxp
  have hc (q : ℕ) (hq : q ∈ Pressure.cube ((x : ℝ) ^ 2)) : p.Coprime q :=
    (Nat.coprime_primes hp (Nat.prime_of_mem_primesLE hq)).mpr
      ((Nat.le_of_mem_primesLE hq).trans_lt hcut).ne'
  have hrow := Sharp.sharp_row_cap (s := Pressure.cube ((x : ℝ) ^ 2)) (fun _ => Nat.prime_of_mem_primesLE)
    hx' (Nat.primesLE_mono (Nat.floor_mono hcuts.1)) hp.pos hc a (x ^ 2)
  simpa only [farCap, Nat.cast_pow] using hrow

/-- In particular this bounds every actual far label of the modulus. -/
theorem far_cube_row {x n p : ℕ} (hx : 1 < x) (hp : p ∈ farSet x n) (a : ℤ) :
    ((liv (Pressure.cube ((x : ℝ) ^ 2)) p a (x ^ 2)).card : ℝ) ≤ farCap x p := by
  obtain ⟨hpn, hxp⟩ := mem_filter.mp hp
  exact far_cube_row_of_prime hx (Nat.prime_of_mem_primeFactors hpn) hxp a

/-- In units of `8 * secondaryUnit (x²)` the cap sum splits exactly into
reciprocal mass and a boundary charge for the actual number of rows. -/
theorem sum_farCap_eq {x : ℕ} (hx : 1 < x) (S : Finset ℕ) :
    (∑ p ∈ S, farCap x p) = 8 * secondaryUnit ((x : ℝ) ^ 2) *
      (log x * (∑ p ∈ S, (p : ℝ)⁻¹) + 128 * (S.card : ℝ) / x) := by
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  calc
    _ = ∑ p ∈ S, (2 * (x : ℝ) ^ 2 / log x * (p : ℝ)⁻¹ + 256 * x / (log x) ^ 2) :=
      sum_congr rfl fun p _ => by unfold farCap; ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, secondaryUnit, log_pow]
      field_simp [(zero_lt_one.trans hx').ne', (log_pos hx').ne']
      ring

/-- The full far budget for any set of at most `x` primes above `x`, with
no restriction on the largest prime. -/
theorem far_budget {x : ℕ} {S : Finset ℕ} (hx : 1 < x)
    (hS : ∀ p ∈ S, p.Prime ∧ x < p) (hcard : S.card ≤ x) :
    (∑ p ∈ S, farCap x p) ≤ 8 * secondaryUnit ((x : ℝ) ^ 2) *
      (log (max 1 ((S.card : ℝ) * log x / x)) + (log 4 + 134)) := by
  have hx₀ : 0 < (x : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hx)
  have hc : 128 * (S.card : ℝ) / x ≤ 128 := (div_le_iff₀ hx₀).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by norm_num))
  rw [sum_farCap_eq hx]
  apply mul_le_mul_of_nonneg_left _ (by unfold secondaryUnit; positivity)
  linarith only [Sharp.log_tail_cost hx hS, hc]

/-- Specialization to the labels of a modulus; only the far labels count. -/
theorem farSet_budget {x n : ℕ} (hx : 1 < x) (hcard : (farSet x n).card ≤ x) :
    (∑ p ∈ farSet x n, farCap x p) ≤ 8 * secondaryUnit ((x : ℝ) ^ 2) *
      (log (max 1 (((farSet x n).card : ℝ) * log x / x)) + (log 4 + 134)) :=
  far_budget hx (fun _ hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩) hcard

/-- With block data available, bound the reciprocal mass using each occupied
block's actual count and positive lower endpoint. This keeps the exact boundary
charge and needs no primality or cardinality assumption. -/
theorem far_budget_blocks {ι : Type*} [DecidableEq ι] {x : ℕ} (hx : 1 < x) (S : Finset ℕ)
    (b : ℕ → ι) (lo : ι → ℝ) (hlo : ∀ p ∈ S, 0 < lo (b p) ∧ lo (b p) ≤ p) :
    (∑ p ∈ S, farCap x p) ≤ 8 * secondaryUnit ((x : ℝ) ^ 2) *
      (log x * (∑ j ∈ S.image b, ((S.filter fun p => b p = j).card : ℝ) / lo j) + 128 * (S.card : ℝ) / x) := by
  rw [sum_farCap_eq hx]
  apply mul_le_mul_of_nonneg_left _ (by unfold secondaryUnit; positivity)
  apply add_le_add (mul_le_mul_of_nonneg_left ?_ (log_pos (Nat.one_lt_cast.mpr hx)).le) le_rfl
  calc
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ p ∈ S, (lo (b p))⁻¹ :=
      sum_le_sum fun p hp => inv_anti₀ (hlo p hp).1 (hlo p hp).2
    _ = _ := by simpa only [nsmul_eq_mul, div_eq_mul_inv] using sum_comp (s := S) (fun j => (lo j)⁻¹) b

end
end Erdos970.Research.Brun.Edge.Buffer.Joint
