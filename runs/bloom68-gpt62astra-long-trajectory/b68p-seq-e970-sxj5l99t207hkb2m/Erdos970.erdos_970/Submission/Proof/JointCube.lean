import Submission.Proof.BufferPressure

/-! # A joint budget at the cube cut

The cube-to-square rows are charged their full sharp caps. Subtracting their
direct savings from the total income keeps those savings from being counted twice.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint
open Finset Filter Real
noncomputable section

/-- Sharp allowance for one row at its own length `T / p`. -/
def cap (T : ℝ) (p : ℕ) : ℝ :=
  2 * primaryUnit (T / p) + 256 * secondaryUnit (T / p)

/-- Income through `depth + 1` levels, net of the direct cube-to-square savings. -/
def deeper (m : ℕ) (a : ℤ) (depth : ℕ) : ℝ :=
  combinedPay m a (depth + 1) - ∑ p ∈ Pressure.band m,
    max 0 (2 * primaryUnit ((m : ℝ) / p) - Pressure.firstHit a m p)

/-- The cube prefix already contains every sieving prime needed for the row cap. -/
theorem cap_cube_row {m p : ℕ} (hm : 1 < m) (hp : p ∈ Pressure.band m) (a : ℤ) :
    ((liv (Pressure.cube m) p a m).card : ℝ) ≤ cap m p := by
  have hm' : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
  obtain ⟨hprime, hlo, hhi⟩ := mem_edgeChildren.mp hp
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hX : 1 < (m : ℝ) / p := by
    rw [lt_div_iff₀ hp₀, one_mul]
    exact hhi.trans_lt ((rpow_lt_rpow_of_exponent_lt hm' (by norm_num : (1/2 : ℝ) < 1)).trans_eq
      (rpow_one _))
  let z := (m : ℝ) ^ (1/3 : ℝ)
  have hz : 0 ≤ z := rpow_nonneg m.cast_nonneg _
  have hz₃ : z ^ 3 = (m : ℝ) := by
    simpa only [z, one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow m.cast_nonneg (by decide : 3 ≠ 0)
  have hroom : sqrt ((m : ℝ) / p) ≤ z := by
    rw [sqrt_le_left hz, div_le_iff₀ hp₀]
    calc (m : ℝ) = z ^ 2 * z := hz₃.symm.trans (pow_succ z 2)
         _ ≤ _ := mul_le_mul_of_nonneg_left hlo.le (sq_nonneg z)
  have hcut : ⌊z⌋₊ < p := (Nat.floor_lt hz).mpr hlo
  have hc (q : ℕ) (hq : q ∈ Pressure.cube m) : p.Coprime q :=
    (Nat.coprime_primes hprime (Nat.prime_of_mem_primesLE hq)).mpr
      ((Nat.le_of_mem_primesLE hq).trans_lt hcut).ne'
  have hcap := Sharp.sharp_row_cap (s := Pressure.cube m) (fun _ => Nat.prime_of_mem_primesLE)
    hX (Nat.primesLE_mono (Nat.floor_mono hroom)) hprime.pos hc a m
  simpa only [cap, primaryUnit, secondaryUnit, mul_div_assoc] using hcap

private theorem harvest_mono (j : ℕ) (h V Y σ T s : ℝ) (P : Finset ℕ) (k : ℕ) (a : ℤ) (m : ℕ) :
    Monotone (fun n => harvest j h V Y n σ T s P k a m) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing σ T s P k with
  | zero => exact harvest_nonneg ..
  | succ n ih =>
    rw [harvest, harvest]
    split_ifs
    · exact add_le_add le_rfl (sum_le_sum fun _ _ => ih ..)
    · exact le_rfl

/-- Direct savings are present at depth one and persist at every greater depth. -/
theorem deeper_nonneg : ∀ᶠ m : ℕ in atTop, ∀ (a : ℤ) (d : ℕ), 0 ≤ deeper m a d := by
  filter_upwards [Buffer.direct_le_pay] with m hd a d
  have hmono : Monotone (rootIncome m a) := harvest_mono ..
  refine sub_nonneg.mpr ((hd a).trans (add_le_add ?_ le_rfl))
  exact hmono (show 1 ≤ d + 1 by omega)

private def secondaryFactor : ℝ := 4 * (log (3/2) + primeReciprocalConst / log 2)

/-- Unnormalize the full band's estimate: the factor `1 / log T` converts
its primary parent unit into a secondary one. -/
private theorem band_secondary {T : ℝ} (hT : 8 ≤ T) :
    (∑ p ∈ Pressure.band T, secondaryUnit (T / p)) ≤ secondaryFactor * secondaryUnit T := by
  have h₁ : 1 < T := lt_of_lt_of_le (by norm_num) hT
  have hG : 0 < primaryUnit T := div_pos (zero_lt_one.trans h₁) (log_pos h₁)
  have hb := (CubeBand.secondary_interval_bound (u := 1) (v := 2) hT le_rfl one_le_two le_rfl).2
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, ← sum_div] at hb
  calc
    _ ≤ secondaryFactor / log T * primaryUnit T := (div_le_iff₀ hG).mp hb
    _ = _ := by rw [primaryUnit, secondaryUnit, div_mul_div_comm, sq, mul_div_assoc]

/-- After debiting the direct savings, the deeper income and all cube-row
caps fit in the cube survivors up to one uniform secondary-unit error. -/
theorem cube_budget : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (a : ℤ) (d : ℕ),
    deeper m a d + (∑ p ∈ Pressure.band m, cap m p) ≤
      ((liv (Pressure.cube m) 1 a m).card : ℝ) + C * secondaryUnit m := by
  obtain ⟨C, hC⟩ := Buffer.actual_square_pay
  refine ⟨C + 256 * secondaryFactor, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (8 : ℕ)] with m hpay hm a d
  have h8 : 8 ≤ (m : ℝ) := by exact_mod_cast hm
  have hid := Pressure.direct_identity (T := m) ((by norm_num : (1 : ℝ) ≤ 8).trans h8) a m
  -- Debiting the positive part leaves at most the first hit and the secondary cost.
  have hrow (p : ℕ) : cap m p - max 0 (2 * primaryUnit ((m : ℝ) / p) - Pressure.firstHit a m p) ≤
      Pressure.firstHit a m p + 256 * secondaryUnit ((m : ℝ) / p) := by
    unfold cap
    linarith only [le_max_right (0 : ℝ) (2 * primaryUnit ((m : ℝ) / p) - Pressure.firstHit a m p)]
  have hrows := sum_le_sum (s := Pressure.band m) fun p _ => hrow p
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hrows
  unfold deeper
  linarith only [hpay a (d + 1), hrows, hid, band_secondary h8]

end
end Erdos970.Research.Brun.Edge.Buffer.Joint
