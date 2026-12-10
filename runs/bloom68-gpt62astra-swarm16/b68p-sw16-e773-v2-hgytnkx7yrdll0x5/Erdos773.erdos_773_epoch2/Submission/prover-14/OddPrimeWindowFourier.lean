import Submission.OddPrimeWindowMap

/-! # Fourier pullback of two strips and the parity filter

All frequencies are in **turns**, synthesis with the positive sign. The index
`(i,j,b)` keeps multiplicities; no uniqueness of the resulting slopes is needed.
-/

noncomputable section
namespace Erdos773.OddPrimeWindow
open Finset

abbrev turn (u : ℝ) : ℂ := (Real.fourierChar u : ℂ)

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  rw [turn, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

/-- A positive-sign scalar character on the *full*, unwrapped integer lattice. -/
def twist (θ : ℝ × ℝ) (z : Point) : ℂ := turn (θ.1 * z.1 + θ.2 * z.2)

@[simp] theorem norm_twist (θ : ℝ × ℝ) (z : Point) : ‖twist θ z‖ = 1 := Circle.norm_coe _

theorem twist_add (θ : ℝ × ℝ) (v w : Point) : twist θ (v+w) = twist θ v * twist θ w := by
  simp only [twist, Prod.fst_add, Prod.snd_add, Int.cast_add, ← turn_add]; congr 1; ring

theorem twist_add_freq (θ η : ℝ × ℝ) (v : Point) : twist (θ+η) v = twist θ v * twist η v := by
  simp only [twist, Prod.fst_add, Prod.snd_add, ← turn_add]; congr 1; ring

@[simp] theorem twist_zero_freq (v : Point) : twist 0 v = 1 := by simp [twist]

/-- Bundle the same twist, for APIs consuming additive characters. -/
def addChar (θ : ℝ × ℝ) : AddChar Point ℂ where
  toFun := twist θ
  map_zero_eq_one' := by simp [twist]
  map_add_eq_mul' := twist_add θ

/-- Closed integer interval indicator (unpunctured). -/
def strip (r : ℕ) (u : ℤ) : ℂ := if |u| ≤ (r : ℤ) then 1 else 0

/-- The parity characters have slopes `0` and `1/2` on the difference coordinate. -/
def bitSlope (b : Bool) : ℝ := if b then 1/2 else 0

private theorem turn_half : turn (1/2) = -1 := by
  rw [turn, Real.fourierChar_apply, show (2 * Real.pi * (1/2:ℝ)) = Real.pi by ring,
    Complex.exp_pi_mul_I]

private theorem turn_half_int (n : ℤ) : turn ((1/2 : ℝ) * n) = if n % 2 = 0 then 1 else -1 := by
  have hn : Real.fourierChar ((1/2 : ℝ) * n) = Real.fourierChar (1/2) ^ n := by
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm]
  change (Real.fourierChar ((1/2:ℝ) * n) : ℂ) = _
  rw [hn, Circle.coe_zpow]
  change turn (1/2) ^ n = _
  simp only [turn_half, neg_one_zpow_eq_ite, Int.even_iff]

theorem parity_expansion (x y : ℤ) :
    (if x % 2 = y % 2 then (1 : ℂ) else 0) =
      ∑ b : Bool, (1/2 : ℂ) * turn (bitSlope b * ((x-y : ℤ) : ℝ)) := by
  have hp : (x-y) % 2 = 0 ↔ x % 2 = y % 2 := by omega
  simp only [Fintype.sum_bool, bitSlope, if_true, if_false, Bool.false_eq_true, zero_mul,
    turn_zero, mul_one, turn_half_int, hp]
  split_ifs <;> norm_num

abbrev Modes (ι κ : Type*) := ι × κ × Bool

def slope {ι κ : Type*} (α : ι → ℝ) (β : κ → ℝ) (j : Modes ι κ) : ℝ × ℝ :=
  (α j.1 + β j.2.1 + bitSlope j.2.2, α j.1 - β j.2.1 - bitSlope j.2.2)

def coeff {ι κ : Type*} (c : ι → ℂ) (d : κ → ℂ) (j : Modes ι κ) : ℂ := c j.1 * d j.2.1 / 2

theorem twist_slope {ι κ : Type*} (α : ι → ℝ) (β : κ → ℝ) (j : Modes ι κ) (z : Point) :
    twist (slope α β j) z = turn (α j.1 * ((z.1+z.2 : ℤ) : ℝ)) *
      turn (β j.2.1 * ((z.1-z.2 : ℤ) : ℝ)) * turn (bitSlope j.2.2 * ((z.1-z.2 : ℤ) : ℝ)) := by
  simp only [twist, slope, Int.cast_add, Int.cast_sub, ← turn_add]; congr 1; ring

/-- Apply any pair of one-dimensional synthesis formulae at `x+y` and `x−y`.
The factor of `1/2` goes in **each coefficient**, not in the box denominator. -/
theorem mask_of_strip_expansions {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R S : ℕ} (z : Point) (α : ι → ℝ) (β : κ → ℝ) (c : ι → ℂ) (d : κ → ℂ)
    (hR : strip (2*R) (z.1+z.2) = ∑ i, c i * turn (α i * ((z.1+z.2 : ℤ) : ℝ)))
    (hS : strip (2*S) (z.1-z.2) = ∑ j, d j * turn (β j * ((z.1-z.2 : ℤ) : ℝ))) :
    mask R S z = ∑ j : Modes ι κ, coeff c d j * twist (slope α β j) z := by
  have hfactor : mask R S z = strip (2*R) (z.1+z.2) * strip (2*S) (z.1-z.2) *
      (if z.1 % 2 = z.2 % 2 then 1 else 0) := by
    simp only [mask, InWindow, strip, Nat.cast_mul, Nat.cast_ofNat]; split_ifs <;> simp_all
  rw [hfactor, hR, hS, parity_expansion]
  rw [sum_mul_sum, sum_mul]
  simp only [sum_mul_sum, Fintype.sum_prod_type, twist_slope, coeff]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ sum_congr rfl (fun b _ ↦ ?_)))
  ring

/-- Parity has Fourier variation exactly one; the two strip variations multiply. -/
theorem coeff_l1 {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (d : κ → ℂ) :
    (∑ j : Modes ι κ, ‖coeff c d j‖) = (∑ i, ‖c i‖) * ∑ j, ‖d j‖ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coeff, norm_div, norm_mul,
    Complex.norm_ofNat, sum_mul_sum]
  exact sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ by ring))

/-- Multiply by an ambient twist, and distribute a pointwise synthesis over a finite test. -/
theorem sum_twist_mask {ι : Type*} [Fintype ι] {R S : ℕ} (D : Finset Point)
    (c : ι → ℂ) (θ : ι → ℝ × ℝ) (hw : ∀ z ∈ D, mask R S z = ∑ j, c j * twist (θ j) z)
    (ξ : ℝ × ℝ) (F : Point → ℂ) :
    (∑ z ∈ D, mask R S z * (twist ξ z * F z)) = ∑ j, c j * ∑ z ∈ D, twist (ξ + θ j) z * F z := by
  simp only [mul_sum, twist_add_freq]
  rw [sum_comm]
  apply sum_congr rfl; intro z hz
  rw [hw z hz, sum_mul]
  exact sum_congr rfl (fun j _ ↦ by ring)

/-- Distribute *before* taking absolute values. An additional arbitrary frequency `ξ`
translates all frequencies, but changes none of the coefficients. -/
theorem sum_twists_of_expansion {ι : Type*} [Fintype ι] {R S B : ℕ} (hB : R + S ≤ B)
    (c : ι → ℂ) (θ : ι → ℝ × ℝ) (hw : ∀ z ∈ square B, mask R S z = ∑ j, c j * twist (θ j) z)
    (ξ : ℝ × ℝ) (F : Point → ℂ) :
    (∑ t ∈ box R, ∑ h ∈ box S, twist ξ (t+h,t-h) * F (t+h,t-h)) =
      ∑ j, c j * ∑ z ∈ square B, twist (ξ + θ j) z * F z :=
  (sum_mask_mul hB (fun z ↦ twist ξ z * F z)).trans (sum_twist_mask (square B) c θ hw ξ F)

end Erdos773.OddPrimeWindow
