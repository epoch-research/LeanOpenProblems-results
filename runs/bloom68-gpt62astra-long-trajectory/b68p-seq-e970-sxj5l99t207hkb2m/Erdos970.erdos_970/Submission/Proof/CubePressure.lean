import Submission.Proof.CubeMatch
import Submission.Proof.CubeBand
import Submission.Proof.CubeTail

/-! # Saturation necessary on the direct rows of any covered quadratic interval

On an actual interval with no coprimes the cube seed must be spent almost
entirely on the direct first hits. The signed comparison by itself would
allow compensating excessively big and excessively small rows; the sharp
row cap turns it into an absolute-deviation estimate on the same tuple.
All limits of errors below are relative to the primary unit, not the secondary
unit. The band includes the prime at the square but excludes the one at the cube.
-/

namespace Erdos970.Research.Brun.Edge.Pressure
open Finset Filter Real
noncomputable section

def cube (t : ℝ) : Finset ℕ := Nat.primesLE ⌊t^(1/3 : ℝ)⌋₊
def square (t : ℝ) : Finset ℕ := Nat.primesLE ⌊sqrt t⌋₊
def band (t : ℝ) : Finset ℕ := edgeChildren t 3 2
def firstHit (a : ℤ) (m p : ℕ) : ℝ := (liv (Nat.primesBelow p) p a m).card

theorem direct_identity {T : ℝ} (hT : 1 ≤ T) (a : ℤ) (m : ℕ) :
    ((liv (square T) 1 a m).card : ℝ) + (∑ p ∈ band T, firstHit a m p) =
      ((liv (cube T) 1 a m).card : ℝ) := by
  let r := ⌊T^(1/3 : ℝ)⌋₊
  let P := square T
  have hle : r ≤ ⌊sqrt T⌋₊ := Nat.floor_mono (by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hT (by norm_num))
  have hsmall : P.filter (· ≤ r) = cube T := by
    ext p
    simp only [P, square, mem_filter, Nat.mem_primesLE, cube]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have hlarge : P.filter (r < ·) = band T := by
    ext p
    change p ∈ (square T).filter (r < ·) ↔ p ∈ Nat.primesLE ⌊T^(1/2 : ℝ)⌋₊ \ Nat.primesLE r
    rw [mem_filter, Finset.mem_sdiff, square, sqrt_eq_rpow]
    constructor
    · rintro ⟨hp, hlt⟩
      exact ⟨hp, fun he => hlt.not_ge (Nat.le_of_mem_primesLE he)⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hp, lt_of_not_ge fun hle => hn (Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primesLE hp⟩)⟩
  have hid := Model.liv_buchstab (P := P) (d := 1) (by simp) r a m
  rw [hsmall] at hid
  convert! hid using 2
  change (∑ p ∈ band T, _) = ∑ p ∈ P.filter (r < ·), _
  apply sum_congr hlarge.symm
  intro p hp
  have hpP : p ∈ P := (mem_filter.mp hp).1
  rw [show P = Nat.primesLE ⌊sqrt T⌋₊ from rfl] at hpP ⊢
  rw [Model.strict_primesLE (Nat.le_of_mem_primesLE hpP),one_mul, firstHit]

theorem row_upper {m p : ℕ} (hm : 1 < (m:ℝ)) (hp : p ∈ band m) (a : ℤ) :
    firstHit a m p ≤ 2 * primaryUnit (m/p) + 256 * secondaryUnit (m/p : ℝ) := by
  have hprime := (mem_edgeChildren.mp hp).1
  have hv₁ := one_le_childParam_of_mem_edgeChildren hm le_rfl (by norm_num : (2:ℝ) ≤ 3) hp
  have hv := ((mem_edgeChildren_param_iff hm le_rfl (by norm_num : (2:ℝ) ≤ 3)).mp hp).2.2
  have ht := (Nat.one_lt_cast.mpr hprime.one_lt : (1:ℝ)<p).trans_le (prime_le_child_length hm hprime hv₁)
  have hcap := Sharp.sharp_row_cap (s := Nat.primesBelow p) (fun _ => Nat.prime_of_mem_primesBelow)
    ht (primesLE_floor_sqrt_subset_primesBelow (sqrt_child_length_lt_prime hm hprime (by linarith only [hv])))
    hprime.pos (fun q hq => (Nat.coprime_primes hprime (Nat.prime_of_mem_primesBelow hq)).mpr
      (Nat.mem_primesBelow.mp hq).1.ne') a m
  simpa only [firstHit, primaryUnit, secondaryUnit, mul_div_assoc] using hcap

/-- Uniform in the starting point, independently of whether it is covered. -/
theorem row_variation {m : ℕ} (hm : 1 < (m:ℝ)) (a : ℤ) :
    (∑ p ∈ band m, |firstHit a m p - 2 * primaryUnit (m/p)|) ≤
      ((∑ p ∈ band m, 2 * primaryUnit (m/p)) - (∑ p ∈ band m, firstHit a m p)) +
      512 * (∑ p ∈ band m, secondaryUnit (m/p)) := by
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [abs_le]
  have hn : 0 ≤ secondaryUnit ((m:ℝ)/p) := div_nonneg (by positivity) (sq_nonneg _)
  constructor <;> linarith only [row_upper hm hp a, hn]

/-- Necessary leading-order equality in `L¹` on every actual cover. -/
theorem covered_variation (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    ∀ {k n : ℕ}, k ≤ m.sqrt → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a m →
    (∑ p ∈ band m, |firstHit a m p - 2 * primaryUnit (m/p)|) ≤ ε * primaryUnit m := by
  have h₁ := CubeMatch.cube_direct_cap_le_liv (ε/4) (by positivity)
  have h₂ := CubeTail.covered_sqrt_prefix_uniform (ε/4) (by positivity)
  have h₃ := CubeBand.secondary_tendsto.eventually_lt_const (show (0 : ℝ) < ε/1024 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,h₂,tendsto_natCast_atTop_atTop.eventually h₃,
    eventually_gt_atTop (1:ℕ)] with m hc htail hsec hm
  have hm' : 1 < (m:ℝ) := Nat.one_lt_cast.mpr hm
  have hG : 0 < primaryUnit m := div_pos (zero_lt_one.trans hm') (log_pos hm')
  intro k n hk hn hcard a hcover
  have hC := hc (d := 1) (by decide) (by simp) a m (by simp)
  have hS := htail hk hn hcard a hcover
  have hd := direct_identity hm'.le a m
  change (∑ p ∈ band m, secondaryUnit (m/p) / primaryUnit m) < ε/1024 at hsec
  rw [← sum_div, div_lt_iff₀ hG] at hsec
  change (∑ p ∈ band m, _) ≤ ((liv (cube m) 1 a m).card : ℝ) + _ at hC
  change ((liv (square m) 1 a m).card : ℝ) ≤ _ at hS
  linarith only [row_variation hm' a,hC,hS,hd,hsec]

/-- Covered intervals cannot have much more than `2 log 2` primary units
in the cube seed either. Here we round that coefficient up to `2`. -/
theorem covered_cube_upper : ∀ᶠ m : ℕ in atTop, ∀ {k n : ℕ}, k ≤ m.sqrt → 0 < n →
    n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a m →
    ((liv (cube m) 1 a m).card : ℝ) ≤ 2 * primaryUnit m := by
  have hlog : log (2:ℝ) < 3/4 := log_two_lt_d9.trans (by norm_num)
  have hprim := CubeBand.primary_tendsto.eventually_lt_const hlog
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hprim, eventually_gt_atTop (1:ℕ),
    covered_variation (1/4) (by norm_num), CubeTail.covered_sqrt_prefix_uniform (1/4) (by norm_num)]
    with m hpr hm hvar htail
  have hm' : 1 < (m:ℝ) := Nat.one_lt_cast.mpr hm
  have hG : 0 < primaryUnit m := div_pos (zero_lt_one.trans hm') (log_pos hm')
  intro k n hk hn hcard a hh
  have hd := direct_identity hm'.le a m
  have ht := htail hk hn hcard a hh
  change ((liv (square m) 1 a m).card : ℝ) ≤ _ at ht
  change (∑ p ∈ band m, primaryUnit (m/p) / primaryUnit m) < 3/4 at hpr
  rw [← sum_div, div_lt_iff₀ hG] at hpr
  have he : (∑ p ∈ band m, firstHit a m p) - 2 * (∑ p ∈ band m, primaryUnit (m/p)) ≤ 1/4 * primaryUnit m := by
    rw [mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum fun p _ => le_abs_self _).trans (hvar hk hn hcard a hh)
  linarith only [hd,he,ht,hpr]

end
end Erdos970.Research.Brun.Edge.Pressure
