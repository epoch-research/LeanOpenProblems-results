import Submission.Proof.BufferSplice
import Submission.Proof.BufferDirect

/-! # The amount of real income needed at a quadratic-scale cover

The comparison is in critical-square height units (eight secondary units).
The losses are fixed constants; in particular no uniformity as an exponent
tends to zero is assumed. A depth, or a missing-label rotation, may be
selected after the interval is given.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Filter Real
noncomputable section

def cashHeight (x : ℕ) (a : ℤ) (depth : ℕ) : ℝ :=
  combinedPay (x^2) a depth / (8 * secondaryUnit ((x:ℝ)^2))

private theorem square_unit_pos {x : ℕ} (hx : 1 < x) : 0 < secondaryUnit ((x:ℝ)^2) := by
  have hh : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  exact div_pos (sq_pos_of_pos (zero_lt_one.trans hh)) (sq_pos_of_pos (log_pos (one_lt_pow₀ hh (by decide))))

theorem square_normalize {x : ℕ} (hx : 1 < x) (a : ℤ) :
    ((liv (Pressure.square ((x:ℝ)^2)) 1 a (x^2)).card : ℝ) / (8*secondaryUnit ((x:ℝ)^2)) =
    Sharp.squareHeight x a := by
  have hxr : 1 < (x:ℝ) := Nat.one_lt_cast.mpr hx
  unfold Pressure.square Sharp.squareHeight secondaryUnit
  rw [sqrt_sq x.cast_nonneg, Nat.floor_natCast, log_pow]; push_cast
  field_simp [(zero_lt_one.trans hxr).ne', (log_pos hxr).ne']; ring

theorem cash_le_height : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ a d,
    cashHeight x a d ≤ Sharp.squareHeight x a + C := by
  obtain ⟨C,h⟩ := actual_square_pay
  refine ⟨C/8, ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).eventually h, eventually_gt_atTop (1:ℕ)]
    with x h hx a d
  have hh := h a d
  rw [Nat.cast_pow] at hh
  have hf := square_unit_pos hx
  rw [← square_normalize hx a, cashHeight]
  apply (div_le_div_of_nonneg_right hh (mul_nonneg (by norm_num) hf.le)).trans_eq
  rw [add_div]; congr 1; field_simp

/-- Direct savings all the way from the cube cut to the square cut have
already been counted; they must not be added a second time. -/
theorem direct_le_pay : ∀ᶠ m : ℕ in atTop, ∀ a : ℤ,
    (∑ p ∈ Pressure.band m, max 0 (2*primaryUnit ((m:ℝ)/p) - Pressure.firstHit a m p)) ≤
      combinedPay m a 1 := by
  filter_upwards [direct_inner,band_partition] with m hd hp a
  rw [← hp]
  exact add_le_add (hd a) le_rfl

/-- Missing labels can be rotated *together* to produce cash on an interval
that is still covered. The constant here keeps the unit of the parent length. -/
theorem rotate_for_income : ∀ᶠ m : ℕ in atTop, ∀ {k n : ℕ}, k ≤ m.sqrt → 0 < n →
    n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a m → ∃ a' : ℤ,
    Sharp.Covered n a' m ∧ primaryUnit m * (∑ p ∈ Pressure.missing m n, (p:ℝ)⁻¹) ≤ combinedPay m a' 1 := by
  filter_upwards [direct_le_pay, Pressure.covered_cube_upper, eventually_gt_atTop (1:ℕ)] with m hd hu hm
  intro k n hk hn hc a hcov
  let R := Pressure.missing m n
  let r := ⌊(m:ℝ)^(1/3 : ℝ)⌋₊
  have hR (p) (hp : p ∈ R) : p.Prime ∧ r < p ∧ ¬ p ∣ n := by
    obtain ⟨hb,hnp⟩ := mem_filter.mp hp
    obtain ⟨hpr,hy,_⟩ := mem_edgeChildren.mp hb
    exact ⟨hpr, (Nat.floor_lt (rpow_nonneg (Nat.cast_nonneg _) _)).mpr hy, hnp⟩
  obtain ⟨a', -, _, hsum, hcover⟩ := CubeRotate.exists_rotate m hn a hR
  refine ⟨a', hcover hcov, ?_⟩
  have hm' : 1 < (m:ℝ) := Nat.one_lt_cast.mpr hm
  have hb : R ⊆ Pressure.band m := filter_subset ..
  have hw : 0 ≤ (∑ p ∈ R, (p:ℝ)⁻¹) := sum_nonneg fun _ _ => by positivity
  have h₁ : (3 * primaryUnit m) * (∑ p ∈ R, (p:ℝ)⁻¹) ≤ ∑ p ∈ R, 2 * primaryUnit (m/p) := by
    rw [mul_sum]; exact sum_le_sum fun p hp => Pressure.cap_three hm' (hb hp)
  have h₂ : (∑ p ∈ R, Pressure.firstHit a' m p) ≤ 2 * primaryUnit m * (∑ p ∈ R, (p:ℝ)⁻¹) :=
    hsum.trans (mul_le_mul_of_nonneg_right (hu hk hn hc a hcov) hw)
  have h₃ : (∑ p ∈ R, 2 * primaryUnit (m/p)) - (∑ p ∈ R, Pressure.firstHit a' m p) ≤ combinedPay m a' 1 := by
    rw [← sum_sub_distrib]
    apply (sum_le_sum fun (p : ℕ) _ => le_max_right (0:ℝ) (2*primaryUnit ((m:ℝ)/p) - Pressure.firstHit a' m p)).trans
    exact (sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => le_max_left ..).trans (hd a')
  change primaryUnit m * (∑ p ∈ R, (p:ℝ)⁻¹) ≤ _
  linarith only [h₁,h₂,h₃]

/-- A matched lower bound on payable *actual* income suffices. The finite
depth need not be fixed in advance or be uniform in the shift. -/
theorem quadratic_if_income (lower : ∃ B : ℝ, ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∃ d : ℕ,
    log (log x) - B ≤ cashHeight x a d) :
    ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k → (uniformLength k:ℝ) ≤ C*k^2 := by
  obtain ⟨B,hb⟩ := lower
  obtain ⟨C,hc⟩ := cash_le_height
  apply Sharp.quadratic_of_critical_lower
  refine ⟨B+C,eventually_atTop.mp ?_⟩
  filter_upwards [hb,hc] with x hx hu a
  obtain ⟨d,hd⟩ := hx a
  linarith only [hd,hu a d]

/-- A full budget comparison for *both* the entire income tree and the
inverse prime-label test. `D` may be taken arbitrarily large on a putative
superquadratic sequence. This forces the matched shortfall `log D-O(1)`. -/
theorem covered_pressure : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ {D k n : ℕ}, 0 < D → 0 < k → D*k ≤ x →
    (D:ℝ) ≤ log x → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a (x^2) →
    (∀ d, cashHeight x a d ≤ log (log x) - log D + C) ∧
      log x / 4 * (∑ p ∈ Pressure.missing (x^2 : ℕ) n, (p:ℝ)⁻¹) ≤ log (log x) - log D + C := by
  obtain ⟨C,hc⟩ := cash_le_height
  refine ⟨log 4+134+C, ?_⟩
  filter_upwards [hc, (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).eventually rotate_for_income,
    eventually_gt_atTop (1:ℕ)] with x hcash hrot hx
  intro D k n hD hk hside hlarge hn hc a hcov
  have hbudget (a' : ℤ) (h : Sharp.Covered n a' (x^2)) (d : ℕ) := (hcash a' d).trans (add_le_add_left
    (Sharp.covered_deficit hD hk hx hside hlarge hn hc a' h) C)
  constructor
  · exact fun d => (hbudget a hcov d).trans_eq (by ring)
  · have hkx := (Nat.le_mul_of_pos_left k hD).trans hside
    obtain ⟨a',hh,hr⟩ := hrot (hkx.trans (Nat.le_sqrt'.mpr le_rfl)) hn hc a hcov
    have hxu := square_unit_pos hx
    have hxr : 1 < (x:ℝ) := Nat.one_lt_cast.mpr hx
    rw [Nat.cast_pow] at hr
    apply le_trans _ ((hbudget a' hh 1).trans_eq (by ring))
    unfold cashHeight
    apply le_trans _ (div_le_div_of_nonneg_right hr (mul_nonneg (by norm_num) hxu.le))
    apply le_of_eq
    simp only [Nat.cast_pow,primaryUnit,secondaryUnit,log_pow,Nat.cast_ofNat]
    field_simp [(zero_lt_one.trans hxr).ne', (log_pos hxr).ne']; ring

end
end Erdos970.Research.Brun.Edge.Buffer
