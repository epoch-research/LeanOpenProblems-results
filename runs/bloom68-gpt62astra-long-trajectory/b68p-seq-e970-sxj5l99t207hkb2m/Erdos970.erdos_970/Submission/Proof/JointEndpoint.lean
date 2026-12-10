import Submission.Proof.JointLedger

/-! # Covered-square comparison for original prime phases

The missing middle rows pay their entire cap, simultaneously with all the
remaining site and row costs. The length scale and the prime budget vary
together; the constant does not depend on their ratio.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint
open Filter Real Finset
noncomputable section

/-- Part of the bill other than absent middle-label capacities. -/
def incurred (x n : ℕ) (a : ℤ) (d : ℕ) : ℝ :=
  deeper (x^2) a d + (∑ p ∈ used x n, midLoss x n a p) +
    (∑ p ∈ farSet x n, farLoss x a p) + extra x n a

theorem incurred_nonneg : ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ) (a : ℤ) (d : ℕ),
    0 ≤ incurred x n a d := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (tendsto_pow_atTop (α:=ℕ) (by decide : 2 ≠ 0)).eventually deeper_nonneg] with x hx hd n a d
  exact add_nonneg (add_nonneg (add_nonneg (hd a d) (sum_nonneg fun _ hp =>
    midLoss_nonneg hx (mem_filter.mp hp).1 a)) (sum_nonneg fun _ hp => farLoss_nonneg hx hp a))
    (Nat.cast_nonneg _)

theorem incurred_add_missing {x n : ℕ} (hn : 0 < n) (a : ℤ) (d : ℕ) :
    incurred x n a d + (∑ p ∈ Pressure.missing ((x:ℝ)^2) n, cap ((x:ℝ)^2) p) = bill x n a d := by
  have he : (middle x).filter (· ∉ n.primeFactors) = Pressure.missing ((x:ℝ)^2) n := by
    ext p
    simp only [Pressure.missing, middle, mem_filter]
    refine and_congr_right fun hp => not_congr ?_
    exact ⟨Nat.dvd_of_mem_primeFactors, fun h => (mem_edgeChildren.mp hp).1.mem_primeFactors h hn.ne'⟩
  have ht := sum_filter_add_sum_filter_not (middle x) (fun p => p ∈ n.primeFactors) (midLoss x n a)
  have hs : (∑ p ∈ (middle x).filter (· ∉ n.primeFactors), midLoss x n a p) =
       ∑ p ∈ Pressure.missing ((x:ℝ)^2) n, cap ((x:ℝ)^2) p := by
    apply sum_congr he
    intro p hp
    rw [← he] at hp
    simp only [midLoss, if_neg (mem_filter.mp hp).2, sub_zero]
  rw [hs] at ht
  unfold incurred bill used
  linarith only [ht]

/-- A full cover has no hole correction. Absence costs are on the
original shift, without sacrificing any of the remaining costs to rotation. -/
theorem covered_bill : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ {D k n : ℕ}, 0 < D → D*k ≤ x →
    (D:ℝ) ≤ log x → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a (x^2) →
    ∀ d : ℕ, bill x n a d / (8 * secondaryUnit ((x:ℝ)^2)) ≤ log (log x) - log D + C := by
  obtain ⟨C,h⟩ := joint_budget
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ), h] with x hx hb D k n hD hside hlarge hn hk a hcov d
  let s := farSet x n
  have hs : s.card ≤ k := (card_filter_le ..).trans hk
  have hsx := hs.trans ((Nat.le_mul_of_pos_left k hD).trans hside)
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hx' : 1 < (x:ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have hl := log_pos hx'
  have hcard : (s.card:ℝ) * D ≤ x := by
    exact_mod_cast ((Nat.mul_le_mul_right D hs).trans (by rwa [Nat.mul_comm k D]))
  have hratio : max 1 ((s.card:ℝ) * log x / x) ≤ log x / D := by
    refine max_le ((one_le_div hD').mpr hlarge) ((div_le_div_iff₀ hx₀ hD').mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hcard hl.le]
  have hlog := log_le_log (zero_lt_one.trans_le (le_max_left ..)) hratio
  rw [log_div hl.ne' hD'.ne'] at hlog
  have hbill := hb n a d hsx
  rw [holes_eq_empty hn hcov, card_empty, Nat.cast_zero, zero_add, mul_comm] at hbill
  have h₂ : 0 < 8 * secondaryUnit ((x:ℝ)^2) := by
    unfold secondaryUnit; rw [log_pow]; positivity
  exact ((div_le_iff₀ h₂).mpr hbill).trans (add_le_add_left hlog C)

/-- Coefficient 3/4 for the reciprocal-mass test, plus the actual bill on
present labels and original sites. Both terms have the same normalization. -/
theorem covered_incurred : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ {D k n : ℕ}, 0 < D → D*k ≤ x →
    (D:ℝ) ≤ log x → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a (x^2) →
    ∀ d : ℕ, incurred x n a d / (8 * secondaryUnit ((x:ℝ)^2)) +
      ((3:ℝ)/4) * log x * (∑ p ∈ Pressure.missing ((x:ℝ)^2) n, (p:ℝ)⁻¹) ≤ log (log x) - log D + C := by
  obtain ⟨C,h⟩ := covered_bill
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℕ)] with x hb hx D k n hD hside hl hn hk a hcov d
  have hx' : 1 < (x:ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have hs : 1 < (x:ℝ)^2 := one_lt_pow₀ hx' (by decide)
  have hsum : (3 * primaryUnit ((x:ℝ)^2)) * (∑ p ∈ Pressure.missing ((x:ℝ)^2) n, (p:ℝ)⁻¹) ≤
      (∑ p ∈ Pressure.missing ((x:ℝ)^2) n, cap ((x:ℝ)^2) p) := by
    rw [mul_sum]; apply sum_le_sum; intro p hp
    have h₃ := Pressure.cap_three hs (mem_filter.mp hp).1
    have hnn : 0 ≤ secondaryUnit ((x:ℝ)^2/p) := div_nonneg (by positivity) (sq_nonneg _)
    unfold cap
    linarith only [h₃, hnn]
  have hlog := log_pos hx'
  have h₂ : 0 < 8 * secondaryUnit ((x:ℝ)^2) := by unfold secondaryUnit; rw [log_pow]; positivity
  have he : (3 * primaryUnit ((x:ℝ)^2)) / (8 * secondaryUnit ((x:ℝ)^2)) = 3/4 * log x := by
    rw [primaryUnit, secondaryUnit, log_pow]; push_cast
    field_simp [(log_pos hx').ne',hx₀.ne']; ring
  apply le_trans _ (hb hD hside hl hn hk a hcov d)
  rw [← incurred_add_missing hn, add_div, ← he, div_mul_eq_mul_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hsum h₂.le) _

end
end Erdos970.Research.Brun.Edge.Buffer.Joint
