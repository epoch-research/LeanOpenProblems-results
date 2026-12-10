import Submission.Proof.W31.HeightReserve
import Submission.Proof.W31.MaskedPairGain
import Submission.Proof.PairTag2
import Submission.Proof.Work32.MarkerGain
import Submission.Proof.Work32.MarkerFold

/-! # Physical two-marker baseline on the occupied dyads

Only the old, untouched support is charged the root loss. The new row error is
left signed and ungrouped, on the same filtered products as the masked gain.
-/

namespace Pass31
open Finset Filter Real MarkerBox32
open scoped ArithmeticFunction.Moebius

/-- Uniform in the translate, height and both marker supports. The gain need
not be positive; the error is at the integer modulus `d*p*q`. -/
theorem eventually_marker_baseline :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
      ∀ (A : ℤ) (H : ℝ) (I J : Finset ℕ),
      (log (X : ℝ))^1000 ≤ H → H ≤ (X : ℝ)^(0.001 : ℝ) →
      (∀ p ∈ I, p.Prime ∧ TopBand X p) → (∀ q ∈ J, q.Prime ∧ LowBand X q) →
      Smooth7.mass * X * ((c * log H - C * (1 + log (log X))) / (log X)^2) *
          (∑ p ∈ I, 1 / (p : ℝ)) * (∑ q ∈ J, 1 / (q : ℝ)) +
        (∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ MarkerFold32.products X H (tag p q) with ¬ q ∣ d,
          (μ d : ℝ) * (Smooth7.rowMass A X (d*p*q) - Smooth7.mass * ((X : ℝ) / (d*p*q : ℕ)))) -
        K * X * (1 + log (log X)) / (log X)^2 ≤ PairTree1.smoothSurvivor A X := by
  obtain ⟨c, hc, C, hC, L₀, _, pair⟩ := PairGain2.pair_gain_omit
  obtain ⟨K, hK, rootReserve⟩ := eventually_pair_height_reserve
  refine ⟨c, hc, C, hC, K, hK, ?_⟩
  have ht : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rootReserve, ht.eventually_ge_atTop (max L₀ (max 100 (exp 200))),
    eventually_gt_atTop (0 : ℕ)] with X reserve hL hx
  obtain ⟨hLg, h100, hExp⟩ := (by simpa only [max_le_iff] using hL :
    L₀ ≤ log (X : ℝ) ∧ 100 ≤ log (X : ℝ) ∧ exp 200 ≤ log (X : ℝ))
  intro A H I J hlo hcap hI hJ
  have hX : 0 < (X : ℝ) := Nat.cast_pos.mpr hx
  have hL1 : 1 ≤ log (X : ℝ) := le_trans (by norm_num : (1 : ℝ) ≤ 100) h100
  have hLH : log (X : ℝ) ≤ H := (le_self_pow₀ hL1 (by decide : (1000 : ℕ) ≠ 0)).trans hlo
  have hH1 := hL1.trans hLH
  have hH := zero_lt_one.trans_le hH1
  have h200 : 200 ≤ log H := (le_log_iff_exp_le hH).mpr (hExp.trans hLH)
  let D (p q : ℕ) := level X H (tag p q)
  let Z (p q : ℕ) := cutoff (tag p q)
  have room (p : ℕ) (hp : p ∈ I) (q : ℕ) (hq : q ∈ J) :=
    PairGeometry2.tag_prefix hX h100 hH1 (hI p hp).1 (hJ q hq).1 (hI p hp).2 (hJ q hq).2
  have g : PairTree1.Geometry (PairTree1.root X) I J D Z :=
    ⟨fun p hp q hq => (room p hp q hq).1, fun p hp q hq => (room p hp q hq).2⟩
  have bound : ∀ p ∈ I, ∀ q ∈ J,
      (c * log H - C * (1 + log (log X))) / (log X)^2 ≤
        (∑ d ∈ MarkerFold32.products X H (tag p q) with ¬ q ∣ d, (μ d : ℝ) / d) -
          ordinaryMain ⟨(X : ℝ) / ((p : ℝ) * q), q, false⟩ := by
    intro p hp q hq
    obtain ⟨pp, tp⟩ := hI p hp
    obtain ⟨pq, tq⟩ := hJ q hq
    obtain ⟨pLo, pHi⟩ := edge_bracket pp.ne_zero
    obtain ⟨qLo, qHi⟩ := edge_bracket pq.ne_zero
    rw [show (1/1000 : ℝ) = 0.001 by norm_num, show (39/100 : ℝ) = 0.39 by norm_num,
      show (40/100 : ℝ) = 0.40 by norm_num, show (15/100 : ℝ) = 0.15 by norm_num,
      show (16/100 : ℝ) = 0.16 by norm_num] at pair
    have gain := pair hX hH hLg h200 hcap (edge_pos _) (edge_pos _) pq.two_le
      tp.1 tp.2.le tq.1 tq.2.le pLo pHi.le qLo qHi.le
    simpa only [PairGain2.old, PairGain2.new, MarkerFold32.products, level, cutoff, tag, mul_assoc]
      using gain
  have hw := MarkerGain32.weighted_sum_of_pointwise hX.le Smooth7.mass_pos.le bound
  rw [sub_eq_add_neg, add_comm (_ + _) (-_), ← add_assoc]
  exact (add_le_add (add_le_add le_rfl hw) le_rfl).trans (reserve A I J D Z g)

end Pass31
