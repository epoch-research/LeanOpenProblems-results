import Submission.Proof.PairGain2
import Submission.Proof.W31.ExtendedMain
import Submission.Proof.W31.OmitMarker

/-! # Two-marker gain for the independent main with the marker actually omitted -/

open Finset Real Pass31
open scoped ArithmeticFunction.Moebius

namespace Pass31

/-- The omission estimate expressed in the integer modulus that indexes the rows.
It applies in either phase and does not require `q` to be prime. -/
theorem abs_masked_main_sub {s : State} (hE : 1 ≤ s.E) {q : ℕ} (hq : 0 < q) :
    |(∑ d ∈ s.pathProducts with ¬q ∣ d, (μ d : ℝ) / d) - ordinaryMain s| ≤
      (1 + s.ell) / q := by
  rw [← signed_main_omit_eq_pathProducts]
  exact abs_weighted_sum_omit_dvd_sub_le hE hq _ (fun ps _ => (abs_neg_one_pow ps.length).le)

end Pass31

namespace PairGain2

/-- Actual gain after deletion of every `q`-multiple from the new support. All constants
are uniform on the boxes. The old main is the unmasked alternating path sum. -/
theorem pair_gain_omit :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ > (0 : ℝ), ∀ {X H : ℝ} {P Q p q : ℕ},
      0 < X → 0 < H → L₀ ≤ log X → 200 ≤ log H → H ≤ X^(1/1000 : ℝ) →
      0 < P → 0 < Q → 2 ≤ q → X^(39/100 : ℝ) ≤ p → (p : ℝ) ≤ X^(40/100 : ℝ) →
      X^(15/100 : ℝ) ≤ q → (q : ℝ) ≤ X^(16/100 : ℝ) →
      P ≤ p → p ≤ 2*P → Q ≤ q → q ≤ 2*Q →
      let s := old X p q; let t := new X H P Q
      (c*log H - C*(1 + log (log X)))/(log X)^2 ≤
        (∑ d ∈ t.pathProducts with ¬q ∣ d, (μ d : ℝ) / d) - ordinaryMain s := by
  obtain ⟨c,hc,C,hC,L₀,hL,est⟩ := pair_gain ordinaryMain (ordinaryMain_extended_gain 4 (by norm_num))
  refine ⟨c,hc,C,hC,L₀,hL,?_⟩
  intro X H P Q p q hX hH hL₀ hG hhx hP hQ hq hpl hpu hql hqu hPp hpP hQq hqQ s t
  have gain := est hX hH hL₀ hG hhx hP hQ hq hpl hpu hql hqu hPp hpP hQq hqQ
  have hx100 : 100 ≤ log X := by
    have h := log_le_log hH hhx
    rw [log_rpow hX] at h
    linarith only [h,hG]
  have g := MainGain2.geometry_of_box hX hH (Nat.cast_pos.mpr (hP.trans_le hPp))
    (Nat.cast_pos.mpr (hQ.trans_le hQq)) (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr hQ)
    hx100 hG hhx hpl hpu hql hqu (Nat.cast_le.mpr hPp) (by exact_mod_cast hpP)
    (Nat.cast_le.mpr hQq) (by exact_mod_cast hqQ)
  have ht : 1 ≤ t.E := by
    apply (log_nonneg_iff (by dsimp [t,new]; positivity : 0 < t.E)).mp
    change 0 ≤ log (X*H^(1/100:ℝ)/(4*((P:ℝ)*Q)))
    linarith only [g.base_lo,g.extend_lo,hx100,hG]
  have hm := (abs_le.mp (abs_masked_main_sub ht (show 0 < q by omega))).1
  calc
    _ ≤ ordinaryMain t - ordinaryMain s - (1 + t.ell) / q := gain
    _ ≤ _ := by linarith only [hm]

end PairGain2
