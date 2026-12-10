import Submission.Proof.Surplus127Partition
import Submission.Proof.Supply126Margin

/-! Literal floor cutoff, full-bank tests, and the eight-box error fraction.
No relative mass or regularity statement about a class is an input here. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126 Real Filter
open scoped Topology
noncomputable section

/-- Explicit error budget in units of X², for the scheduled Z and H. -/
def fraction (k : ℕ) (L W V : ℝ) : ℝ :=
  64/(L^20) + 512*W^2*(4*(8*L^3*W^2/V)^k) + 512*W^2*(2*(16*L^3/W^2)^k)

theorem fraction_limit {A α : ℝ} (hA : 10 ≤ A) (ha : 3*A+4 ≤ α) :
    Tendsto (fun L : ℝ => fraction 8 L (L^A) (L^α)) atTop (𝓝 0) := by
  obtain ⟨keep,drop⟩ := eight_margins hA ha
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<20)).const_mul (64:ℝ)
  have lim := (small.add (drop.const_mul 512)).add (keep.const_mul 512)
  simp only [mul_zero,add_zero] at lim; apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L h
  dsimp only [fraction]; rw [rpow_neg h.le]; norm_num only [rpow_ofNat]; ring

namespace Family
variable (F : Family)

/-- Produce Tests directly from the eligibility masks in the Supply126
log-power banks and an owner of the usual dyad. No conductor bounds supplied. -/
theorem tests_dyad {N p : ℕ} {L α M B P₀ : ℝ} (hN : 0<N) (hL : 1≤L) (hP : 0<P₀) (hp : (p:ℝ) < 2*P₀)
    (hX : F.X = sqrt (N/P₀)) (hα : α≤M) (size : 2≤F.W^4) (sep : 2*⌊F.W^4⌋₊<p)
    (target : F.Q ⊆ fullBank L M (2*M)) (slot : F.S ⊆ fullBank L α (α*B))
    (defect : ∀ s ∈ F.D, L^α ≤ (s:ℝ)) : F.Tests N p ⌊F.W^4⌋₊ L (L^α) := by
  have hl := zero_lt_one.trans_le hL
  refine ⟨hN,hL,rpow_pos_of_pos hl _,(Nat.one_le_floor_iff _).mpr (by linarith),sep,by linarith only [Nat.lt_floor_add_one (F.W^4),size],?_,?_,?_,?_⟩
  · rw [hX,sq_sqrt (by positivity)]
    calc (p:ℝ)*(N/P₀) ≤ 2*P₀*(N/P₀) := mul_le_mul_of_nonneg_right hp.le (by positivity)
         _ = _ := by field_simp
  · exact fun _ hs => (rpow_le_rpow_of_exponent_le hL hα).trans (mem_band.mp (mem_filter.mp (target hs)).1).2.1.le
  · exact fun _ hs => (mem_band.mp (mem_filter.mp (slot hs)).1).2.1.le
  · intro s hs hn; rcases F.banks.poles with one | sub
    · exact (hn (mem_singleton.mp (one ▸ hs))).elim
    · exact defect s (sub hs)

/-- Ordinary radius contributes at most `64/L^20` in units of X². -/
theorem budget_fraction {L V : ℝ} (z : (F.Z:ℝ) ≤ F.X/L^10) (k : ℕ) :
    (8*(F.Z:ℝ))^2 + 512*F.X^2*F.W^2*(4*(8*L^3*F.W^2/V)^k) + 512*F.X^2*F.W^2*(2*(16*L^3/F.W^2)^k) ≤
      F.X^2*fraction k L F.W V := by
  have ord := pow_le_pow_left₀ (Nat.cast_nonneg F.Z) z 2
  have iden : (F.X/L^10)^2 = F.X^2/L^20 := by rw [div_pow,← pow_mul]
  rw [iden] at ord
  calc _ = 64*(F.Z:ℝ)^2 + 512*F.X^2*F.W^2*(4*(8*L^3*F.W^2/V)^k) + 512*F.X^2*F.W^2*(2*(16*L^3/F.W^2)^k) := by ring
       _ ≤ 64*(F.X^2/L^20) + 512*F.X^2*F.W^2*(4*(8*L^3*F.W^2/V)^k) + 512*F.X^2*F.W^2*(2*(16*L^3/F.W^2)^k) := by gcongr
       _ = _ := by unfold fraction; ring

/-- Where Z is a floor, the bound above is available without an extra test. -/
theorem ordinary_floor {L : ℝ} (hL : 1≤L) (hz : F.Z=⌊F.X/L^10⌋₊) : (F.Z:ℝ) ≤ F.X/L^10 := by
  rw [hz]; exact Nat.floor_le (div_nonneg F.X_nonneg (pow_nonneg (zero_le_one.trans hL) _))

end Family
end
end Erdos970.Research.Surplus127
