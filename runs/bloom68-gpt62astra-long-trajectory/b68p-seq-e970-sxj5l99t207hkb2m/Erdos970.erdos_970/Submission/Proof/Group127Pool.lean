import Submission.Proof.Group127Identity

/-! # Signed weighted pooling across owners

The group is selected first, using a single orientation for its coefficient.
In particular a large supply is proved without moving a norm past the
`q` sum in the favorable direction. -/
namespace Erdos970.Research.Group127
open Finset Surplus127
open scoped BigOperators Classical
noncomputable section
variable (F : Family)

def orient (g : Key F.r) : ℝ := if 0 ≤ scalar F g then 1 else -1
def signedScore (N b k H p R : ℕ) (g : Key F.r) := orient F g * (joint F N b k H p R g).re

theorem signed_le (N b k H p R : ℕ) (g : Key F.r) : signedScore F N b k H p R g ≤ ‖joint F N b k H p R g‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _); unfold signedScore orient; split_ifs
  · simpa only [one_mul] using le_abs_self _
  · simpa only [neg_one_mul] using neg_le_abs _

theorem retained_pool (N b k H R : ℕ) (O : Finset ℕ) :
    (𝔼 p ∈ O, F.retainedSum N b k H p R) = ∑ g ∈ groups F H, prefactor F g * (𝔼 p ∈ O, signedScore F N b k H p R g) := by
  have hp (p) : F.retainedSum N b k H p R = ∑ g ∈ groups F H, prefactor F g * signedScore F N b k H p R g := by
    rw [retained_grouped]; apply sum_congr rfl; intro g _
    unfold prefactor signedScore orient; split_ifs with h
    · rw [abs_of_nonneg h,one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  simp_rw [hp]; rw [expect_sum_comm]; simp_rw [← mul_expect]

/-- Global selection, with **signed unsplit** mean, stronger than selecting
using a sum of norms. The comparison is strict to exclude an empty pool. -/
theorem select_signed (N b k H R : ℕ) (O : Finset ℕ) {s : ℝ}
    (high : s * (∑ g ∈ groups F H, prefactor F g) < 𝔼 p ∈ O, F.retainedSum N b k H p R) :
    ∃ g ∈ groups F H, s < 𝔼 p ∈ O, signedScore F N b k H p R g := by
  by_contra! bad
  apply high.not_ge
  rw [retained_pool,mul_sum]; refine sum_le_sum fun g hg => ?_
  rw [mul_comm s]; exact mul_le_mul_of_nonneg_left (bad g hg) (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

/-- Threshold owners under a unit upper envelope (no lower bound needed). -/
theorem many {O : Finset ℕ} (ne : O.Nonempty) (y : ℕ → ℝ) {δ : ℝ} (dt : 0 < δ)
    (unit : ∀ p ∈ O, y p ≤ 1) (high : 8*δ < 𝔼 p ∈ O, y p) :
    let I := O.filter fun p => 6*δ ≤ y p
    δ*O.card ≤ (I.card:ℝ) ∧ I.Nonempty := by
  let I := O.filter fun p => 6*δ ≤ y p
  have hn : 0<(O.card:ℝ) := Nat.cast_pos.mpr ne.card_pos
  rw [expect_eq_sum_div_card,lt_div_iff₀ hn] at high
  have ub : ∑ p ∈ O, y p ≤ O.card*(6*δ) + (I.card:ℝ) := calc
    _ ≤ ∑ p ∈ O, (6*δ + if 6*δ ≤ y p then 1 else 0) := by
      apply sum_le_sum; intro p hp; split_ifs with h
      · linarith only [dt,unit p hp]
      · simp; exact le_of_not_ge h
    _ = _ := by simp [sum_add_distrib,nsmul_eq_mul,sum_boole,I]
  have h : δ*O.card ≤ (I.card:ℝ) := by linarith only [high,ub,mul_pos dt hn]
  exact ⟨h,card_pos.mp (Nat.cast_pos.mp ((mul_pos dt hn).trans_le h))⟩

end
end Erdos970.Research.Group127
