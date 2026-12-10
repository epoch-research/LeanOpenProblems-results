import Submission.HeavyTagPeak713

/-! Integer slack for the two sides of a heavy book, and for the fixed seed. -/
namespace HeavyTag713.QuotientLift

theorem halfPages_eq (s : ℕ) : (Pages s+1)/2 = 3*s/4 := by dsimp only [Pages]; omega

theorem counts_room {s a : ℕ} (hs : 2000 ≤ s) (ha : 99*s ≤ 100*a) :
    (Pages s+1)/2 + 250 + 662*(s/10000) < a := by rw [halfPages_eq]; omega

theorem counts_block {s m : ℕ} (hm : 10^8*m ≤ s*s) : m < (s/10000+1)^2 := by
  have hl := Nat.mul_self_lt_mul_self (show s < 10000*(s/10000+1) by omega)
  rw [show 10000*(s/10000+1)*(10000*(s/10000+1)) = 10^8*(s/10000+1)^2 by ring] at hl
  by_contra! h
  exact hl.not_ge ((Nat.mul_le_mul_left (10^8) h).trans hm)

/-- Sufficient room for a half-book, all the old seeds, and 662 bad lists. -/
theorem halfBook_room {s a : ℕ} {δ : ℝ} (hs : 10^10 ≤ s) (hδ : δ ≤ 1 / 10^16)
    (hsize : (1-δ)*(s : ℝ) ≤ a) :
    (Pages s+1)/2 + 250 + 662*(s/10000) < a := by
  have h₁ : (99:ℝ)/100 ≤ 1-δ := by linarith
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg s)).trans hsize
  have h₃ : (99:ℝ)*s ≤ 100*(a:ℝ) := by linarith
  have h₄ : 99*s ≤ 100*a := by exact_mod_cast h₃
  exact counts_room (by omega) h₄

/-- Relative missing-flag density implies the strict integral Markov budget. -/
theorem relative_block_bound {s a b m : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 10^16)
    (ha : (a:ℝ) ≤ (1+δ)*s) (hb : (b:ℝ) ≤ (1+δ)*s) (hm : (m:ℝ) ≤ δ*a*b) :
    m < (s/10000+1)^2 := by
  have h2 : 1 + δ ≤ 2 := by linarith
  have hA := ha.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg s))
  have hB := hb.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg s))
  have hh : (m:ℝ) ≤ (1/10^16)*(2*(s:ℝ))*(2*(s:ℝ)) := calc
    _ ≤ δ*(a:ℝ)*(b:ℝ) := hm
    _ ≤ δ*(2*(s:ℝ))*(2*(s:ℝ)) := by gcongr
    _ ≤ _ := by gcongr
  have h₁ : (10^8 : ℝ)*m ≤ (s:ℝ)*s := by nlinarith only [hh,sq_nonneg (s:ℝ)]
  have h₂ : 10^8*m ≤ s*s := by exact_mod_cast h₁
  exact counts_block h₂

end HeavyTag713.QuotientLift
