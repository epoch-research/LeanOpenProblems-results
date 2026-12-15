import Submission.ShortSquares

/-! A uniform square obstruction at small lengths, and its extension to even exponents. -/

namespace Erdos672

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

open ShortSquares

private theorem ck5 : check 5 := by decide +kernel
private theorem ck6 : check 6 := by decide +kernel
private theorem ck7 : check 7 := by decide +kernel
private theorem ck8 : check 8 := by decide +kernel
private theorem ck9 : check 9 := by decide +kernel
private theorem ck10 : check 10 := by decide +kernel
private theorem ck11 : check 11 := by decide +kernel
private theorem ck12 : check 12 := by decide +kernel
private theorem ck13 : check 13 := by decide +kernel
private theorem ck14 : check 14 := by decide +kernel
private theorem ck15 : check 15 := by decide +kernel
private theorem ck16 : check 16 := by decide +kernel
private theorem ck17 : check 17 := by decide +kernel
private theorem ck18 : check 18 := by decide +kernel
private theorem ck19 : check 19 := by decide +kernel

theorem short_square {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 19) : PrimeObstruction k 2 := by
  by_cases h : k = 4
  · subst k; exact four_square
  apply check_ok hk hk'
  have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
      k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ck5
  · exact ck6
  · exact ck7
  · exact ck8
  · exact ck9
  · exact ck10
  · exact ck11
  · exact ck12
  · exact ck13
  · exact ck14
  · exact ck15
  · exact ck16
  · exact ck17
  · exact ck18
  · exact ck19

theorem short_even {k l : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 19) (hl : Even l) :
    PrimeObstruction k l := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hl
  intro n d hn hd hc q
  rw [mul_comm, pow_mul]
  exact short_square hk hk' n d hn hd hc (q ^ m)

end Erdos672
