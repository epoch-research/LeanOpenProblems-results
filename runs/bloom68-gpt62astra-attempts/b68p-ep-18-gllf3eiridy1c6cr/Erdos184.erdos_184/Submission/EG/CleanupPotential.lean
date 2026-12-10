import Submission.EG.Toolbox

/-!
# Integer potential for buffer cleanup

At fixed ambient order `n`, write `K = lg n`. The potential of a support of
order `v` is `v * (K + 2 * ⌊log₂(v²)⌋)`. Squaring before taking the integer
log ensures a full level drop even if the smaller child is a little larger
than half the parent. The linear term pays for peels.
-/

namespace EG.Cleanup

private def level (v : ℕ) := Nat.log 2 (v^2)

private theorem level_mono {u v : ℕ} (h : u ≤ v) : level u ≤ level v :=
  Nat.log_mono_right (Nat.pow_le_pow_left h 2)

private theorem level_le {v n : ℕ} (hv : v ≤ n) : level v ≤ 2*lg n := by
  have hn : n ≤ 2^lg n := Nat.lt_log2_self.le
  calc
    level v ≤ Nat.log 2 ((2^lg n)^2) := Nat.log_mono_right (Nat.pow_le_pow_left (hv.trans hn) 2)
    _ = 2*lg n := by rw [← pow_mul, Nat.log_pow Nat.one_lt_two, Nat.mul_comm]

private theorem level_drop {u v : ℕ} (hu : 0 < u) (h : 3*u ≤ 2*v) : level u + 1 ≤ level v := by
  have hsq : 9 * u^2 ≤ 4 * v^2 := by simpa only [mul_pow, Nat.reducePow] using Nat.pow_le_pow_left h 2
  have hd : u^2 * 2 ≤ v^2 := by omega
  simpa only [level, Nat.log_mul_base Nat.one_lt_two (pow_ne_zero 2 hu.ne')] using
    Nat.log_mono_right (b := 2) hd

private def price (n v : ℕ) := lg n + 2*level v

private theorem price_mono (n : ℕ) {u v : ℕ} (h : u ≤ v) : price n u ≤ price n v := by
  have := level_mono h
  dsimp only [price]; omega

private theorem price_le {n v : ℕ} (h : v ≤ n) : price n v ≤ 5*lg n := by
  have := level_le h
  dsimp only [price]; omega

def potential (n v : ℕ) := v * price n v

theorem potential_mono (n : ℕ) {u v : ℕ} (h : u ≤ v) : potential n u ≤ potential n v :=
  Nat.mul_le_mul h (price_mono n h)

theorem potential_le {n v : ℕ} (h : v ≤ n) : potential n v ≤ 5*lg n*v := by
  simpa only [potential, Nat.mul_comm v] using Nat.mul_le_mul_right v (price_le h)

/-- The supports at a failed test have orders `k+t` and `r=v-k`, so `t`
vertices occur in both children. After paying for those copies there are still
at least `k` units of potential left to pay for the thin cut. -/
theorem split_estimate {n v k t r : ℕ} (hn : v ≤ n) (half : 2*k ≤ v)
    (thin : 8*lg n*t < k) (rest : r+k = v) :
    k+t < v ∧ r < v ∧ potential n (k+t) + potential n r + k ≤ potential n v := by
  have hK : 1 ≤ lg n := by simp [lg]
  have ht : 8*t ≤ k := (Nat.mul_le_mul_right t (show 8 ≤ 8*lg n by omega)).trans thin.le
  have ha := level_drop (u := k+t) (v := v) (by omega) (by omega)
  have hc : price n (k+t) + 2 ≤ price n v := by dsimp only [price]; omega
  have hcopy : t*price n v ≤ k := by
    rw [Nat.mul_comm t]
    exact (Nat.mul_le_mul_right t ((price_le hn).trans (by omega : 5*lg n ≤ 8*lg n))).trans thin.le
  refine ⟨by omega, by omega, ?_⟩
  have hs := Nat.mul_le_mul_left (k+t) hc
  have hb := Nat.mul_le_mul_left r (price_mono n (show r ≤ v by omega))
  have he := congrArg (· * price n v) rest
  dsimp only [potential]
  nlinarith only [hs, hb, he, hcopy, Nat.zero_le t]

/-- Peeling costs at most `10*v` pieces. Scaling piece count by `lg n`, a
one-percent decrease of support pays this using `1000` times the potential. -/
theorem peel_estimate {n v w : ℕ} (hw : 100*w ≤ 99*v) :
    lg n*(10*v) + 1000*potential n w ≤ 1000*potential n v := by
  have h₁ := Nat.mul_le_mul_right (price n v) hw
  have h₂ := Nat.mul_le_mul_left w (price_mono n (show w ≤ v by omega))
  have h₃ := Nat.mul_le_mul_right v (show lg n ≤ price n v from Nat.le_add_right ..)
  dsimp only [potential]
  nlinarith only [h₁,h₂,h₃]

end EG.Cleanup
