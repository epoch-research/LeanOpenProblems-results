import Submission.EG.Toolbox

/-! # Numerical parameters for the multiscale search

All estimates are integral. One search round corresponds to 100 binary digits
of `lg n`, whereas the exponent of the threshold grows by only three binary
digits per round. -/

namespace EG.Buffer
open Filter

set_option exponentiation.threshold 2100

def ratio : ℕ := 2^1000

def rounds (n : ℕ) : ℕ := Nat.log (2^100) (lg n) + 1

def width (n i : ℕ) : ℕ := (initialWidth n) ^ (8^i)

def gain (n : ℕ) : ℕ := 2*(lg n)^4

/-- Per-vertex density margin (in units of `gain n * betaDen n` times the edge count)
reserved for each remaining round. -/
def margin (n : ℕ) : ℕ := gain n * (betaDen n * width n (rounds n) + n) * lg n

@[simp] theorem width_zero (n : ℕ) : width n 0 = initialWidth n := by simp [width]

theorem width_succ (n i : ℕ) : width n (i+1) = (width n i)^8 := by
  rw [width, pow_succ (8 : ℕ), pow_mul]; rfl

theorem width_pos (n i : ℕ) : 0 < width n i := by
  dsimp [width, initialWidth, lg]; positivity

theorem width_mono (n : ℕ) : Monotone (width n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [width_succ]; exact Nat.le_self_pow (by decide) _

theorem initial_le_width (n i : ℕ) : initialWidth n ≤ width n i :=
  (width_zero n) ▸ width_mono n (Nat.zero_le i)

theorem clean_le_width (n i : ℕ) : cleanWidth n ≤ width n i :=
  (Nat.pow_le_pow_right (by simp [lg] : 0 < lg n) (by decide : 500 ≤ 2000)).trans
    (initial_le_width n i)

theorem rounds_le (n : ℕ) : rounds n ≤ lg n :=
  Nat.log_lt_self _ (by simp [lg])

private theorem K_le_pow (n : ℕ) : lg n ≤ 2^(100*rounds n) := by
  rw [pow_mul]; exact (Nat.lt_pow_succ_log_self (b := 2^100) (by decide) _).le

theorem enough_rounds {n : ℕ} (hK : 2 ≤ lg n) : gain n ≤ ratio^(rounds n) := by
  calc
    _ ≤ (lg n)^5 := by simpa only [gain,pow_succ (lg n) 4,Nat.mul_comm (lg n ^ 4)] using
                           Nat.mul_le_mul_right ((lg n)^4) hK
    _ ≤ (2^(100*rounds n))^5 := Nat.pow_le_pow_left (K_le_pow n) 5
    _ = (2^500)^(rounds n) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ ratio^(rounds n) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 500 ≤ 1000)) _

/-- The log of the greatest threshold, even after polynomial factors, fits
below the *preceding* base-`2^100` power. The first round in this estimate
has index 2. -/
private theorem exponent_bound (j : ℕ) :
    4 + 100*(j+2)*(7+2000*8^(j+2)) ≤ (2^100)^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      _ ≤ 16 * (4 + 100*(j+2)*(7+2000*8^(j+2))) := by
        rw [show j+1+2 = (j+2)+1 by omega, pow_succ (8 : ℕ) (j+2)]
        ring_nf; omega
      _ ≤ 16*((2^100)^(j+1)) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by rw [pow_succ (2^100 : ℕ) (j+1), Nat.mul_comm]; gcongr; decide

/-- Quantitative bound on the last width with slack (we have replaced `r`
by `K`). No uniform fixed polylog upper bound on `s_r` is assumed. -/
theorem last_width_bound {n : ℕ} (hn : n ≠ 0) (hk : 2^100 ≤ lg n) :
    4 * (lg n)^7 * width n (rounds n) < n := by
  have hlog := Nat.log_pos (by decide : 1 < (2^100 : ℕ)) hk
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hlog.ne'
  have hr : rounds n = j+2 := by rw [rounds, hj]
  have he : 4 + 100 * rounds n * (7 + 2000 * 8^rounds n) ≤ lg n := by
    rw [hr]
    apply (exponent_bound j).trans
    rw [show j+1 = Nat.log (2^100) (lg n) from hj.symm]
    exact Nat.pow_log_le_self _ (by simp [lg])
  calc
    _ = 2^2 * (lg n)^(7 + 2000*8^rounds n) := by rw [pow_add, pow_mul, Nat.mul_assoc]; rfl
    _ ≤ 2^2 * (2^(100*rounds n))^(7 + 2000*8^rounds n) := by gcongr; exact K_le_pow _
    _ = 2^(2+100*rounds n*(7+2000*8^rounds n)) := by rw [← pow_mul, ← pow_add]
    _ < 2^n.log2 := by apply Nat.pow_lt_pow_right (by decide); unfold lg at he; omega
    _ ≤ n := Nat.log2_self_le hn

theorem last_width_small {n : ℕ} (hn : n ≠ 0) (hk : 2^100 ≤ lg n) :
    4 * (lg n)^6 * width n (rounds n) < n := by
  apply lt_of_le_of_lt _ (last_width_bound hn hk)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by simp [lg]) (by decide : 6 ≤ 7)))

/-- The scaled bound on all discarded separator vertices, relative to
`n / gain n`. -/
theorem separators_small {n : ℕ} (hk : 4 ≤ lg n) : 4 * rounds n * (lg n)^5 ≤ betaDen n := by
  calc
    _ ≤ 4*(lg n)^6 := by rw [pow_succ (lg n) 5]; have := Nat.mul_le_mul_right ((lg n)^5) (rounds_le n); nlinarith only [this]
    _ ≤ (lg n)^7 := by simpa only [pow_succ (lg n) 6,Nat.mul_comm (lg n ^ 6)] using Nat.mul_le_mul_right ((lg n)^6) hk
    _ ≤ betaDen n := Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 12)

/-- The total margin spent on cut and separator edges is strictly less
than half the guaranteed input density. -/
theorem margins_small {n : ℕ} (hn : n ≠ 0) (hk : 2^100 ≤ lg n) :
    rounds n * margin n < betaDen n * n := by
  have hs : 4 * rounds n * (lg n)^5 * width n (rounds n) < n := by
    apply lt_of_le_of_lt _ (last_width_small hn hk)
    have h := Nat.mul_le_mul_right ((lg n)^5 * width n (rounds n)) (rounds_le n)
    nlinarith only [h]
  have hz := separators_small (n := n) (by omega)
  have hb : 0 < betaDen n := by dsimp [betaDen,lg]; positivity
  dsimp only [margin, gain]
  nlinarith only [Nat.mul_lt_mul_of_pos_right hs hb, Nat.mul_le_mul_right n hz]

theorem gain_le_order {n : ℕ} (hn : n ≠ 0) (hk : 2^100 ≤ lg n) : gain n ≤ n := by
  have hw := width_pos n (rounds n)
  have hpow : (lg n)^4 ≤ (lg n)^6 := Nat.pow_le_pow_right (by simp [lg]) (by decide)
  have hh := Nat.mul_le_mul_left ((lg n)^6) (show 1 ≤ width n (rounds n) from hw)
  unfold gain
  nlinarith only [hpow,hh,last_width_small hn hk,Nat.zero_le ((lg n)^6)]

theorem eventually_large_log (c : ℕ) : ∀ᶠ n : ℕ in atTop, c ≤ lg n := by
  filter_upwards [eventually_ge_atTop (2^c : ℕ)] with n h
  have hn := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^c) h
  exact ((Nat.le_log2 hn.ne').2 h).trans (Nat.le_succ _)

/-- Arbitrary constant slack in both search losses, after comparing with the
input density. Multiplication by `n` recovers the unnormalized edge budgets. -/
theorem eventually_search_losses (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    c * rounds n * (lg n)^5 * width n (rounds n) < n ∧
    c * rounds n * (lg n)^5 ≤ betaDen n := by
  filter_upwards [eventually_large_log c, eventually_large_log (2^100), eventually_ge_atTop 1]
    with n hc hk hn
  have h : c * rounds n * (lg n)^5 ≤ (lg n)^7 := by
    calc
      _ ≤ (lg n * lg n) * (lg n)^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (rounds_le n))
      _ = _ := by ring
  constructor
  · apply lt_of_le_of_lt _ (last_width_bound (by omega) hk)
    exact Nat.mul_le_mul_right _ (by omega)
  · exact h.trans (Nat.pow_le_pow_right (by simp [lg]) (by decide : 7 ≤ 12))

end EG.Buffer
