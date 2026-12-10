import Submission.HierarchyParams

/-! # A bounded per-vertex potential for the sparse separator recursion

Sparse children have total order at most `n + 2n/L²`, where `L = log(2n)`,
and each has order at most `3n/4`. The factor `2 - 100/(100+L)` drops by
at least `6/L²` in each child. It stays between one and two, so the drop
pays for the overlap as well as for the already removed long cycles.
-/
namespace EG.Budget
open Hierarchy
noncomputable section

def factor (n : ℕ) : ℝ := 2 - 100 / (100 + logOrder n)

def potential (n : ℕ) : ℝ := (n : ℝ) * factor n

private theorem logOrder_nonneg (n : ℕ) : 0 ≤ logOrder n := by
  cases n with
  | zero => simp [logOrder]
  | succ n => apply Real.log_nonneg; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem one_le_factor (n : ℕ) : 1 ≤ factor n := by
  have h := logOrder_nonneg n
  unfold factor
  linarith only [(div_le_one (by linarith : 0 < 100 + logOrder n)).mpr (by linarith : (100:ℝ) ≤ 100 + logOrder n)]

theorem factor_le_two (n : ℕ) : factor n ≤ 2 := by
  have h := logOrder_nonneg n
  exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))

private theorem logOrder_mono {m n : ℕ} (h : m ≤ n) : logOrder m ≤ logOrder n := by
  by_cases hm : m = 0
  · simpa [hm, logOrder] using logOrder_nonneg n
  · apply Real.log_le_log (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)

theorem factor_mono {m n : ℕ} (h : m ≤ n) : factor m ≤ factor n := by
  unfold factor
  have h0 := logOrder_nonneg m
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by linarith) (add_le_add_right (logOrder_mono h) 100)) _

theorem potential_diff {m n : ℕ} (h : m ≤ n) : (n:ℝ) - m ≤ potential n - potential m := by
  have hmn : (0:ℝ) ≤ (n:ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr h)
  have h₁ := mul_le_mul_of_nonneg_left (one_le_factor n) hmn
  have h₂ := mul_le_mul_of_nonneg_left (factor_mono h) (Nat.cast_nonneg (α := ℝ) m)
  dsimp [potential]; linarith only [h₁,h₂]

/-- Uniform decrement even for the zero-order child (where `Real.log 0 = 0`). -/
private theorem logOrder_drop {m n : ℕ} (hL : 100 ≤ logOrder n) (hm : (m:ℝ) ≤ 3*n/4) :
    logOrder m ≤ logOrder n - 1/4 := by
  by_cases h : m = 0
  · simp only [h, logOrder, Nat.cast_zero, mul_zero, Real.log_zero]
    change 100 ≤ Real.log (2*(n:ℝ)) at hL; linarith
  · have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hn : (0:ℝ) < n := by linarith
    have he := Real.log_le_log (by positivity : (0:ℝ) < 2*m) (show (2:ℝ)*m ≤ (2*n)*(3/4) by linarith)
    rw [Real.log_mul (show (2*(n:ℝ)) ≠ 0 by positivity) (show (3/4:ℝ) ≠ 0 by norm_num)] at he
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
    unfold logOrder; linarith only [he,hlog]

private theorem factor_drop {m n : ℕ} (hL : 100 ≤ logOrder n) (hm : (m:ℝ) ≤ 3*n/4) :
    factor m ≤ factor n - 6 / logOrder n ^ 2 := by
  let a := 100 + logOrder m
  let b := 100 + logOrder n
  let L := logOrder n
  have hp : 0 < a := by have := logOrder_nonneg m; dsimp [a]; linarith
  have hq : 0 < b := by dsimp [b]; linarith
  have hl : 0 < L := by dsimp [L]; linarith
  have hab : a ≤ b - 1/4 := by dsimp [a,b]; linarith only [logOrder_drop hL hm]
  have hb₂ : b ≤ 2*L := by dsimp [b,L]; linarith
  have hab' : a*b ≤ 4*L^2 := by
    calc a*b ≤ (2*L)*(2*L) := mul_le_mul (by linarith) hb₂ hq.le (by positivity)
         _ = _ := by ring
  have hdiff : 6/L^2 ≤ 100/a - 100/b := by
    rw [div_sub_div _ _ hp.ne' hq.ne']
    apply (div_le_div_iff₀ (sq_pos_of_pos hl) (mul_pos hp hq)).mpr
    nlinarith only [hab', mul_le_mul_of_nonneg_right hab (sq_nonneg L)]
  change 2 - 100/a ≤ 2 - 100/b - 6/L^2
  linarith

theorem potential_sparse {m₁ m₂ n : ℕ} (hL : 100 ≤ logOrder n)
    (h₁ : (m₁:ℝ) ≤ 3*n/4) (h₂ : (m₂:ℝ) ≤ 3*n/4)
    (ht : (m₁:ℝ) + m₂ ≤ n + 2*n / logOrder n ^ 2) :
    potential m₁ + potential m₂ + n / logOrder n ^ 4 ≤ potential n := by
  let L := logOrder n
  let z := factor n - 6/L^2
  have hl : 1 ≤ L := by dsimp [L]; linarith
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hlow : 0 ≤ z := le_trans (by linarith only [one_le_factor m₁]) (factor_drop hL h₁)
  have hhigh : z ≤ 2 := (sub_le_self _ (by positivity : (0:ℝ) ≤ 6/L^2)).trans (factor_le_two n)
  have hsum : potential m₁ + potential m₂ ≤ ((m₁:ℝ) + m₂) * z := by
    rw [add_mul]; exact add_le_add
      (mul_le_mul_of_nonneg_left (factor_drop hL h₁) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (factor_drop hL h₂) (Nat.cast_nonneg _))
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right ht hlow)
  change _ ≤ ((n:ℝ) + 2*n/L^2) * z at hsum'
  have hcost : (n:ℝ) / L^4 ≤ n / L^2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hp) (pow_le_pow_right₀ hl (by decide : 2 ≤ 4))
  have hpen := mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ 2*(n:ℝ)/L^2)
  have hz : n*z = potential n - 6*n/L^2 := by unfold potential; dsimp [z]; ring
  rw [add_mul,hz] at hsum'
  change _ + (n:ℝ)/L^4 ≤ potential n
  simp only [mul_div_assoc] at hsum' hpen
  linarith only [hsum', hpen, hcost, (by positivity : (0:ℝ) ≤ n / L^2)]

end
end EG.Budget
