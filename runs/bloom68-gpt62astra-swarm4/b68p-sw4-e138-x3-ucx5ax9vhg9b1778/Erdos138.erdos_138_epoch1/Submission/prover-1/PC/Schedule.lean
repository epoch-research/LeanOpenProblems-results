import Submission.PC.SamplingNum

/-! The numerical schedule, with all the inequalities on the actual dictionaries
and numbers of physical rows in one eventual event. -/

namespace PC.Schedule

open Filter

abbrev k (n : ℕ) := n^16
abbrev t (n : ℕ) := n^10
abbrev B (A n : ℕ) := 2^(A*n^6)
abbrev R (n : ℕ) := 4*(k n)^2+1
abbrev N (A n : ℕ) := (B A n)^(t n)
abbrev K (A n : ℕ) := t n * (B A n)^2
abbrev L (n : ℕ) := n^4
abbrev r (n : ℕ) := n^9
abbrev bDiv (n : ℕ) := n^7
abbrev Dmax (A n : ℕ) := (t n * (R n)^(t n) * B A n + 1)^2 *
    ((2*k n+1)^3)^(t n) * (K A n+1)
abbrev bV := PC.vSize
abbrev bW := PC.wSize
abbrev capV (n : ℕ) := k n / 256
abbrev capW (A n : ℕ) := k n / (256*bV A)
abbrev s (A n : ℕ) := L n / (8*bV A)

/-- Simultaneous natural-number bounds, with the order of factors matching the
ordinary hash chart and strict probability budgets. -/
structure Valid (A n : ℕ) : Prop where
  k_ge : 2 ≤ k n
  t_pos : 0 < t n
  L_pos : 0 < L n
  L_le : L n ≤ k n
  r_pos : 0 < r n
  B_ge : 2 ≤ B A n
  R_lt : R n < B A n
  N_eq : N A n = 2^(A*k n)
  pool_nonempty : (privatePool n).Nonempty
  divisors : ∀ M : ℕ, 0 < M → M ≤ K A n → ((privatePool n).filter (· ∣ M)).card ≤ bDiv n
  dict : Dmax A n ≤ 2^(n^11)
  key_budget : Dmax A n * (k n * bDiv n)^(r n) < (privatePool n).card^(r n)
  U_budget : 2 * Dmax A n < 2^(k n / (128*L n))
  bV_ge : 2 ≤ bV A
  bW_ge : 2 ≤ bW A
  local_budget : ∀ q ∈ privatePool n, 4*q^3 ≤ 2^(s A n)
  V_budget : (N A n)^2 * 2^(2*k n+1) < (bV A)^(capV n / 2)
  W_budget : (N A n)^2 * 2^(k n+1) < (bW A)^(capW A n / 2)
  repair_budget : 4 * (Dmax A n * (K A n+1)^(3*r n)) < 2^(k n / (6*bW A))
  short_edits : 64*(capV n + capW A n) ≤ k n
  long_edits : 6*L n*capW A n ≤ k n*s A n
  capW_pos : 0 < capW A n

theorem eventually_valid (A : ℕ) (hA : 0 < A) : ∀ᶠ n : ℕ in atTop, Valid A n := by
  have hbV : 2 ≤ bV A := capSize_two_le A (by decide : 0 < 256)
  have hbVp : 0 < bV A := by omega
  have hdW : 0 < 256*bV A := Nat.mul_pos (by decide) hbVp
  have hbW : 2 ≤ bW A := capSize_two_le A hdW
  have hbWp : 0 < bW A := by omega
  filter_upwards [eventually_ge_atTop (256*bV A), eventually_ge_atTop (2 : ℕ),
    dict_num_le A, dict_R_lt_B A hA, dict_B_pow_t A, privatePool_large, privatePool_dvd_card_le A,
    PC.key_budget, PC.u_budget, PC.local_budget (bV A) hbVp,
    cap_budget A 256 (by decide), cap_budget A (256*bV A) hdW,
    PC.repair_budget A (6*bW A) 3 (Nat.mul_pos (by decide) hbWp)] with
    n hbig htwo hd hR hN hp hvd hkey hU hlocal hV hW hrep
  have hnp : 0 < n := by omega
  have hD : Dmax A n ≤ 2^(n^11) := calc
    _ = (K A n + 1) * (t n * R n ^ t n * B A n + 1)^2 * ((2*k n+1)^3)^t n := by
      dsimp only [Dmax]; ring
    _ ≤ _ := hd
  have hbigL : 8*bV A ≤ L n := le_trans ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 256)).trans
    hbig) (Nat.le_self_pow (by decide) _)
  refine ⟨htwo.trans (Nat.le_self_pow (by decide) _), Nat.pow_pos hnp, Nat.pow_pos hnp,
    Nat.pow_le_pow_right hnp (by decide : 4 ≤ 16), Nat.pow_pos hnp, ?_, hR, hN,
    Finset.card_pos.mp ((by positivity : 0 < (2 : ℕ)^(n^3/2)).trans_le hp), hvd, hD,
    (Nat.mul_le_mul_right _ hD).trans_lt hkey, (Nat.mul_le_mul_left 2 hD).trans_lt hU,
    hbV, hbW, ?_, ?_, ?_, ?_, short_edit_budget _ _, long_edit_budget _ _ hbVp hbigL,
    Nat.div_pos (hbig.trans (Nat.le_self_pow (by decide) _)) hdW⟩
  · exact (show 1 ≤ R n by dsimp only [R]; omega).trans_lt hR
  · intro q hq
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_privatePool.mp hq).2.2 _)).trans hlocal
  · rw [show N A n = 2^(A*k n) from hN]; exact hV
  · rw [show N A n = 2^(A*k n) from hN]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : k n + 1 ≤ 2*k n+1))).trans_lt hW
  · refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hD)).trans_lt ?_
    simpa only [Nat.reduceAdd, mul_assoc] using hrep

end PC.Schedule
