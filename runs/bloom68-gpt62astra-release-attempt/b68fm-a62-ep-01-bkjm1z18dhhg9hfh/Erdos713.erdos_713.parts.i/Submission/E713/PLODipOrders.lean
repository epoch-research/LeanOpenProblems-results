import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Test orders separated from both binary and ternary powers

Write `t = 2^i`. Both `5*t` and `6*t` are well inside the binary gap
`[4*t, 8*t]`. Let `p` be the greatest power of three at most `7*t`.
Smaller ternary powers are at most `7*t/3`, and larger ones exceed `7*t`.
It remains only to avoid `p`, by picking the candidate on the other side of
`11*t/2`. This construction is independent of any extremal-number estimate.
-/

open Asymptotics Filter Topology

namespace Erdos713Partial.Prism

/-- One of the two candidates, using only integer arithmetic. -/
def dipOrder (i : ℕ) : ℕ :=
  let t := 2^i
  let p := 3 ^ Nat.log 3 (7*t)
  if 2*p ≤ 11*t then 6*t else 5*t

theorem dipOrder_bounds (i : ℕ) : 5 * 2^i ≤ dipOrder i ∧ dipOrder i ≤ 6 * 2^i := by
  unfold dipOrder
  dsimp only
  split <;> omega

theorem dipOrder_strictMono : StrictMono dipOrder := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hu := (dipOrder_bounds i).2
  have hl := (dipOrder_bounds (i+1)).1
  rw [pow_succ] at hl
  have : 0 < (2:ℕ)^i := by positivity
  omega

theorem tendsto_dipOrder_atTop : Tendsto dipOrder atTop atTop := dipOrder_strictMono.tendsto_atTop

theorem dipOrder_separated_two (i a : ℕ) :
    21 * 2^a ≤ 20 * dipOrder i ∨ 21 * dipOrder i ≤ 20 * 2^a := by
  obtain ⟨hl,hu⟩ := dipOrder_bounds i
  by_cases ha : a ≤ i+2
  · have hq : 2^a ≤ (2:ℕ)^i * 4 := calc
      _ ≤ 2^(i+2) := Nat.pow_le_pow_right (by decide) ha
      _ = _ := by rw [pow_add]; rfl
    exact .inl (by omega)
  · have hq : (2:ℕ)^i * 8 ≤ 2^a := calc
      _ = 2^(i+3) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact .inr (by omega)

theorem dipOrder_separated_three (i a : ℕ) :
    21 * 3^a ≤ 20 * dipOrder i ∨ 21 * dipOrder i ≤ 20 * 3^a := by
  let t := 2^i
  let j := Nat.log 3 (7*t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hp : 3^j ≤ 7*t := Nat.pow_log_le_self 3 (by positivity)
  have hn : 7*t < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨hl,hu⟩ : 5*t ≤ dipOrder i ∧ dipOrder i ≤ 6*t := dipOrder_bounds i
  rcases lt_trichotomy a j with ha | ha | ha
  · have hq : (3:ℕ)^(a+1) ≤ 3^j := Nat.pow_le_pow_right (by decide) ha
    rw [pow_succ] at hq
    exact .inl (by omega)
  · have hd : dipOrder i = (if 2*3^j ≤ 11*t then 6*t else 5*t) := rfl
    rw [ha, hd]
    split <;> omega
  · have hq : 7*t < 3^a := hn.trans_le (Nat.pow_le_pow_right (by decide) ha)
    exact .inr (by omega)

/-- Uniform multiplicative separation by `21/20 > 1.01`, in either direction.
The exponent of the comparison power is unrestricted. -/
theorem dipOrder_separated (i q : ℕ) (hq : (∃ a : ℕ, q = 2^a) ∨ ∃ b : ℕ, q = 3^b) :
    21*q ≤ 20*dipOrder i ∨ 21*dipOrder i ≤ 20*q := by
  rcases hq with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact dipOrder_separated_two i a
  · exact dipOrder_separated_three i b

/-- Even on a reindexed sequence, and even when the base can vary between
`2` and `3` from term to term, the dip orders cannot be equivalent to powers. -/
theorem dipOrder_not_equivalent (s m : ℕ → ℕ)
    (hm : ∀ᶠ i in atTop, (∃ a : ℕ, m i = 2^a) ∨ ∃ b : ℕ, m i = 3^b) :
    ¬ IsEquivalent atTop (fun i ↦ (dipOrder (s i) : ℝ)) (fun i ↦ (m i : ℝ)) := by
  intro he
  have hp : ∀ᶠ i in atTop, (0 : ℝ) < m i := by
    filter_upwards [hm] with i hi
    rcases hi with ⟨a, ha⟩ | ⟨b, ha⟩ <;> rw [ha] <;> positivity
  have ht := (isEquivalent_iff_tendsto_one (hp.mono fun _ h ↦ h.ne')).mp he
  change Tendsto (fun i ↦ (dipOrder (s i) : ℝ) / (m i : ℝ)) atTop (𝓝 1) at ht
  have hlo := ht.eventually_const_lt (by norm_num : (20:ℝ)/21 < 1)
  have hhi := ht.eventually_lt_const (by norm_num : (1:ℝ) < 21/20)
  obtain ⟨i, hi, hpos, hlo, hhi⟩ := (hm.and (hp.and (hlo.and hhi))).exists
  have hl := (lt_div_iff₀ hpos).mp hlo
  have hu := (div_lt_iff₀ hpos).mp hhi
  rcases dipOrder_separated (s i) (m i) hi with h | h
  · have : 21*(m i : ℝ) ≤ 20*(dipOrder (s i) : ℝ) := by exact_mod_cast h
    linarith
  · have : 21*(dipOrder (s i) : ℝ) ≤ 20*(m i : ℝ) := by exact_mod_cast h
    linarith

end Erdos713Partial.Prism
