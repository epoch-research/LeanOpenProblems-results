import Submission.BankDef
import Submission.PrEstCount

/-! # Bounding the omission charge and the parity error in the sieve tree -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

private lemma absorb_power {k : ℕ} {x C D a u : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (ha : 0 < a) (hu : a ≤ u) (hD : D / a^k ≤ C) : D * x ≤ C * x * u^k := by
  have h : D ≤ C * u^k := ((div_le_iff₀ (pow_pos ha k)).mp hD).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu k) hC)
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right h hx

/-- Below the fourth-root cutoff, no grandchild can be omitted. -/
private lemma fine_sum_zero {t : ℝ} {z : ℕ} (hz : 4 * log z ≤ t) :
    ∑ p ∈ kids true t z, fine false (t - log p) p = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpz, hp', _⟩ := mem_kids.mp hp
  have hsub : Nat.primesBelow p ⊆ kids false (t - log p) p := by
    intro q hq
    obtain ⟨hqp, hq'⟩ := Nat.mem_primesBelow.mp hq
    refine mem_kids.mpr ⟨hqp, hq', Or.inr ?_⟩
    have h₁ := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hq'.pos) (Nat.cast_le.mpr hqp.le)
    have h₂ := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hp'.pos) (Nat.cast_le.mpr hpz.le)
    linarith
  simp [fine, sdiff_eq_empty_iff_subset.mpr hsub]

/-- The two generations give two factors of the prime-counting function. -/
private lemma fine_sum_le (t : ℝ) (z : ℕ) :
    ∑ p ∈ kids true t z, fine false (t - log p) p ≤ 2 * ((Nat.primesBelow z).card : ℝ)^2 := by
  calc
    _ ≤ (kids true t z).card • (2 * ((Nat.primesBelow z).card : ℝ)) := by
      refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
      have hsub : Nat.primesBelow p \ kids false (t - log p) p ⊆ Nat.primesBelow z :=
        sdiff_subset.trans (Nat.primesBelow_mono (mem_kids.mp hp).1.le)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)
    _ = _ := by simp [kids, nsmul_eq_mul]; ring

/-- At an even vertex the two-prime cost is at most a constant times
`exp t / t²`, and is supported on `log z / t > 1/4`. -/
theorem drop_bound : Drop := by
  intro k
  obtain ⟨T, hT⟩ := eventually_atTop.mp pc
  obtain ⟨C, hC, hTC, hD⟩ := ((eventually_ge_atTop (10 : ℝ)).and
    ((eventually_ge_atTop (2*T)).and (eventually_ge_atTop (32 / ((1:ℝ)/4)^k)))).exists
  refine ⟨C, hC, ?_⟩
  intro t z h ht
  have hC0 : 0 ≤ C := by linarith
  have ht0 := h.pos
  by_cases hz : 4 * log z ≤ t
  · rw [fine_sum_zero hz, powW]
    have := h.log_pos
    positivity
  have hratio : 1 / 4 ≤ log z / t := (le_div_iff₀ ht0).mpr (by linarith)
  have hcount : ((Nat.primesBelow z).card : ℝ) ≤ 2 * exp (t/2) / (t/2) := by
    have hpc := (hT (exp (t/2)) (by linarith [add_one_le_exp (t/2)])).2
    rw [log_exp] at hpc
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hpc
    intro p hp
    obtain ⟨hpz, hp'⟩ := Nat.mem_primesBelow.mp hp
    have hz0 : 0 < (z:ℝ) := Nat.cast_pos.mpr (hp'.pos.trans hpz)
    exact mem_pr.mpr ⟨hp', Nat.cast_pos.mpr hp'.pos, (Nat.cast_le.mpr hpz.le).trans
      ((log_le_iff_le_exp hz0).mp (by linarith [h.he rfl]))⟩
  calc
    _ ≤ 2 * ((Nat.primesBelow z).card : ℝ)^2 := fine_sum_le t z
    _ ≤ 2 * (2 * exp (t/2) / (t/2))^2 := by gcongr
    _ = 32 * (exp t / t^2) := by
      rw [show exp t = exp (t/2)^2 by rw [sq, ← exp_add, add_halves]]
      ring
    _ ≤ C * (exp t / t^2) * (log z / t)^k :=
      absorb_power (by positivity) hC0 (by norm_num) hratio hD
    _ = C * exp t * powW k true t z := by rw [powW]; ring

/-- A saving of `k + 2` powers of the logarithm also pays for the constant
endpoint error, since the cutoff is at least two at every live vertex. -/
theorem remainder : Remainder := by
  intro k
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_exp_div_pow_atTop (k+2)).eventually_ge_atTop 2).and
      (tendsto_exp_atTop.eventually (lio (k+2))))
  obtain ⟨C, hC, hTC, hD⟩ := ((eventually_ge_atTop (10 : ℝ)).and
    ((eventually_ge_atTop T).and (eventually_ge_atTop (2 / (log 2)^k)))).exists
  refine ⟨C, hC, ?_⟩
  intro b y z hy h ht
  have hC0 : 0 ≤ C := by linarith
  have ht0 := h.pos
  have hz : log 2 ≤ log z := log_le_log (by norm_num) (by exact_mod_cast h.hz)
  obtain ⟨h₂, hsum⟩ := hT (log y) (hTC.trans ht)
  rw [exp_log hy] at h₂ hsum
  calc
    _ ≤ y / (log y)^(k+2) + y / (log y)^(k+2) := add_le_add h₂ hsum
    _ = 2 * (y / (log y)^(k+2)) := (two_mul _).symm
    _ ≤ C * (y / (log y)^(k+2)) * (log z)^k :=
      absorb_power (by positivity) hC0 (log_pos (by norm_num)) hz hD
    _ = C * y * powW k b (log y) z := by rw [powW, pow_add, div_pow]; ring

end E970.Tree
