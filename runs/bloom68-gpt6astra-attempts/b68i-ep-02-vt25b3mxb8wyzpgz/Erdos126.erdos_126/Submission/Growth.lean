import Submission.Minimum

/-!
An exact combinatorial reformulation of the requested superlogarithmic limit,
and the logarithmic lower estimates that follow from prime coloring alone.
-/

open Filter

namespace Bounds126

lemma real_log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

/-- Superlogarithmic growth is equivalent to domination of every fixed power
by the exponential of the function. -/
theorem superlog_iff_power_bound (f : ℕ → ℕ) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k ≤ 2 ^ f n := by
  constructor
  · intro ht k
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht.eventually_ge_atTop ((k : ℝ) / Real.log 2))
    refine ⟨max 2 N, ?_⟩
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hineq := (le_div_iff₀ hlog).mp (hN n hnN)
    have hineq' : (k : ℝ) * Real.log (n : ℝ) ≤ (f n : ℝ) * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_right hineq real_log_two_pos.le
      field_simp at h
      nlinarith
    have hpow : (n : ℝ) ^ k ≤ (2 : ℝ) ^ f n := by
      apply (Real.log_le_log_iff (pow_pos hnpos k) (pow_pos (by norm_num) (f n))).mp
      simpa only [Real.log_pow] using hineq'
    exact_mod_cast hpow
  · intro hp
    apply tendsto_atTop_atTop.mpr
    intro R
    obtain ⟨k, hk⟩ := exists_nat_gt (R * Real.log 2)
    obtain ⟨N, hN⟩ := hp k
    refine ⟨max 2 N, ?_⟩
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hpow : (n : ℝ) ^ k ≤ (2 : ℝ) ^ f n := by exact_mod_cast hN n hnN
    have hlogs := Real.log_le_log (pow_pos hnpos k) hpow
    simp only [Real.log_pow] at hlogs
    apply (le_div_iff₀ hlog).mpr
    have hk' := mul_le_mul_of_nonneg_right hk.le hlog.le
    nlinarith [real_log_two_pos]

/-- An exact finite-set criterion for the conjectured limit. -/
theorem maximal_superlog_iff_card_power_bound {f : ℕ → ℕ}
    (hf : IsMaximalCount f) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
      A.card ^ k ≤ 2 ^ pairCount A := by
  rw [superlog_iff_power_bound]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, ?_⟩
    intro A hA
    exact (hN A.card hA).trans
      (Nat.pow_le_pow_right (by decide) ((hf A.card).1 A rfl))
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨A, hA, hcount⟩ := maximal_attained hf n
    have hb := hN A (hA ▸ hn)
    simpa only [hA, hcount] using hb

/-- The baseline proves any fixed lower quotient strictly below `1 / log 2`,
not divergence of that quotient. -/
theorem maximal_eventually_ratio_ge {f : ℕ → ℕ} (hf : IsMaximalCount f)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∀ᶠ n : ℕ in atTop, c ≤ (f n : ℝ) / Real.log (n : ℝ) := by
  have htwo := real_log_two_pos
  have hgap : 0 < 1 - c * Real.log 2 := by
    have h := (lt_div_iff₀ htwo).mp hc
    linarith
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    ht.eventually_ge_atTop (Real.log 2 / (1 - c * Real.log 2))] with n hn hlarge
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlarge' := (div_le_iff₀ hgap).mp hlarge
  have hbound := maximal_log_bound hf n
  apply (le_div_iff₀ hlog).mpr
  nlinarith

end Bounds126
