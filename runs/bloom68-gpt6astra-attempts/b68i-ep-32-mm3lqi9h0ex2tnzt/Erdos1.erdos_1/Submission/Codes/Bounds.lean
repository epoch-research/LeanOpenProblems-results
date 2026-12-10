import Submission.Codes.Arithmetic

/-! The quantitative vanishing estimate for the root-to-capacity ratio. -/

set_option autoImplicit false

namespace Erdos1Counterexample
namespace Codes

/-- The reciprocal density increases by at least one half at each step. -/
theorem reciprocal_step (l : ℕ) :
    (cap l : ℝ) / root l + 1 / 2 ≤ (cap (l+1) : ℝ) / root (l+1) := by
  have hr : (0 : ℝ) < root l := by exact_mod_cast (root_bounds l).1
  have hlt : (root l : ℝ) < cap l := by exact_mod_cast (root_bounds l).2
  have hden : (0 : ℝ) < (root l : ℝ) * (2 * (cap l : ℝ) - root l) :=
    mul_pos hr (by linarith)
  rw [root_succ_real, cap_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ hden).mpr
  have hid : ((cap l : ℝ) / root l + 1 / 2) *
      ((root l : ℝ) * (2 * (cap l : ℝ) - root l)) =
      2 * (cap l : ℝ)^2 - (root l : ℝ)^2 / 2 := by
    field_simp
    ring
  rw [hid]
  nlinarith [sq_nonneg (root l : ℝ)]

theorem reciprocal_bound (l : ℕ) :
    ((l : ℝ) + 4) / 2 ≤ (cap l : ℝ) / root l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have hi := reciprocal_step l
    push_cast
    linarith

/-- The audited quantitative estimate, without asymptotic notation. -/
theorem root_ratio_bound (l : ℕ) :
    (root l : ℝ) / cap l ≤ 2 / ((l : ℝ) + 4) := by
  have hr : (0 : ℝ) < root l := by exact_mod_cast (root_bounds l).1
  have hU : (0 : ℝ) < cap l := by exact_mod_cast cap_pos l
  have ht : (0 : ℝ) < (l : ℝ) + 4 := by positivity
  have h := (le_div_iff₀ hr).mp (reciprocal_bound l)
  apply (div_le_div_iff₀ hU ht).mpr
  linarith

theorem exists_small_successor (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, (root (k+1) : ℝ) < ε * (cap (k+1) : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ε)
  have hsmall : 2 / (((k+1 : ℕ) : ℝ) + 4) < ε := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k+1 : ℕ) : ℝ) + 4)).mpr
    have h := (div_lt_iff₀ hε).mp hk
    push_cast
    nlinarith
  have h := lt_of_le_of_lt (root_ratio_bound (k+1)) hsmall
  exact ⟨k, (div_lt_iff₀ (by exact_mod_cast cap_pos (k+1))).mp h⟩

end Codes
end Erdos1Counterexample
