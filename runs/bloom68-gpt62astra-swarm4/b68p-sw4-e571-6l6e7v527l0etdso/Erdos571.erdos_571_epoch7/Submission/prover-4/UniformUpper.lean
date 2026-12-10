import FormalConjecturesUtil

/-!
# Uniform power upper bounds for extremal numbers

Below the cutoff of an asymptotic estimate we use the number of unordered vertex pairs
as a bound on the number of edges. In particular, the extremal number at zero is zero.
-/

open Asymptotics Filter SimpleGraph

namespace E571

/-- A power upper bound on the extremal number of `H` at infinity extends, with a
positive constant, to every order `n`, including zero. -/
theorem uniform_extremal_upper {X : Type*} (H : SimpleGraph X) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ γ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ γ := by
  have hex (n : ℕ) : extremalNumber n H ≤ n.choose 2 := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ _
    exact card_edgeFinset_le_card_choose_two
  obtain ⟨c, hc, hbound⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound.bound
  let C := max c (N.choose 2 : ℝ)
  have hC : 0 < C := hc.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun n => ?_⟩
  have hpow : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hn : N ≤ n
  · have hlarge : (extremalNumber n H : ℝ) ≤ c * (n : ℝ) ^ γ := by
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow] using hN n hn
    exact hlarge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  by_cases hn0 : n = 0
  · subst n
    have hzero : extremalNumber 0 H = 0 := Nat.le_zero.mp (by simpa using hex 0)
    simpa only [hzero, Nat.cast_zero] using mul_nonneg hC.le hpow
  · have hone : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    calc
      (extremalNumber n H : ℝ) ≤ (N.choose 2 : ℝ) := by
        exact_mod_cast (hex n).trans (Nat.choose_le_choose 2 (le_of_lt (lt_of_not_ge hn)))
      _ ≤ C := le_max_right _ _
      _ ≤ C * (n : ℝ) ^ γ := le_mul_of_one_le_right hC.le (Real.one_le_rpow hone hγ)

end E571
