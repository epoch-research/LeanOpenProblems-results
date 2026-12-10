import FormalConjecturesUtil

/-!
# Power-law extremal bounds

Positive global upper bounds and eventual lower bounds, with their monotonicity
under ordinary graph containment and the passage to two-sided asymptotics.
-/

namespace Erdos571Proof

open SimpleGraph Filter

/-- A global power-law upper bound, with a positive constant. -/
def HasExtremalUpper {V : Type*} (H : SimpleGraph V) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ β

/-- An eventual power-law lower bound, with a positive constant. -/
def HasExtremalLower {V : Type*} (H : SimpleGraph V) (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * (n : ℝ) ^ β ≤ (extremalNumber n H : ℝ)

variable {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W} {β : ℝ}

theorem HasExtremalUpper.of_isContained (h : H.IsContained J)
    (hJ : HasExtremalUpper J β) : HasExtremalUpper H β := by
  obtain ⟨C, hC, hbound⟩ := hJ
  refine ⟨C, hC, fun n => ?_⟩
  exact (Nat.cast_le.mpr (h.extremalNumber_le (n := n))).trans (hbound n)

theorem HasExtremalLower.of_isContained (h : H.IsContained J)
    (hH : HasExtremalLower H β) : HasExtremalLower J β := by
  obtain ⟨c, hc, N, hbound⟩ := hH
  refine ⟨c, hc, N, fun n hn => ?_⟩
  exact (hbound n hn).trans (Nat.cast_le.mpr (h.extremalNumber_le (n := n)))

theorem isTheta_of_extremal_bounds (hU : HasExtremalUpper H β)
    (hL : HasExtremalLower H β) :
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ β) := by
  obtain ⟨C, _hC, hU⟩ := hU
  obtain ⟨c, hc, N, hL⟩ := hL
  have hb : ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ β ≤ (extremalNumber n H : ℝ) ∧
      (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ β := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨hL n hn, hU n⟩
  constructor
  · apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n H : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) β)] using hn.2
  · apply Asymptotics.IsBigO.of_bound c⁻¹
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n H : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) β)] using
      (le_inv_mul_iff₀ hc).2 hn.1

end Erdos571Proof
