import Submission.E126ThresholdData
import Submission.E126Arithmetic

/-! Common pair functions for the arithmetic and height arguments. -/
namespace E126Architecture

noncomputable def natPairF (a b : ℕ) : ℝ :=
  Interfaces.pairF (a : ℚ) (b : ℚ)

def natRatioSum (a b : ℕ) : ℕ :=
  Interfaces.ratioSum ((a : ℚ) / (b : ℚ))

lemma pairF_self (a : ℚ) : Interfaces.pairF a a = 0 := by
  simp [Interfaces.pairF]

lemma pairF_eq_log {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Interfaces.pairF a b = Real.log (flat (Interfaces.ratioSum (a / b)) : ℕ) := by
  by_cases h : a = b
  · subst b
    simp [Interfaces.pairF, Interfaces.ratioSum, flat, ne_of_gt ha]
  · simp [Interfaces.pairF, Interfaces.correction, flat, h]

lemma pairF_bounds {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (1/2 : ℝ) * hdist a b ≤ Interfaces.pairF a b ∧
      Interfaces.pairF a b ≤ hdist a b + Real.log 2 := by
  rw [pairF_eq_log ha hb]
  exact rational_pair_log_bounds (div_pos ha hb)

lemma pairF_nonneg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ Interfaces.pairF a b := by
  exact (mul_nonneg (by norm_num) (hdist_nonneg a b)).trans (pairF_bounds ha hb).1

lemma natPairF_self (a : ℕ) : natPairF a a = 0 := pairF_self _

lemma natPairF_eq_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    natPairF a b = Real.log (flat (natRatioSum a b) : ℕ) := by
  exact pairF_eq_log (by exact_mod_cast ha) (by exact_mod_cast hb)

lemma natPairF_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ natPairF a b := pairF_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb)

end E126Architecture
