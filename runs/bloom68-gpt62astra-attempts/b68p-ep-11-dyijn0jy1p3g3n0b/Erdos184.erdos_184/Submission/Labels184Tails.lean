import Submission.ClusterDefs
import Submission.Pools184Counting

/-! Exponential lower tails for prescribed vertex sets, and the per-test budgets. -/

namespace EG184.Routing.LabelSampling

open PoolSampling

private theorem test_scale {s n : ℕ} (hs : 100000 ≤ s) (hn : s^875 ≤ n) :
    100000 * (s : ℝ)^860 ≤ (n : ℝ) := by
  have hs' : 100000 ≤ (s : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ (s : ℝ)^860 * s := by rw [mul_comm]; gcongr
    _ = (s : ℝ)^861 := (pow_succ _ _).symm
    _ ≤ (s : ℝ)^875 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := by exact_mod_cast hn

/-- The probability of missing the quota on a prescribed set is exponentially
small in the cardinality of the set. Tilt the count with parameter `-1`. -/
theorem test_tail {α : Type*} [DecidableEq α] [Fintype α] {s : ℕ} (hs : 100000 ≤ s)
    (W : Finset α) (l : Label) (hW : s^875 ≤ W.card) (P : (α → Label) → Prop)
    (hP : ∀ w, P w → hits W {l} w < s^860) : prob P ≤ Real.exp (-(W.card : ℝ)/24) := by
  classical
  have hc : Fintype.card Label = 6 := by simp [Label, Col]
  have hlarge := test_scale hs hW
  have hhalf := mul_le_mul_of_nonneg_left (show Real.exp (-1) - 1 ≤ -(1/2 : ℝ) by
    linarith only [Real.exp_neg_one_lt_half]) (show 0 ≤ (W.card : ℝ)/6 by positivity)
  calc
    prob P ≤ _ := prob_le_moment W {l} ((s : ℝ)^860) (-1) P fun w hw ↦ by
      have ht : (hits W {l} w : ℝ) < (s : ℝ)^860 := by exact_mod_cast hP w hw
      linarith only [ht]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [Finset.card_singleton, Nat.cast_one, hc, Nat.cast_ofNat]
      linarith only [hlarge, hhalf, (show 0 ≤ (s : ℝ)^860 by positivity)]

/-- Coarser summable bound for at most `3*s^4100` vertex tests. -/
theorem test_rate {s n : ℕ} (hs : 100000 ≤ s) (hn : s^875 ≤ n) :
    Real.exp (-(n : ℝ)/24) ≤ 1 / (s : ℝ)^4101 := by
  have hs' : 100000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have h1 : 1 ≤ (s : ℝ) := by linarith
  have hlog : Real.log s ≤ (s : ℝ)^860 := (Real.log_le_self hs0.le).trans (by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ 860 by decide))
  calc
    _ ≤ Real.exp (-(4101 * Real.log s)) := Real.exp_le_exp.mpr (by
      linarith only [hlog, test_scale hs hn, (show 0 ≤ (s : ℝ)^860 by positivity)])
    _ = _ := by
      rw [Real.exp_neg, show (4101 : ℝ) = ((4101 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hs0, one_div]

/-- Coarser summable bound for at most `3*s^4` port tests. -/
theorem port_rate {s N : ℕ} (hs : 100000 ≤ s) (hN : s^1000 ≤ N) :
    12288 * ((s^778 : ℕ) : ℝ) / N ≤ 1 / (s : ℝ)^5 := by
  have hs' : 100000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have h1 : 1 ≤ (s : ℝ) := by linarith
  have hl : (s : ℝ)^1000 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := (pow_pos hs0 _).trans_le hl
  apply (div_le_div_iff₀ hN0 (by positivity)).mpr
  rw [one_mul, Nat.cast_pow]
  calc
    12288 * (s : ℝ)^778 * (s : ℝ)^5 ≤ s * (s : ℝ)^778 * (s : ℝ)^5 := by gcongr; linarith
    _ = (s : ℝ)^784 := by ring
    _ ≤ (s : ℝ)^1000 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := hl

/-- Total allotted probability over all port and vertex tests. -/
theorem budget {s t m : ℕ} (hs : 100000 ≤ s) (ht : t ≤ s^2) (hm : m ≤ s^4100) :
    ((t : ℝ) * t * 3) * (1/(s : ℝ)^5) + ((m : ℝ) * 3) * (1/(s : ℝ)^4101) < 1 := by
  have hs' : 100000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s : ℝ) := by linarith
  have ht' : (t : ℝ) ≤ (s : ℝ)^2 := by exact_mod_cast ht
  have hm' : (m : ℝ) ≤ (s : ℝ)^4100 := by exact_mod_cast hm
  calc
    _ ≤ ((s : ℝ)^2 * (s : ℝ)^2 * 3) * (1/(s : ℝ)^5) + ((s : ℝ)^4100 * 3) * (1/(s : ℝ)^4101) := by gcongr
    _ = 6 / (s : ℝ) := by field_simp; ring
    _ < _ := (div_lt_iff₀ hs0).mpr (by linarith)

end EG184.Routing.LabelSampling
