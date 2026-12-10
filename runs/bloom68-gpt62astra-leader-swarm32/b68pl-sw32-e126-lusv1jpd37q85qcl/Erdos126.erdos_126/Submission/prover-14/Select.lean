import Submission.Basic
import Submission.FactorWeights

namespace Erdos126

theorem select_deep {M x y : ℕ} {S : Finset ℕ}
    (hM : 16 < M) (hfar : M ≤ (nsum x y) ^ 2) (_hx : 0 < x) (_hy : 0 < y)
    (hs : (nsum x y).primeFactors ⊆ S) :
    ∃ p ∈ S, 0 < depth p x y ∧ Real.log M ≤ 4 * (S.card : ℝ) * score p x y := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have h1 : Real.log M ≤ 2 * Real.log (nsum x y) := by
    calc
      _ ≤ Real.log (((nsum x y : ℕ) : ℝ) ^ 2) := Real.log_le_log hMpos (by exact_mod_cast hfar)
      _ = _ := by rw [Real.log_pow]; norm_num
  have h2 : 4 * Real.log 2 ≤ Real.log (M : ℝ) := by
    calc
      _ = Real.log ((2 : ℝ)^4) := (Real.log_pow (2:ℝ) 4).symm
      _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2^4 ≤ M by omega))
  obtain ⟨p, hp, h⟩ := exists_deep_prime (D:=Real.log M / 4) hs (by positivity) (by linarith)
  change Real.log M / 4 / (S.card : ℝ) ≤ score p x y at h
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hw := (div_le_iff₀ hcard).mp h
  refine ⟨p, hp, ?_, by linarith⟩
  by_contra! hz
  obtain hz' : depth p x y = 0 := Nat.le_zero.mp hz
  simp [score, hz'] at hw
  linarith

end Erdos126
