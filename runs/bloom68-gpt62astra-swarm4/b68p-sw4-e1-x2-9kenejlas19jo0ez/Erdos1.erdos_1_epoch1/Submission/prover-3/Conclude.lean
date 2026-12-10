import Submission.CyclicEpisode
import Mathlib

namespace E1D

/-- The cyclic examples and the transfer estimate rule out any universal positive `C`. -/
theorem conclude_disproof
    (H : ∀ (d q : ℕ) [NeZero q] (a : Fin (d+1) → ZMod q),
      (∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
        (∑ i, z i • a i) = 0 → z = 0) →
      ∃ N : ℕ, ∃ A : Finset ℕ, 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
        (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
        N * 2^(d+1) ≤ 6 * q * 2^A.card) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) →
      N ≠ 0 → C * 2^A.card < N) := by
  rintro ⟨C, hC, hLower⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (12 / C)
  have hkC : 12 ≤ ((k : ℝ) + 4) * C := by
    linarith [(div_lt_iff₀ hC).mp hk]
  obtain ⟨d, q, nq, a, hq, ha⟩ := E1Episode.exists_cyclic_weak k
  obtain ⟨N, A, hN, hA, hInj, hSize⟩ := @H d q nq a ha
  have hqR : ((k : ℝ) + 4) * q ≤ 2 * (2 : ℝ)^(d+1) := by exact_mod_cast hq
  have hqC : 6 * (q : ℝ) ≤ C * 2^(d+1) := by
    linarith only [mul_le_mul_of_nonneg_right hkC (by positivity : (0 : ℝ) ≤ q),
      mul_le_mul_of_nonneg_left hqR hC.le]
  have hStrict := mul_lt_mul_of_pos_right (hLower N A ⟨hA, hInj⟩ hN.ne')
    (by positivity : 0 < (2 : ℝ)^(d+1))
  apply hStrict.not_ge
  calc
    (N : ℝ) * 2^(d+1) ≤ 6 * (q : ℝ) * 2^A.card := by exact_mod_cast hSize
    _ ≤ (C * 2^(d+1)) * 2^A.card := mul_le_mul_of_nonneg_right hqC (by positivity)
    _ = C * 2^A.card * 2^(d+1) := mul_right_comm _ _ _

end E1D
