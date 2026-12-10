import Submission.ConstructionDSS
import Submission.ConstructionFinset

/-!
# Counterexamples with arbitrarily small normalized maximum

The integer construction has `2^n` distinct subset sums, height at most `3T`,
and `(k + 4)T ≤ 2 · 2^n`. Its normalized height therefore tends to zero.
-/

namespace Erdos1Construction

/-- For every proposed positive constant, a finite sum-distinct set violates
its constant-factor exponential lower bound. -/
theorem counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (M : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 M ∧
        (fun (s : A.powerset) => s.val.sum id).Injective) ∧
      M ≠ 0 ∧ (M : ℝ) < C * (2 : ℝ) ^ A.card := by
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / C)
  have hlarge : 6 < C * ((k : ℝ) + 4) := by
    have hk' : 6 < (k : ℝ) * C := (div_lt_iff₀ hC).mp hk
    nlinarith
  obtain ⟨A, hcard, hsub, hinj⟩ := finset_of_cube_injective (gen k) (3 * auxT k)
    (fun i => (generator_bounds k i).1) (fun i => (generator_bounds k i).2)
    (Z_injective k)
  let M := (3 * auxT k).toNat
  have hM : (M : ℤ) = 3 * auxT k :=
    Int.toNat_of_nonneg (mul_nonneg (by norm_num) (auxT_pos k).le)
  have hMreal : (M : ℝ) = 3 * (auxT k : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < auxN k := by exact_mod_cast auxN_pos k
  have hTpos := auxT_pos k
  have hpow : (2 : ℝ) ^ A.card = (auxN k : ℝ) := by
    rw [hcard]
    exact_mod_cast (auxN_card k).symm
  have hdecay : ((k : ℝ) + 4) * (auxT k : ℝ) ≤ 2 * (auxN k : ℝ) := by
    exact_mod_cast decay_bound k
  have hheight : 3 * (auxT k : ℝ) < C * (auxN k : ℝ) := by
    have hkpos : 0 ≤ (k : ℝ) + 4 := by positivity
    have hs := mul_lt_mul_of_pos_right hlarge hNpos
    by_contra hh
    have hh' : C * (auxN k : ℝ) ≤ 3 * (auxT k : ℝ) := le_of_not_gt hh
    have hm := mul_le_mul_of_nonneg_left hh' hkpos
    nlinarith
  refine ⟨M, A, ⟨hsub, hinj⟩, ?_, ?_⟩
  · intro hz
    rw [hz] at hM
    simp only [Nat.cast_zero] at hM
    omega
  · rw [hMreal, hpow]
    exact hheight

end Erdos1Construction
