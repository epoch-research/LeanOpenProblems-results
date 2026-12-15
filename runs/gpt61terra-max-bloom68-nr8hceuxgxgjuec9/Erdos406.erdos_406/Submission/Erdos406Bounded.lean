import Submission.Erdos406Partial
import Submission.GKPCarry.FiniteRange

/-!
A bounded consequence for Erdős 406 of the kernel-checked finite-range
certificate in `/opt/lean-pool/LeanPool/GKPCarry/FiniteRange.lean`.
This is not the finiteness theorem: the range is `m ≤ 6560`.
-/

namespace Erdos406Bounded

open Erdos406Partial

/-- Within a substantial bounded range, the only admissible exponents are
    `0`, `1`, and `4`.  This does not assert anything beyond the bound. -/
theorem exponents_le_6560 {m : ℕ} (hm : m ≤ 6560) :
    Cantor (4 ^ m) ↔ m = 0 ∨ m = 1 ∨ m = 4 := by
  constructor
  · intro hc
    by_cases hsmall : m < 27
    · interval_cases m <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact False.elim ((not_cantor_of_all_false _ (by decide)) hc)
    · have hc2 := GKPCarry.four_pow_has_two_ternary_twos_in_finite_range
        (m := m) (by omega) hm
      have hmem : 2 ∈ (Nat.digits 3 (4 ^ m)).take (6 * GKPCarry.ternaryLength m) := by
        apply List.count_pos_iff.mp
        dsimp [GKPCarry.hasTwoTernaryTwosBelow] at hc2
        omega
      have hbad := hc (List.mem_of_mem_take hmem)
      simp at hbad
  · rintro (rfl | rfl | rfl) <;> apply cantor_of_all <;> decide

set_option exponentiation.threshold 7000 in
/-- The statement in the original number variable, for even-power bound
    `n ≤ 4^6560`, has exactly the three known solutions. -/
theorem powers_of_two_le_four_pow_6560 (n : ℕ) (hn : n ≤ 4 ^ 6560) :
    (n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]) ↔ n = 1 ∨ n = 4 ∨ n = 256 := by
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨m, rfl⟩ := cantor_power_two_is_power_four n hp hc
    have hm : m ≤ 6560 :=
      (Nat.pow_le_pow_iff_right (a := 4) (n := m) (m := 6560) (by decide)).mp hn
    rcases (exponents_le_6560 hm).mp hc with hm | hm | hm <;> simp [hm]
  · intro h
    rcases h with rfl | rfl | rfl <;> constructor
    all_goals decide

end Erdos406Bounded
