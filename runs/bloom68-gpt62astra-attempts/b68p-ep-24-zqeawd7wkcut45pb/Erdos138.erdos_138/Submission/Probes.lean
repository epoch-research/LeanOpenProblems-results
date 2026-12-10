import FormalConjecturesUtil

/-!
# Divisibility probes from consecutive blocks
-/

namespace E138

open Finset

/-- Probe zero is `1`; probe `q + 1` is the product of the `t` integers
starting at `q * t + 1`. -/
theorem exists_probes {t U : ℕ} (ht : 1 ≤ t) (hsize : (t ^ 4) ^ t ≤ U) :
    ∃ P : Fin (t ^ 3 + 1) → ℕ, (∃ g, P g = 1) ∧
      ∀ j : ℕ, 1 ≤ j → j < t ^ 4 → ∃ g, j ∣ P g ∧ 0 < P g ∧ P g ≤ U := by
  let block (q : Fin (t ^ 3)) := ∏ i ∈ range t, (q.val * t + i + 1)
  refine ⟨Fin.cases 1 block, ⟨0, rfl⟩, ?_⟩
  rintro (_ | k) hj hlt
  · omega
  · have hq : k / t < t ^ 3 := by
      apply (Nat.div_lt_iff_lt_mul ht).2
      rw [← pow_succ]
      exact (Nat.lt_succ_self k).trans hlt
    let q : Fin (t ^ 3) := ⟨k / t, hq⟩
    refine ⟨q.succ, ?_⟩
    change k + 1 ∣ block q ∧ 0 < block q ∧ block q ≤ U
    refine ⟨?_, prod_pos (fun _ _ => Nat.succ_pos _), ?_⟩
    · have hmem := mem_range.mpr (Nat.mod_lt k ht)
      simpa only [q, block, Nat.div_add_mod'] using
        dvd_prod_of_mem (fun i => q.val * t + i + 1) hmem
    · calc
        block q ≤ (t ^ 4) ^ (range t).card := by
          apply prod_le_pow_card
          intro i hi
          calc
            q.val * t + i + 1 ≤ q.val * t + t := by
              rw [Nat.add_assoc]
              exact Nat.add_le_add_left (mem_range.mp hi) _
            _ = (q.val + 1) * t := (Nat.succ_mul _ _).symm
            _ ≤ t ^ 3 * t := Nat.mul_le_mul_right _ q.isLt
            _ = t ^ 4 := (pow_succ t 3).symm
        _ ≤ U := by simpa only [card_range] using hsize

end E138
