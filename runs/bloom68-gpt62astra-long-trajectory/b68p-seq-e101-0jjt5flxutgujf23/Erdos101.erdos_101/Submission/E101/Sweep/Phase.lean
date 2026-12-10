import Submission.E101.Sweep.Core

/-! A length-four window meets a rank-band boundary in at most three phases. -/
namespace E101.Sweep
open Finset

private theorem bad_phases_le (k l : ℕ) (hk : 4 ≤ k) :
    ((range k).filter (fun s => (l+s)/k ≠ (l+3+s)/k)).card ≤ 3 := by
  have h3 : 3 < k := hk
  have h0 : 0 < k := by omega
  calc
    _ ≤ (Ico (k-3) k).card := by
      apply card_le_card_of_injOn (fun s => (l+s)%k)
      · intro s hs
        obtain ⟨_,hne⟩ := mem_filter.mp hs
        refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ h0⟩
        have heq : l+3+s = (l+s)+3 := by omega
        rw [heq, Nat.add_div (a := l+s) (b := 3) h0, Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3] at hne
        change k-3 ≤ (l+s)%k
        split at hne <;> omega
      · intro s hs u hu he
        exact (Nat.ModEq.add_left_cancel' l he).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hu).1)
    _ = 3 := by rw [Nat.card_Ico]; omega

theorem phase_exists {X : Type*} [Fintype X] (D : Tape X) (k : ℕ) (hk : 4 ≤ k) :
    ∃ s < k, k * (D.boundarySteps k s).card ≤ 3 * D.len := by
  have hsum : ∑ s ∈ range k, (D.boundarySteps k s).card ≤ 3 * D.len := calc
    _ = ∑ t ∈ range D.len, ((range k).filter fun s =>
        (D.left t+s)/k ≠ (D.left t+3+s)/k).card := by
          simp only [Tape.boundarySteps, card_filter]
          rw [sum_comm]
    _ ≤ ∑ _t ∈ range D.len, 3 := sum_le_sum fun t _ => bad_phases_le k (D.left t) hk
    _ = _ := by simp [mul_comm]
  by_contra! h
  have hn : (range k).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hlt := sum_lt_sum_of_nonempty hn (f := fun _ => 3 * D.len)
    (g := fun s => k * (D.boundarySteps k s).card) fun s hs => h s (mem_range.mp hs)
  simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left k hsum)
end E101.Sweep
