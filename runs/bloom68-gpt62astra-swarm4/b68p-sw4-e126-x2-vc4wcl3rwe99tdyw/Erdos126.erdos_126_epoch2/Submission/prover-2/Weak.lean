import FormalConjecturesUtil

/-! # Rearrangement of a weak tail bound -/

namespace Erdos126

theorem sum_le_of_weak_tail {A : Finset ℕ} {E : ℕ → ℝ} {L k : ℝ}
    (hA : A.Nonempty) (hL : 0 < L) (hk : 0 ≤ k) (hmax : ∀ b ∈ A, E b ≤ L)
    (hweak : ∀ (B : Finset ℕ), B ⊆ A → ∀ b ∈ B, 0 < E b →
       (∀ x ∈ B, E b ≤ E x) → (B.card : ℝ) * E b ≤ k * L) :
    ∑ b ∈ A, E b ≤ (k + 1) * Real.sqrt A.card * L := by
  classical
  let Q := Real.sqrt A.card
  have hNpos : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hQ : 0 < Q := Real.sqrt_pos.mpr hNpos
  have hQ2 : Q ^ 2 = A.card := Real.sq_sqrt hNpos.le
  let T := L/Q
  have hT : 0 < T := div_pos hL hQ
  let B := A.filter fun x => T ≤ E x
  have hBA : B ⊆ A := Finset.filter_subset ..
  have hB : (B.card : ℝ) * T ≤ k * L := by
    by_cases hbex : B.Nonempty
    · obtain ⟨b,hb,hm⟩ := B.exists_min_image E hbex
      have htb : T ≤ E b := (Finset.mem_filter.mp hb).2
      exact (mul_le_mul_of_nonneg_left htb (Nat.cast_nonneg _)).trans
        (hweak B hBA b hb (lt_of_lt_of_le hT htb) hm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hbex]
      simpa using mul_nonneg hk hL.le
  have hcount : (B.card : ℝ) ≤ k * Q := by
    apply le_of_mul_le_mul_left (a := T) _ hT
    calc
      T * (B.card : ℝ) = (B.card : ℝ) * T := mul_comm ..
      _ ≤ k * L := hB
      _ = T * (k * Q) := by dsimp [T]; field_simp
  calc
    ∑ b ∈ A, E b ≤ ∑ b ∈ A, (T + if b ∈ B then L else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      split_ifs with hh
      · linarith only [hmax b hb, hT]
      · have : E b < T := lt_of_not_ge fun h => hh (Finset.mem_filter.mpr ⟨hb,h⟩)
        linarith
    _ = A.card * T + B.card * L := by simp [Finset.sum_add_distrib, Finset.inter_eq_right.mpr hBA]
    _ ≤ A.card * T + (k * Q) * L := by gcongr
    _ = (k+1) * Q * L := by rw [← hQ2]; dsimp [T]; field_simp; ring

end Erdos126
