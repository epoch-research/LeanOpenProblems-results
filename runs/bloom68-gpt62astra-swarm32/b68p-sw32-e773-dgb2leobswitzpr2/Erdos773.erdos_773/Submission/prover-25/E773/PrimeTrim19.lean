import Submission.E773.PrimeFrames

/-! Inputs to the physical angular trim for the full set of unsigned prime-pair angles. -/

namespace E773

/-- The scale, density, and pointwise inputs, before any angles are discarded.
Only the lower bound `2 ≤ K` from `Budget l K` is needed. -/
theorem PrimeBand.trim19_hypotheses {l K : ℕ} (B : PrimeBand l)
    (hK : 2 ≤ K) (henough : B.enough K) (hl : K ^ 6 ≤ l) :
    0 < bigN l ∧
    (short l) ^ 2 ≤ K ^ 4 * B.angles.card ∧
    8 * K ^ 2 * (short l) ^ 2 ≤ bigN l ∧
    ∀ a ∈ B.angles, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (short l : ℤ) ∧
      (short l : ℤ) ^ 2 ≤ 16 * D a ∧ D a ≤ (short l : ℤ) ^ 2 ∧ IsCoprime (U a) (V a) := by
  have hKl : K ≤ l := (Nat.le_self_pow (by decide : 6 ≠ 0) K).trans hl
  have hl2 : 2 ≤ l := hK.trans hKl
  have hlpos : 0 < l := by omega
  have hshort : K < short l := hKl.trans_lt (by
    simpa only [short, pow_one] using Nat.pow_lt_pow_right hl2 (by decide : 1 < 2))
  have hH : (short l) ^ 2 = height l := by rw [short, height, ← pow_mul]
  refine ⟨pow_pos hlpos _, ?_, ?_, ?_⟩
  · calc
      (short l) ^ 2 = height l := hH
      _ ≤ 4 * K ^ 2 * B.angles.card := B.height_le_card_angles henough hshort
      _ ≤ K ^ 4 * B.angles.card := Nat.mul_le_mul_right _ <| calc
        4 * K ^ 2 ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2)
        _ = K ^ 4 := (pow_add K 2 2).symm
  · have hbase : 8 * K ^ 2 ≤ l ^ 3 * l ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hl2 3) (Nat.pow_le_pow_left hKl 2)
    calc
      8 * K ^ 2 * (short l) ^ 2 ≤ l ^ 3 * l ^ 2 * (short l) ^ 2 := Nat.mul_le_mul_right _ hbase
      _ = l ^ 9 := by rw [short]; ring
      _ ≤ bigN l := by
        unfold bigN
        exact pow_le_pow_right₀ hlpos (by decide : 9 ≤ 100000)
  · intro a ha
    have h := B.frame_spec ha
    have hHz : (height l : ℤ) = (short l : ℤ) ^ 2 := by rw [← hH, Nat.cast_pow]
    rw [← hHz]
    exact ⟨h.pos, h.lt, h.ub, h.lb_norm, h.ub_norm, h.coprime_UV⟩

/-- With density coefficient `K^4`, the trim cutoff `J = K^14` works even at `K = 2`. -/
theorem trim19_le_pow14 {K : ℕ} (hK : 2 ≤ K) : 192 * K ^ 2 * K ^ 4 ≤ K ^ 14 := by
  have h192 : 192 ≤ K ^ 8 := (by decide : 192 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hK 8)
  calc
    192 * K ^ 2 * K ^ 4 ≤ K ^ 8 * K ^ 2 * K ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h192)
    _ = K ^ 14 := by ring

end E773
