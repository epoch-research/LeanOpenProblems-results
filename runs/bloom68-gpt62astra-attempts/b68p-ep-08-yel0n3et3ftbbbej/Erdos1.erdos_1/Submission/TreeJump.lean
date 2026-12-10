import Submission.TreeCode

/-! # Jumps of the recursive tree code -/

namespace Erdos1Code

/-- A successor either takes the full raw step and adds one to the count,
or takes the same step reduced by one modulus. -/
private theorem exists_jump (h : ℕ) (x : Word h) :
    ∃ y : Word h,
      (raw h y = raw h x + Q h ∧ count h y = count h x + 1) ∨
      raw h y = raw h x + (Q h - B h) := by
  induction h with
  | zero =>
    change Bool at x
    cases x with
    | false => exact ⟨true, Or.inl ⟨by decide, by decide⟩⟩
    | true => exact ⟨false, Or.inr (by decide)⟩
  | succ h ih =>
    rcases x with ⟨b, l, r⟩
    cases b with
    | false =>
      refine ⟨(true, l, r), Or.inl ⟨?_, ?_⟩⟩ <;>
        simp [raw, count, bit] <;> ring
    | true =>
      obtain ⟨l', ⟨hl, hcl⟩ | hl⟩ := ih l
      · obtain ⟨r', ⟨hr, hcr⟩ | hr⟩ := ih r
        · refine ⟨(false, l', r'), Or.inl ⟨?_, ?_⟩⟩
          · simp [raw, bit, Q, hl, hr]
            ring
          · simp [count, bit, hcl, hcr]
            ring
        · refine ⟨(false, l', r'), Or.inr ?_⟩
          simp [raw, bit, Q, B, hl, hr]
          ring
      · refine ⟨(false, l', r), Or.inr ?_⟩
        simp [raw, bit, Q, B, hl]
        ring

/-- After `t` jumps, `k` counts the steps reduced by one modulus.
When `k = 0`, every step added one to the count. -/
private theorem exists_walk (h : ℕ) (x : Word h) (t : ℕ) :
    ∃ (z : Word h) (k : ℤ), 0 ≤ k ∧
      raw h z = raw h x + Q h * (t : ℤ) - B h * k ∧
      (k = 0 → count h z = count h x + (t : ℤ)) := by
  induction t with
  | zero => exact ⟨x, 0, by simp⟩
  | succ t ih =>
    obtain ⟨z, k, hk, hz, hc⟩ := ih
    obtain ⟨w, ⟨hw, hwc⟩ | hw⟩ := exists_jump h z
    · refine ⟨w, k, hk, ?_, ?_⟩
      · rw [hw, hz, Nat.cast_succ]
        ring
      · intro hk0
        rw [hwc, hc hk0, Nat.cast_succ, add_assoc]
    · refine ⟨w, k + 1, by omega, ?_, ?_⟩
      · rw [hw, hz, Nat.cast_succ]
        ring
      · intro hk0
        omega

theorem raw_fiber (h : ℕ) (hi : ∀ x y : Word h, B h ∣ raw h y - raw h x → x = y)
    (x y : Word h) (hd : Q h ∣ raw h y - raw h x) :
    raw h y - raw h x = Q h * (count h y - count h x) := by
  have forward (a b : Word h) (t : ℕ) (ht : raw h b - raw h a = Q h * (t : ℤ)) :
      raw h b - raw h a = Q h * (count h b - count h a) := by
    obtain ⟨z, k, _, hz, hc⟩ := exists_walk h a t
    have hdiff : raw h b - raw h z = B h * k := by linear_combination ht - hz
    have hzb := hi z b ⟨k, hdiff⟩
    subst z
    have hzero : B h * k = 0 := by simpa using hdiff.symm
    have hk0 : k = 0 := (mul_eq_zero.mp hzero).resolve_left (B_pos h).ne'
    rw [ht, hc hk0]
    ring
  obtain ⟨k, hk⟩ := hd
  by_cases hk0 : 0 ≤ k
  · apply forward x y k.toNat
    rwa [Int.toNat_of_nonneg hk0]
  · have hn : 0 ≤ -k := by omega
    have hr := forward y x (-k).toNat (by
      rw [Int.toNat_of_nonneg hn]
      linear_combination -hk)
    linear_combination -hr

end Erdos1Code
