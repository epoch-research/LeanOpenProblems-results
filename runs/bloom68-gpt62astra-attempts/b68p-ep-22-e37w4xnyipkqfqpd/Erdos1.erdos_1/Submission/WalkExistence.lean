import Submission.RotorTree

/-! # A finite walk reaching a prescribed positive displacement -/

namespace RotorWalk

/-- With `n` steps left, try to reach `B` from `i` before hitting 0.
At the deadline only a walk already at `B` succeeds. -/
private def stoppedWalk (B : ℕ) : ℕ → ℤ → Prog
  | 0, i => .leaf (decide (i = (B : ℤ)))
  | n + 1, i =>
    if i = (B : ℤ) then .leaf true
    else if i = 0 then .leaf false
    else .fork (stoppedWalk B n (i + 1)) (stoppedWalk B n (i - 1))

private theorem stoppedWalk_good (B n : ℕ) (i : ℤ) :
    (stoppedWalk B n i).Good ((B : ℤ) - i) := by
  induction n generalizing i with
  | zero => by_cases h : i = (B : ℤ) <;> simp [stoppedWalk, Prog.Good, h]
  | succ n ih =>
    by_cases ht : i = (B : ℤ)
    · simp [stoppedWalk, Prog.Good, ht]
    rw [stoppedWalk, if_neg ht]
    by_cases hb : i = 0
    · simp [hb, Prog.Good]
    rw [if_neg hb]
    constructor
    · rw [show (B : ℤ) - i - 1 = B - (i + 1) by ring]
      exact ih _
    · rw [show (B : ℤ) - i + 1 = B - (i - 1) by ring]
      exact ih _

/-- The lower bound is affine in remaining time and quadratic in position:
averaging the two neighboring squares adds exactly one unit of time. -/
private theorem stoppedWalk_bound (B n : ℕ) (hn : n ≤ B ^ 2) (i : ℤ)
    (hi : 0 ≤ i) (hB : i ≤ (B : ℤ)) :
    (n : ℝ) + (i : ℝ) ^ 2 - (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 * (stoppedWalk B n i).prob := by
  induction n generalizing i with
  | zero =>
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have hB' : (i : ℝ) ≤ B := by exact_mod_cast hB
    have hsq := (sq_le_sq₀ hi' (by positivity : (0 : ℝ) ≤ B)).2 hB'
    have hp : 0 ≤ (stoppedWalk B 0 i).prob := by
      by_cases ht : i = (B : ℤ) <;> simp [stoppedWalk, Prog.prob, ht]
    push_cast
    linarith only [hsq, mul_nonneg (sq_nonneg (B : ℝ)) hp]
  | succ n ih =>
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hn
    by_cases ht : i = (B : ℤ)
    · subst i
      simpa [stoppedWalk, Prog.prob] using hn'
    rw [stoppedWalk, if_neg ht]
    by_cases hb : i = 0
    · rw [if_pos hb]
      simpa [hb, Prog.prob, sub_nonpos] using hn'
    rw [if_neg hb, Prog.prob]
    have hn₀ : n ≤ B ^ 2 := Nat.le_of_succ_le hn
    have hp := ih (i := i + 1) hn₀ (by omega) (by omega)
    have hm := ih (i := i - 1) hn₀ (by omega) (by omega)
    push_cast at hp hm ⊢
    linarith only [hp, hm]

/-- From the midpoint of the strip `[0, 2H]`, the quadratic bound at deadline
`(2H)²` gives a success probability of at least `H² / (2H)² = 1/4`. -/
theorem exists_walk (H : ℕ) (hH : 0 < H) :
    ∃ p m : Prog, (Prog.fork p m).Good (H : ℤ) ∧ (1 / 4 : ℝ) ≤ (Prog.fork p m).prob := by
  have hg := stoppedWalk_good (2 * H) ((2 * H) ^ 2) (H : ℤ)
  rw [show ((2 * H : ℕ) : ℤ) - H = H by omega] at hg
  have hbound := stoppedWalk_bound (2 * H) ((2 * H) ^ 2) le_rfl (H : ℤ) (by omega) (by omega)
  have hp : (1 / 4 : ℝ) ≤ (stoppedWalk (2 * H) ((2 * H) ^ 2) H).prob := by
    push_cast at hbound
    have hpos : (0 : ℝ) < (2 * (H : ℝ)) ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hbound]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 * H) ^ 2 ≠ 0 by positivity)
  have ht : (H : ℤ) ≠ ((2 * H : ℕ) : ℤ) := by omega
  have hb : (H : ℤ) ≠ 0 := by omega
  rw [hn, stoppedWalk, if_neg ht, if_neg hb] at hg hp
  exact ⟨_, _, hg, hp⟩

end RotorWalk
