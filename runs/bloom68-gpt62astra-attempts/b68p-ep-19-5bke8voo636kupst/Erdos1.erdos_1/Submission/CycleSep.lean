import Submission.Core

/-! # Separation by an odd cycle with one rational coordinate -/

namespace E1

open Matrix
open scoped Matrix BigOperators

private lemma cycleSep_row (k : ℕ) (w : Fin (2*k+1) → ℚ) (j : Fin (2*k+1)) :
    (cycleQ k *ᵥ w) (finRotate _ j) = w (finRotate _ j) + w j / 2 := by
  rw [cycleQ, add_mulVec, one_mulVec]
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Equiv.apply_eq_iff_eq, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- At a coordinate of maximum absolute value, the predecessor can cancel at most half of it. -/
private lemma cycleSep_bound (k : ℕ) (w : Fin (2*k+1) → ℚ)
    (hr : ∀ j, |w (finRotate _ j) + w j / 2| < 1) (j : Fin (2*k+1)) : |w j| < 2 := by
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i => |w i|)
  obtain ⟨p, rfl⟩ := (finRotate _).surjective m
  have ht : |w (finRotate _ p)| ≤ |w (finRotate _ p) + w p / 2| + |w p| / 2 := by
    simpa [abs_div] using abs_add_le (w (finRotate _ p) + w p / 2) (-(w p / 2))
  linarith [hm p, hm j, hr p]

/-- A nonzero integral successor is a unit with sign opposite to its predecessor. -/
private def CycleSepStep (x y : ℚ) : Prop :=
  y = 0 ∨ (y = 1 ∧ x < 0) ∨ (y = -1 ∧ 0 < x)

private lemma cycleSep_step {x y : ℚ} (hi : ∃ z : ℤ, y = z) (hb : |y| < 2)
    (hr : |y + x / 2| < 1) : CycleSepStep x y := by
  obtain ⟨z, rfl⟩ := hi
  have hz : |z| < 2 := by exact_mod_cast hb
  obtain ⟨hl, hu⟩ := abs_lt.mp hz
  obtain ⟨hrl, hru⟩ := abs_lt.mp hr
  have hc : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num [CycleSepStep] at * <;> linarith

/-- Each pair of steps preserves the weak sign, including after the tail has stopped. -/
private lemma cycleSep_even (f : ℕ → ℚ) (h : ∀ i, CycleSepStep (f i) (f (i+1))) (k : ℕ) :
    (0 ≤ f 0 → 0 ≤ f (2*k)) ∧ (f 0 ≤ 0 → f (2*k) ≤ 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := h (2*k)
    have h₂ := h (2*k+1)
    unfold CycleSepStep at h₁ h₂
    rw [Nat.mul_succ]
    grind

/-- A nonzero last entry has the sign of the prefix sum. Thus the next nonzero unit
flips that sum to the other side of zero while keeping it strictly between -1 and 1. -/
private lemma cycleSep_prefix (f : ℕ → ℚ) (h : ∀ i, CycleSepStep (f i) (f (i+1)))
    (h0 : |f 0| < 1) (n : ℕ) :
    let s := ∑ i ∈ Finset.range (n+1), f i
    |s| < 1 ∧ (0 < f n → 0 < s) ∧ (f n < 0 → s < 0) ∧ (s = 0 → ∀ i ≤ n, f i = 0) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ]
    obtain ⟨hb, hp, hn, hz⟩ := ih
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    rcases h n with hy | ⟨hy, hx⟩ | ⟨hy, hx⟩
    · simp only [hy, add_zero, hb, lt_irrefl, false_implies, true_and]
      intro hs i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hz hs i (Nat.lt_succ_iff.mp hi)
      · exact hy
    · have := hn hx
      rw [hy, abs_lt]
      grind
    · have := hp hx
      rw [hy, abs_lt]
      grind

/-- The odd cycle separates zero even when the distinguished coordinate need not be integral. -/
theorem cycle_sep (k : ℕ) (w : Fin (2*k+1) → ℚ)
    (hint : ∀ j, j ≠ 0 → ∃ z : ℤ, w j = z) (hsmall : ∀ j, |(cycleQ k *ᵥ w) j| < 1) :
    |∑ j, w j| < 1 ∧ ((∑ j, w j) = 0 → w = 0) := by
  have hr (j : Fin (2*k+1)) : |w (finRotate _ j) + w j / 2| < 1 := by
    rw [← cycleSep_row]
    exact hsmall _
  let f (i : ℕ) : ℚ := if hi : i < 2*k+1 then w ⟨i, hi⟩ else 0
  have hstep (i : ℕ) : CycleSepStep (f i) (f (i+1)) := by
    by_cases hi : i < 2*k
    · let p : Fin (2*k+1) := ⟨i, by omega⟩
      let q : Fin (2*k+1) := ⟨i+1, by omega⟩
      have hpq : finRotate _ p = q := finRotate_of_lt hi
      have hq : q ≠ 0 := by simp [q, Fin.ext_iff]
      have h := hr p
      rw [hpq] at h
      have hc := cycleSep_step (hint q hq) (cycleSep_bound k w hr q) h
      simpa only [f, dif_pos (show i < 2*k+1 by omega), dif_pos (show i+1 < 2*k+1 by omega), p, q]
        using hc
    · exact Or.inl (by simp [f, hi])
  have hw := hr (Fin.last (2*k))
  rw [finRotate_last] at hw
  have hw0 : f 0 = w 0 := by simp [f]
  have hwlast : f (2*k) = w (Fin.last (2*k)) := by simp [f, Fin.last]
  rw [← hw0, ← hwlast] at hw
  obtain ⟨hp, hn⟩ := cycleSep_even f hstep k
  have h0 : |f 0| < 1 := by
    rcases le_total 0 (f 0) with hs | hs
    · rw [abs_of_nonneg hs]
      linarith [hp hs, (abs_lt.mp hw).2]
    · rw [abs_of_nonpos hs]
      linarith [hn hs, (abs_lt.mp hw).1]
  obtain ⟨habs, _, _, hzero⟩ := cycleSep_prefix f hstep h0 (2*k)
  have hsum : (∑ j, w j) = ∑ i ∈ Finset.range (2*k+1), f i := Finset.sum_fin_eq_sum_range w
  rw [hsum]
  refine ⟨habs, fun hs => ?_⟩
  funext j
  simpa only [f, dif_pos j.isLt, Pi.zero_apply] using hzero hs j.val (Nat.lt_succ_iff.mp j.isLt)

end E1
