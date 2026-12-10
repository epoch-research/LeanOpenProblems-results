import Submission.CubeLowerOrbit

/-!
# Infinitely many positive points in the rational orbit

If a point and its successor both have a negative coordinate, the magnitude
of that coordinate is at least one and decreases by a factor at most `3/4`.
On a hypothetical all-negative tail this gives a decrease of at least `1/4`
per step, contradicting the Archimedean property of the rationals.
-/

namespace CubeLowerBound

def negSize (x y : ℚ) : ℚ := max (-x) (-y)

private lemma tangent_swap (x y : ℚ) : tangentU x y = tangentV y x := by
  unfold tangentU tangentV
  rw [show y ^ 3 - x ^ 3 = -(x ^ 3 - y ^ 3) by ring, div_neg]
  ring

private lemma signed_contraction {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hc : y ^ 3 = x ^ 3 + 9)
    (hbad : ¬ (0 ≤ tangentU y (-x) ∧ 0 ≤ tangentV y (-x))) :
    1 ≤ x ∧ negSize (tangentU y (-x)) (tangentV y (-x)) ≤ 3 / 4 * x := by
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hd : 0 < 9 + 2 * x ^ 3 := by linarith
  have hu : tangentU y (-x) = y * (9 - x ^ 3) / (9 + 2 * x ^ 3) := by
    unfold tangentU
    rw [show (-x) ^ 3 = -(x ^ 3) by ring, hc]
    ring
  have hv : tangentV y (-x) = x * (18 + x ^ 3) / (9 + 2 * x ^ 3) := by
    unfold tangentV
    rw [show (-x) ^ 3 = -(x ^ 3) by ring, hc]
    ring
  have hvpos : 0 < tangentV y (-x) := by
    rw [hv]
    exact div_pos (mul_pos hx (by linarith)) hd
  have hbig : 9 < x ^ 3 := by
    by_contra h
    apply hbad
    refine ⟨?_, hvpos.le⟩
    rw [hu]
    exact div_nonneg (mul_nonneg hy.le (by linarith)) hd.le
  have hxone : 1 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℚ) ≤ 1) hx.le (by decide : 3 ≠ 0)).mp
    norm_num
    linarith
  have hybound : y ≤ 3 / 2 * x := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity : (0 : ℚ) ≤ 3 / 2 * x)
    nlinarith only [hc, hbig]
  refine ⟨hxone, ?_⟩
  have hhalf : negSize (tangentU y (-x)) (tangentV y (-x)) ≤ y / 2 := by
    apply max_le
    · rw [hu, ← neg_div]
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hy]
    · linarith
  linarith

/-- One bad step followed by another bad step contracts the negative coordinate. -/
theorem step_contraction {x y : ℚ} (hc : x ^ 3 + y ^ 3 = 9)
    (hbad : ¬ (0 ≤ x ∧ 0 ≤ y))
    (hnext : ¬ (0 ≤ tangentU x y ∧ 0 ≤ tangentV x y)) :
    1 ≤ negSize x y ∧
      negSize (tangentU x y) (tangentV x y) ≤ 3 / 4 * negSize x y := by
  by_cases hx : 0 ≤ x
  · have hy : y < 0 := lt_of_not_ge (fun hy => hbad ⟨hx, hy⟩)
    have hy3 : y ^ 3 < 0 := (show Odd 3 by decide).pow_neg hy
    have hxpos : 0 < x := (show Odd 3 by decide).pow_pos_iff.mp (by linarith : 0 < x ^ 3)
    have hs := signed_contraction (x := -y) (y := x) (by linarith) hxpos
      (by nlinarith only [hc]) (by simpa only [neg_neg] using hnext)
    have hsize : negSize x y = -y := max_eq_right (by linarith)
    simpa only [neg_neg, hsize] using hs
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hx3 : x ^ 3 < 0 := (show Odd 3 by decide).pow_neg hxneg
    have hypos : 0 < y := (show Odd 3 by decide).pow_pos_iff.mp (by linarith : 0 < y ^ 3)
    have hnext' : ¬ (0 ≤ tangentU y x ∧ 0 ≤ tangentV y x) := by
      rw [tangent_swap y x, ← tangent_swap x y, and_comm]
      exact hnext
    have hs := signed_contraction (x := -x) (y := y) (by linarith) hypos
      (by nlinarith only [hc]) (by simpa only [neg_neg] using hnext')
    simp only [neg_neg] at hs
    rw [tangent_swap y x, ← tangent_swap x y] at hs
    have hsize : negSize x y = -x := max_eq_left (by linarith)
    rw [hsize]
    simpa only [negSize, max_comm] using hs

/-- Indices whose point lies in the nonnegative quadrant. -/
def good (k : ℕ) : Prop := 0 ≤ u k ∧ 0 ≤ v k

/-- Every tail of the orbit contains a nonnegative point. -/
theorem exists_good_ge (N : ℕ) : ∃ k : ℕ, N ≤ k ∧ good k := by
  by_contra h
  have hbad : ∀ k, N ≤ k → ¬ good k := by
    intro k hk hg
    exact h ⟨k, hk, hg⟩
  let s : ℕ → ℚ := fun k => negSize (u (N + k)) (v (N + k))
  have hstep (k : ℕ) : 1 ≤ s k ∧ s (k + 1) ≤ 3 / 4 * s k := by
    have hn := hbad (N + k + 1) (by omega)
    unfold good at hn
    rw [(rational_step (N + k)).1, (rational_step (N + k)).2] at hn
    have hs := step_contraction (rational_cubes (N + k))
      (hbad (N + k) (by omega)) hn
    simpa only [s, Nat.add_assoc, ← (rational_step (N + k)).1,
      ← (rational_step (N + k)).2] using hs
  have hlinear (k : ℕ) : s k + (k : ℚ) / 4 ≤ s 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hs := hstep k
        push_cast
        linarith [hs.1, hs.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * s 0)
  have hl := hlinear k
  have hs := (hstep k).1
  linarith

/-- There are infinitely many such indices. -/
theorem good_infinite : Set.Infinite {k : ℕ | good k} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hg⟩ := exists_good_ge (N + 1)
  exact ⟨k, hg, by omega⟩

/-- In fact these points have strictly positive, rather than merely nonnegative, coordinates. -/
theorem good_iff_positive (k : ℕ) : good k ↔ 0 < u k ∧ 0 < v k := by
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h.1 (u_ne_zero k).symm,
      lt_of_le_of_ne h.2 (v_ne_zero k).symm⟩
  · exact fun h => ⟨h.1.le, h.2.le⟩

#print axioms step_contraction
#print axioms exists_good_ge
#print axioms good_infinite

end CubeLowerBound
