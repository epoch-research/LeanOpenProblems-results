import Submission.E101.Weld.Tiles

/-!
# Deterministic amplification of the good seed sign

The two numerical inputs are the mixed product and bad-tile bill in (3)
of `prime-vertex-audit-finite-crops.md`. The sign in the conclusion is not
an input to either test. No adjacency rule on the coloring is needed.
-/

namespace E101.Weld

/-- Write `p,q` for the two good fractions. The product cutoff is the strict
one in the note; a crossing estimate `p*q ≤ δ` suffices if `δ` is below it. -/
structure ScaleTest (c : Coloring) (z : Tile) (n : ℕ) (η γ : ℝ) : Prop where
  bad_le : fraction c z n none ≤ η
  mixed_lt : fraction c z n (some true) * fraction c z n (some false) < γ * ((1 - η) / 2)

/-- On one tested square some good sign is scarce. Indeed if both fractions
exceeded or equalled `γ`, we would have `2pq ≥ γ(p+q) ≥ γ(1-η)`. -/
theorem ScaleTest.minority {c z n η γ} (t : ScaleTest c z n η γ) (hγ : 0 ≤ γ) :
    fraction c z n (some true) < γ ∨ fraction c z n (some false) < γ := by
  by_contra! h
  have hsum : 1 - η ≤ fraction c z n (some true) + fraction c z n (some false) := by
    linarith [t.bad_le, fraction_partition c z n]
  nlinarith only [t.mixed_lt, mul_le_mul_of_nonneg_left hsum hγ,
    mul_le_mul_of_nonneg_left h.2 (fraction_nonneg c z n (some true)),
    mul_le_mul_of_nonneg_right h.1 (fraction_nonneg c z n (some false))]

/-- A sign already occupying at least `γ` must occupy all but `η+γ`. -/
theorem ScaleTest.amplify {c z n η γ} (t : ScaleTest c z n η γ) (hγ : 0 ≤ γ)
    {b : Bool} (hb : γ ≤ fraction c z n (some b)) :
    1 - η - γ ≤ fraction c z n (some b) := by
  rcases t.minority hγ with h | h <;> cases b <;>
    linarith [t.bad_le, fraction_partition c z n]

/-- Testing radius zero, with a nontrivial budget, forces the seed to be good. -/
theorem ScaleTest.good_seed {c z η γ} (t : ScaleTest c z 0 η γ) (hη : η < 1) :
    ∃ b, c z = some b := by
  cases h : c z with
  | none =>
    have hb := t.bad_le
    simp [h] at hb
    linarith
  | some b => exact ⟨b, rfl⟩

/-- The seed supplies `1/9` at radius one. From there each doubling costs at
most a factor of four before the next application of `ScaleTest.amplify`.
In particular, we only need the tests at `1,2,4,…,2^k`. -/
theorem dyadic_amplification {c : Coloring} {z : Tile} {b : Bool} {k : ℕ} {η γ : ℝ}
    (hz : c z = some b) (hγ : 0 ≤ γ) (hstart : 9 * γ ≤ 1) (hstep : 4 * γ ≤ 1 - η - γ)
    (tests : ∀ j ≤ k, ScaleTest c z (2^j) η γ) :
    1 - η - γ ≤ fraction c z (2^k) (some b) := by
  induction k with
  | zero =>
    have hd := fraction_le_dilution c z (some b) (m := 0) (n := 1) (K := 9) (by decide)
      (by simp only [card_square]; decide)
    rw [fraction_zero, if_pos hz] at hd
    apply (tests 0 le_rfl).amplify hγ
    norm_num only [pow_zero, Nat.cast_ofNat] at hd ⊢
    linarith
  | succ k ih =>
    have hp := ih (fun j hj => tests j (hj.trans (Nat.le_succ k)))
    have hd := fraction_le_dilution c z (some b) (m := 2^k) (by omega)
      (card_square_double_le z (2^k))
    apply (tests (k+1) le_rfl).amplify hγ
    rw [pow_succ, Nat.mul_comm _ 2]
    norm_num only [Nat.cast_ofNat] at hd
    linarith

end E101.Weld
