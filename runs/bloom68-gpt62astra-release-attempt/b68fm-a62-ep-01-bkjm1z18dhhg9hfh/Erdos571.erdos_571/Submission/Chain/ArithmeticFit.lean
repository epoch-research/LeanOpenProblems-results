import Submission.Chain.ArithmeticCounts

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The world-level strip predicate for the explicit chains -/
namespace SC.Arithmetic
open Filter

/-- A gain at slope `p/q` pays for every positive denominator with smaller
or equal slope. This works at *equality* and does not assume a polynomial
margin in the definition of `World.Above`. -/
theorem above_of_cross {W : World} {p q a b : ℕ} (gain : W.Above p q)
    (hb : 0 < b) (cross : a*q ≤ p*b) : W.Above a b := by
  intro C
  filter_upwards [gain (C^q), W.npos] with i h hn
  by_contra! bad
  have cmp : (C * W.n i^a)^q ≤ ((C^q) * W.n i^p)^b := by
    simp only [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (by simpa only [pow_mul] using (Nat.le_self_pow hb.ne' (C^q)))
      (Nat.pow_le_pow_right hn cross)
  have strict := Nat.pow_lt_pow_left h hb.ne'
  have weak := (Nat.pow_le_pow_left bad q).trans cmp
  rw [← pow_mul, Nat.mul_comm b q, pow_mul] at weak
  exact (not_lt_of_ge weak) strict

/-- For this chain the whole-interval condition is equivalent to the full
`StripFit` on *all* nonempty intervals. -/
theorem stripFit_iff_above (W : World) (k : ℕ) {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    StripFit W k (multiplicity u v) 0 u ↔ W.Above v (k*v+u) := by
  constructor
  · intro fit
    simpa only [total_edges hu huv, total_cuts hu huv, Nat.add_sub_cancel] using
      fit 0 u ⟨le_rfl, hu, le_rfl⟩
  · intro gain l h w
    have cross := interval_cross hu huv k w
    rw [total_edges hu huv, total_cuts hu huv, Nat.add_sub_cancel] at cross
    exact above_of_cross gain (Nat.add_pos_right _ w.2.1) cross

end SC.Arithmetic
