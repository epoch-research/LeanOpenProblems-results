import FormalConjecturesUtil

/-! # A two-scale inverse estimate for rotations modulo one -/

namespace Erdos138.Rotation

/-- A stride of cost at most `k` moves a distance between `1/Q` and `2/Q` from an integer. -/
def BigStep (Q A k : ℕ) (θ : ℝ) : Prop :=
  ∃ (u : ℕ), 0 < u ∧ u * A ≤ k ∧ ∃ z : ℤ,
    1 ≤ (Q : ℝ) * |u * θ - z| ∧ (Q : ℝ) * |u * θ - z| ≤ 2

private theorem boost {Q A k h : ℕ} {θ : ℝ} {z : ℤ}
    (hA : 0 < A) (hh : 0 < h) (hs : (Q : ℝ) * |h * θ - z| ≤ 1)
    (hv : (2 : ℝ) * h * A ≤ k * ((Q : ℝ) * |h * θ - z|)) : BigStep Q A k θ := by
  let e : ℝ := (Q : ℝ) * |h * θ - z|
  have he : 0 < e := by
    by_contra! hneg
    have hbad : (k : ℝ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    have hpos : 0 < (2 : ℝ) * h * A := by positivity
    linarith [show (2 : ℝ)*h*A ≤ k*e from hv]
  let j : ℕ := ⌈1/e⌉₊
  have hjpos : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hjlo : 1 ≤ (j : ℝ) * e := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hjhi : (j : ℝ) * e ≤ 2 := by
    have ha : (j : ℝ) < 1/e+1 := Nat.ceil_lt_add_one (by positivity)
    have hb := mul_lt_mul_of_pos_right ha he
    rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at hb
    linarith [show e ≤ 1 from hs]
  refine ⟨j*h, Nat.mul_pos hjpos hh, ?_, (j : ℤ)*z, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    apply (le_of_mul_le_mul_right _ he)
    calc (j : ℝ) * h * A * e = (j * e) * (h * A) := by ring
      _ ≤ 2 * (h * A) := mul_le_mul_of_nonneg_right hjhi (by positivity)
      _ ≤ k * e := by rw [← mul_assoc]; exact hv
  · push_cast
    rw [show (j:ℝ)*h*θ - j*z = j*(h*θ-z) by ring, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j)]
    have hrew : (Q:ℝ) * (j*|h*θ-z|) = j*e := by dsimp [e]; ring
    simpa only [hrew] using And.intro hjlo hjhi

/-- The two tests force the rescaled frequency close enough to an integer. -/
theorem two_scale {Q A k : ℕ} (hQ : 0 < Q) (hA : 0 < A)
    (hk : 2 * A * Q.factorial ≤ k) (θ : ℝ)
    (h1 : ¬ BigStep Q A k θ) (h2 : ¬ BigStep Q A k ((Q.factorial : ℝ)*θ)) :
    ∃ z : ℤ, (k : ℝ) * Q * |(Q.factorial : ℝ) * θ - z| < 2*A := by
  obtain ⟨h, hh, hle, hdir⟩ := Real.exists_nat_abs_mul_sub_round_le θ hQ
  let z : ℤ := round ((h:ℝ)*θ)
  have hs : (Q : ℝ) * |(h : ℝ) * θ-z| ≤ 1 := by
    have hdir' := (le_div_iff₀ (by positivity : 0 < (Q:ℝ)+1)).mp hdir
    dsimp [z]
    nlinarith [abs_nonneg ((h:ℝ)*θ-round ((h:ℝ)*θ))]
  have hsmall : (k : ℝ) * (Q*|(h : ℝ)*θ-z|) < 2*h*A := by
    by_contra! hc
    exact h1 (boost hA hh hs hc)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hh hle
  let w : ℤ := (m : ℤ)*z
  have haw : |(Q.factorial : ℝ)*θ-w| = (m:ℝ) * |(h:ℝ)*θ-z| := by
    rw [hm]
    push_cast
    dsimp [w]; push_cast
    rw [show (h:ℝ)*m*θ - m*z = m*(h*θ-z) by ring, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
  have hmpos : 0 < m := by
    by_contra! hn
    simp [show m=0 by omega] at hm
    exact (Nat.factorial_ne_zero Q) hm
  have hsec : (k:ℝ) * ((Q:ℝ) * |(Q.factorial:ℝ)*θ-w|) < 2 * A * Q.factorial := by
    rw [haw, hm]; push_cast
    calc (k:ℝ) * (Q*(m * |(h:ℝ)*θ-z|)) = (k * (Q * |(h:ℝ)*θ-z|)) * m := by ring
      _ < (2*h*A :ℝ)*m := mul_lt_mul_of_pos_right hsmall (by exact_mod_cast hmpos)
      _ = _ := by ring
  have hsec' : (Q:ℝ) * |(Q.factorial:ℝ)*θ-w| ≤ 1 := by
    have hk' : (2:ℝ)*A*Q.factorial ≤ k := by exact_mod_cast hk
    by_contra! hc
    have hkpos : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk'
    nlinarith [mul_lt_mul_of_pos_left hc hkpos]
  refine ⟨w, ?_⟩
  by_contra! hn
  apply h2
  apply boost (h:=1) (z:=w) hA (by decide)
  · simpa only [Nat.cast_one, one_mul] using hsec'
  · simpa only [Nat.cast_one, mul_one, one_mul, mul_assoc] using hn

end Erdos138.Rotation
