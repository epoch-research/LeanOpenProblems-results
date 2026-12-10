import Submission.TreeMod
import Submission.TreeJump
import Submission.TreeWeights
import Submission.TreePad

/-! # Sum-distinct sets with arbitrarily small normalized maximum

Write `B = 2^m` for the number of words at height `h` and `q` for their
step size. Starting with one weight `1`, `B = 2`, `q = 1`, put a new root
above two copies of the old tree. The root weight is `q' = q * (2*B-q)`;
the left and right copies of the old weights are multiplied by `2*(B-q)`
and `2*B`, respectively. The new number of words is `B' = 2*B²`.

The raw subset sum `F` distinguishes words modulo `B`. From any word there
is a move which adds `q` to `F` modulo `B`: it either adds `q` and adds one
to the bit count `H`, or adds `q-B`. If `F(y)-F(x) = t*q` with `t ≥ 0`,
then `t` such moves starting at `x` end at `y` by modular injectivity. All
must take the full step, so `F(y)-F(x) = q*(H(y)-H(x))`.

Now set `R = 2^k`, add `(R-1)*q` to every raw weight, and adjoin the binary
places `q*2^j` for `0 ≤ j < k`. Any equal sums have equal raw residue modulo
`q`. By the identity above, their main (tree) parts differ by `R*q*ΔH`.
The binary parts differ by less than `R*q` in absolute value. Thus both
parts agree, recovering the packet, the count and the raw sum, hence all bits.

At height `h` the recursion gives `(h+4) * q ≤ 2 * B`. The padded weights
are at most `R*q+B`, with `R*B` distinct subset sums.
-/

namespace Erdos1Code

/-- One step of the recursion increases `B / Q` by at least `1/2`. -/
theorem step_bound (h : ℕ) : ((h : ℤ) + 4) * Q h ≤ 2 * B h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0 ≤ 2 * B h - Q h := by linarith [B_pos h, Q_lt_B h]
    simp only [Q, B, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hp, sq_nonneg (Q h)]

/-- For every integer factor `d` there is a nonempty interval `[1,N]` with
    a sum-distinct set in it and with `d * N ≤ 2 ^ A.card`. -/
theorem small_family (d : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      (d : ℤ) * (N : ℤ) ≤ (2 : ℤ) ^ A.card := by
  let h := 4 * d
  let k := 2 * d
  obtain ⟨w, E, hw, he, hr, hc⟩ := tree_realize h
  obtain ⟨N, A, hN, hn, hbound, hsub, hinj⟩ :=
    padded_family h k w E hw he hr hc (raw_inj h) (raw_fiber h (raw_inj h))
  refine ⟨N, A, hN, hsub, hinj, ?_⟩
  have hstep := step_bound h
  have hh : (h : ℤ) = 4 * (d : ℤ) := by simp [h]
  rw [hh] at hstep
  have hq : (2 * (d : ℤ)) * Q h ≤ B h := by nlinarith [Q_pos h]
  have hk : 2 * (d : ℤ) ≤ (2 : ℤ) ^ k := by
    have : k < (2 : ℕ) ^ k := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hR : 0 ≤ (2 : ℤ) ^ k := by positivity
  have hB := (B_pos h).le
  rw [hn, pow_add, ← B_pow]
  calc
    (d : ℤ) * (N : ℤ) ≤ (d : ℤ) * ((2 : ℤ) ^ k * Q h + B h) :=
      mul_le_mul_of_nonneg_left hbound (Int.natCast_nonneg _)
    _ ≤ B h * (2 : ℤ) ^ k := by
      nlinarith [mul_le_mul_of_nonneg_left hq hR, mul_le_mul_of_nonneg_right hk hB]

end Erdos1Code
