import Submission.Padding
/-! Density amplification for certified coprime large-alias blocks. -/
namespace E1

/-- An integer construction after a specified number of amplification steps. -/
structure OuterBundle (r : ℕ) where
  m : ℕ
  M : ℕ
  hM : 0 < M
  gain : 17^r * M ≤ 16^r * 2^m
  v : Fin m → ℤ
  ub : ∀ i, |v i| ≤ 2 * (M : ℤ)
  detec : ∀ δ : Fin m → ℤ, (∀ i, |δ i| ≤ 1) → (∑ i, δ i * v i) = 0 → (∀ i, δ i = 0)

private theorem sum_abs_outer {m M : ℕ} (f d : Fin m → ℤ)
    (hf : ∀ i, |f i| ≤ 2 * (M : ℤ)) (hd : ∀ i, |d i| ≤ 1) :
    |∑ i, d i * f i| ≤ (2 * (m : ℤ)) * (M : ℤ) := by
  calc |∑ i, d i * f i| ≤ ∑ i, |d i * f i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i : Fin m, 2 * (M : ℤ) := Finset.sum_le_sum fun i _ => by
             rw [abs_mul]; calc
               |d i| * |f i| ≤ 1 * |f i| := mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
               _ ≤ 2 * (M : ℤ) := by simpa using hf i
       _ = _ := by simp; ring

/-- Adding a block multiplies the largest generator by at most its modulus
and gains another factor of 17/16 in the bit-to-modulus ratio. -/
def outerStep {r : ℕ} (A : OuterBundle r) (B : Block (2*A.m+1))
    (hc : Nat.Coprime B.p A.M) : OuterBundle (r+1) where
  m := A.m + B.m
  M := A.M * B.p
  hM := Nat.mul_pos A.hM B.hp
  gain := by
    have h := Nat.mul_le_mul A.gain B.gain
    rw [pow_succ, pow_succ, pow_add]; nlinarith only [h]
  v := Fin.addCases (fun i => (B.p : ℤ) * A.v i) (fun i => (A.M : ℤ) * B.u i)
  ub := Fin.addCases (fun i => by
    simp only [Fin.addCases_left, abs_mul, Nat.abs_cast, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (A.ub i) (show (0 : ℤ) ≤ B.p from by positivity)])
      (fun i => by
    simp only [Fin.addCases_right, abs_mul, Nat.abs_cast, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (B.ub i) (show (0 : ℤ) ≤ A.M from by positivity)])
  detec := by
    intro δ hd hsum
    let dl := fun i : Fin A.m => δ (Fin.castAdd B.m i)
    let dr := fun i : Fin B.m => δ (Fin.natAdd A.m i)
    let X : ℤ := ∑ i, dl i * A.v i
    let Y : ℤ := ∑ i, dr i * B.u i
    have he : (B.p : ℤ)*X + (A.M : ℤ)*Y = 0 := by
      rw [Fin.sum_univ_add] at hsum
      simpa only [X, Y, Finset.mul_sum, Fin.addCases_left, Fin.addCases_right, dl, dr,
        mul_left_comm] using hsum
    have hp : (0 : ℤ) < B.p := by exact_mod_cast B.hp
    have hm : (0 : ℤ) < A.M := by exact_mod_cast A.hM
    have hdv : (B.p : ℤ) ∣ (A.M : ℤ)*Y := ⟨-X, by linarith⟩
    obtain ⟨k, hk⟩ := hc.isCoprime.dvd_of_dvd_mul_left hdv
    have hX : X = -((A.M : ℤ)*k) := by
      rw [hk] at he; apply mul_left_cancel₀ hp.ne'; nlinarith only [he]
    have hbX : |X| ≤ (2 * (A.m : ℤ)) * (A.M : ℤ) := sum_abs_outer _ _ A.ub (fun i => hd _)
    have hk_bound : |k| ≤ 2*(A.m : ℤ) := by
      rw [hX, abs_neg, abs_mul, abs_of_pos hm] at hbX; nlinarith only [hbX, hm]
    have hr := B.large_of_eq dr k (fun i => hd _) (by simpa only [mul_comm] using hk)
    have hr0 : ∀ i, dr i = 0 := hr.resolve_right (by push_cast; omega)
    have hy : Y = 0 := by simp [Y, hr0]
    have hx : X = 0 := by rw [hy, mul_zero, add_zero, mul_eq_zero] at he; exact he.resolve_left hp.ne'
    have hl0 := A.detec dl (fun i => hd _) hx
    exact Fin.addCases hl0 hr0

/-- Abstract amplification theorem, using the existence of a fresh padded block at every scale. -/
theorem outerBundle_exists
    (blocks : ∀ H M : ℕ, 0 < M → ∃ B : Block H, Nat.Coprime B.p M)
    (r : ℕ) : Nonempty (OuterBundle r) := by
  induction r with
  | zero => exact ⟨{m := 0, M := 1, hM := by decide, gain := by decide, v := Fin.elim0,
                    ub := fun i => Fin.elim0 i, detec := fun _ _ _ i => Fin.elim0 i}⟩
  | succ r ih =>
    obtain ⟨A⟩ := ih
    obtain ⟨B, hB⟩ := blocks (2*A.m+1) A.M A.hM
    exact ⟨outerStep A B hB⟩

/-- An arbitrarily small constant in front of 2^m, in the indexed ternary form. -/
theorem outer_small_of_blocks
    (blocks : ∀ H M : ℕ, 0 < M → ∃ B : Block H, Nat.Coprime B.p M)
    (c : ℝ) (hc : 0 < c) :
    ∃ (m N : ℕ) (v : Fin m → ℤ), 0 < N ∧ (N : ℝ) ≤ c * 2^m ∧
       (∀ i, |v i| ≤ (N : ℤ)) ∧
       (∀ δ : Fin m → ℤ, (∀ i, |δ i| ≤ 1) → (∑ i, δ i * v i) = 0 → ∀ i, δ i = 0) := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 / c) (show (1 : ℝ)<17/16 from by norm_num)
  obtain ⟨A⟩ := outerBundle_exists blocks r
  refine ⟨A.m, 2*A.M, A.v, by positivity [A.hM], ?_, ?_, A.detec⟩
  · have hgain : (17:ℝ)^r * A.M ≤ (16:ℝ)^r * 2^A.m := by exact_mod_cast A.gain
    rw [div_pow, div_lt_div_iff₀ hc (by positivity)] at hr
    have hpos : 0 < (A.M : ℝ) := by exact_mod_cast A.hM
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hgain hc.le,
      mul_lt_mul_of_pos_right hr hpos, (show (0:ℝ)<16^r from by positivity)]
  · intro i; simpa using A.ub i

end E1
#print axioms E1.outer_small_of_blocks
