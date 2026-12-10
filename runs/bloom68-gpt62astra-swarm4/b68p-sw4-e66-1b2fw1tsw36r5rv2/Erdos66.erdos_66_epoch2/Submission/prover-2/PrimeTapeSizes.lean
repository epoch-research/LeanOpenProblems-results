import Submission.PrimeColorAPI

/-!
# Choosing tape sizes over the naturals

We round the integer `(e * d)`-th root of `p` down to a multiple `B₀ * T`.
The next multiple controls the radix, while `(B₀ * T)^(e*d) ≤ p` gives
the kernel and palette bounds. The scale `B₀` is independent of `p`.
-/

namespace PrimeColor

private theorem exists_root_interval {n B₀ p : ℕ} (hn : n ≠ 0) (hB : 0 < B₀)
    (hp : B₀ ^ n ≤ p) :
    ∃ T : ℕ, 0 < T ∧ (B₀ * T) ^ n ≤ p ∧ p < (B₀ * (T + 1)) ^ n := by
  let R := Nat.nthRoot n p
  refine ⟨R / B₀, Nat.div_pos ((Nat.le_nthRoot_iff hn).2 hp) hB, ?_, ?_⟩
  · exact (Nat.le_nthRoot_iff hn).1 (Nat.mul_div_le R B₀)
  · exact (Nat.nthRoot_lt_iff hn).1 (Nat.lt_mul_div_succ R hB)

/-- After extracting the common factor `R = (B₀*T)^(e-1) * T` from the
height estimate, only a constant needs to be dominated by `B₀`. -/
private theorem kernel_lt_scale_pow {M T B₀ A e d K C : ℕ}
    (he : 0 < e) (hd : 0 < d) (hT : 0 < T) (hB : 0 < B₀)
    (hM : M ≤ A * (B₀ * T)) (hcost : C * (e * A ^ (e - 1) * K) ^ d < B₀) :
    C * (e * M ^ (e - 1) * K * T) ^ d < (B₀ * T) ^ (e * d) := by
  let X := B₀ * T
  let R := X ^ (e - 1) * T
  have hR : 0 < R := by dsimp only [R, X]; positivity
  have hm : e * M ^ (e - 1) * K * T ≤ (e * A ^ (e - 1) * K) * R := by
    calc
      _ ≤ e * (A * X) ^ (e - 1) * K * T := by gcongr
      _ = _ := by dsimp only [R]; rw [mul_pow]; ac_rfl
  have hfac : B₀ * R = X ^ e := calc
    B₀ * R = X ^ (e - 1) * X := by dsimp only [R, X]; ac_rfl
    _ = X ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
  calc
    C * (e * M ^ (e - 1) * K * T) ^ d ≤ C * ((e * A ^ (e - 1) * K) * R) ^ d := by gcongr
    _ = (C * (e * A ^ (e - 1) * K) ^ d) * R ^ d := by rw [mul_pow]; ac_rfl
    _ < B₀ ^ d * R ^ d := Nat.mul_lt_mul_of_pos_right (hcost.trans_le (Nat.le_pow hd))
      (pow_pos hR _)
    _ = (B₀ * R) ^ d := (mul_pow ..).symm
    _ = (B₀ * T) ^ (e * d) := by rw [hfac, pow_mul]

/-- The bucket factor is constant; the growing part is `(X^(2*d))^e`,
which is exactly `(X^(e*d))^2`. -/
private theorem tape_palette_le {M T X H A q p e d : ℕ}
    (hbucket : M / T ≤ H) (hq : q ≤ A * X) (hp : X ^ (e * d) ≤ p) :
    ((2 * (M / T + 1)) ^ (d * e) * q ^ (2 * d)) ^ e ≤
      ((2 * (H + 1)) ^ (d * e) * A ^ (2 * d)) ^ e * p ^ 2 := by
  have hx : (X ^ (2 * d)) ^ e ≤ p ^ 2 := calc
    (X ^ (2 * d)) ^ e = (X ^ (e * d)) ^ 2 := by simp only [← pow_mul]; ac_rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  calc
    _ ≤ ((2 * (H + 1)) ^ (d * e) * (A * X) ^ (2 * d)) ^ e := by gcongr
    _ = ((2 * (H + 1)) ^ (d * e) * A ^ (2 * d)) ^ e * (X ^ (2 * d)) ^ e := by
      simp only [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hx

/-- For fixed positive dimension `d` and digit length `e`, tape parameters
exist for all sufficiently large natural moduli `p`. The `e`-th power of the
full palette (bucket and `d` entries from a field of size `q²`) is `O(p²)` with
a single natural constant `L`. No primality assumption on `p` is used. -/
theorem exists_tape_sizes {d e : ℕ} (hd : 0 < d) (he : 0 < e) (K C S Q : ℕ) :
    ∃ L : ℕ, ∀ᶠ p : ℕ in Filter.atTop, ∃ q M T W : ℕ,
      Sizes p q M T W e d K C S Q ∧
        ((2 * (M / T + 1)) ^ (d * e) * q ^ (2 * d)) ^ e ≤ L * p ^ 2 := by
  let A := 2 * S + 2
  let U := 2 * A
  let cost := C * (e * U ^ (e - 1) * K) ^ d
  let B₀ := cost + K + Q + 1
  have hB : 0 < B₀ := Nat.succ_pos _
  have hcost : cost < B₀ := by dsimp only [B₀]; omega
  have hKB : K < B₀ := by dsimp only [B₀]; omega
  refine ⟨((2 * (U * B₀ + 1)) ^ (d * e) * (2 * U) ^ (2 * d)) ^ e,
    Filter.eventually_atTop.2 ⟨B₀ ^ (e * d), ?_⟩⟩
  intro p hp
  obtain ⟨T, hT, hlo, hhi⟩ := exists_root_interval (Nat.mul_pos he hd).ne' hB hp
  let X := B₀ * T
  let Y := B₀ * (T + 1)
  let M := A * Y
  have hY : 0 < Y := Nat.mul_pos hB (Nat.succ_pos T)
  have hA : 1 < A := by dsimp only [A]; omega
  have hMbig : 1 < M := hA.trans_le (Nat.le_mul_of_pos_right A hY)
  have hYM : Y ≤ M := Nat.le_mul_of_pos_left Y (by omega : 0 < A)
  have hQM : Q ≤ M := calc
    Q ≤ B₀ := by dsimp only [B₀]; omega
    _ ≤ Y := Nat.le_mul_of_pos_right B₀ (Nat.succ_pos T)
    _ ≤ M := hYM
  have hMX : M ≤ U * X := calc
    M ≤ A * (B₀ * (2 * T)) := Nat.mul_le_mul_left A (Nat.mul_le_mul_left B₀ (by omega))
    _ = U * X := by dsimp only [U, X]; ac_rfl
  obtain ⟨q, hprime, hMq, hq⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  refine ⟨q, M, T, Y ^ e, {
    Mbig := hMbig
    Tpos := hT
    admissible := ?_
    fits := ?_
    noCarry := (Nat.mul_lt_mul_of_pos_right hKB hT).trans_le
      ((Nat.mul_le_mul_left B₀ (Nat.le_succ T)).trans hYM)
    noKernel := (kernel_lt_scale_pow he hd hT hB hMX hcost).trans_le hlo
    qlarge := by rwa [max_eq_right hQM]
    qp := hprime }, ?_⟩
  · calc
      p < (Y ^ e) ^ d := by rwa [← pow_mul]
      _ ≤ (Y ^ e + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
  · change 2 * S * Y ^ e < (A * Y) ^ e
    rw [mul_pow A Y]
    have hSA : 2 * S < A := by dsimp only [A]; omega
    exact Nat.mul_lt_mul_of_pos_right (hSA.trans_le (Nat.le_pow he)) (pow_pos hY _)
  · apply tape_palette_le (X := X) _ _ hlo
    · apply Nat.div_le_of_le_mul
      calc
        M ≤ U * X := hMX
        _ = T * (U * B₀) := by dsimp only [X]; ac_rfl
    · calc
        q ≤ 2 * M := hq
        _ ≤ 2 * (U * X) := Nat.mul_le_mul_left 2 hMX
        _ = (2 * U) * X := (Nat.mul_assoc ..).symm

end PrimeColor
