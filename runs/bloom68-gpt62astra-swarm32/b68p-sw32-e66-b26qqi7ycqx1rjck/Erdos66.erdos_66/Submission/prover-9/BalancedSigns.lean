import FormalConjecturesUtil

/-!
# Signs with small diagonal convolution

For the two ways of appending a sign to a vector of length `t`, the average
increase in the sum of squared diagonal coefficients is exactly `4 * t + 1`.
Taking the better extension at each step yields a deterministic sign vector
with energy at most `2 * t ^ 2 - t`. Cauchy–Schwarz then bounds the sum of
absolute coefficients, using the fact that at most `2 * t - 1` diagonals occur.
-/

namespace BalancedSigns

open Finset

/-- The `h`-th coefficient of the square of the polynomial with coefficients `σ`.
The sum counts **ordered** pairs, and addition of indices is in `ℕ`, not `Fin t`. -/
def diagonal {t : ℕ} (σ : Fin t → ℤ) (h : ℕ) : ℤ :=
  ∑ i : Fin t, ∑ j : Fin t, if (i : ℕ) + (j : ℕ) = h then σ i * σ j else 0

/-- Sum of squares of the diagonal coefficients. All nonzero terms occur in this range. -/
def energy {t : ℕ} (σ : Fin t → ℤ) : ℤ :=
  ∑ h ∈ range (2 * t), diagonal σ h ^ 2

theorem diagonal_eq_zero {t h : ℕ} (σ : Fin t → ℤ) (hh : 2 * t ≤ h + 1) :
    diagonal σ h = 0 := by
  have hn (i j : Fin t) : (i : ℕ) + (j : ℕ) ≠ h := by
    have := i.isLt
    have := j.isLt
    omega
  simp [diagonal, hn]

private abbrev extend {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) : Fin (t + 1) → ℤ :=
  Fin.snoc σ a

private theorem diagonal_extend {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) (h : ℕ) :
    diagonal (extend σ a) h = diagonal σ h +
      2 * (∑ i : Fin t, if (i : ℕ) + t = h then σ i * a else 0) +
      (if t + t = h then a ^ 2 else 0) := by
  simp only [diagonal, extend, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib, add_comm t, mul_comm a, sq]
  ring

private theorem diagonal_extend_low {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) (h : Fin t) :
    diagonal (extend σ a) h = diagonal σ h := by
  have hn (i : Fin t) : (i : ℕ) + t ≠ h := by have := h.isLt; omega
  rw [diagonal_extend]
  simp [hn, show t + t ≠ (h : ℕ) by have := h.isLt; omega]

private theorem diagonal_extend_mid {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) (i : Fin t) :
    diagonal (extend σ a) (t + i) = diagonal σ (t + i) + 2 * (σ i * a) := by
  have he (j : Fin t) : ((j : ℕ) + t = t + i) ↔ j = i := by
    rw [add_comm t (i : ℕ), Nat.add_right_cancel_iff, Fin.val_inj]
  rw [diagonal_extend]
  simp [he, show t ≠ (i : ℕ) from (Nat.ne_of_lt i.isLt).symm]

private theorem diagonal_extend_end {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) :
    diagonal (extend σ a) (2 * t) = a ^ 2 := by
  have hn (i : Fin t) : (i : ℕ) + t ≠ 2 * t := by have := i.isLt; omega
  rw [diagonal_extend, diagonal_eq_zero σ (by omega)]
  simp [hn, show t + t = 2 * t by omega]

private theorem sum_blocks (f : ℕ → ℤ) (t : ℕ) :
    ∑ h ∈ range (2 * t), f h = (∑ i : Fin t, f i) + ∑ i : Fin t, f (t + i) := by
  rw [two_mul, sum_range_add, Fin.sum_univ_eq_sum_range f,
    Fin.sum_univ_eq_sum_range (fun h ↦ f (t + h))]

private theorem energy_extend {t : ℕ} (σ : Fin t → ℤ) (a : ℤ) :
    energy (extend σ a) = (∑ i : Fin t, diagonal σ i ^ 2) +
      (∑ i : Fin t, (diagonal σ (t + i) + 2 * (σ i * a)) ^ 2) + (a ^ 2) ^ 2 := by
  rw [energy, show 2 * (t + 1) = 2 * t + 1 + 1 by omega, sum_range_succ,
    sum_range_succ, sum_blocks]
  simp only [diagonal_extend_low, diagonal_extend_mid, diagonal_extend_end,
    diagonal_eq_zero (extend σ a) (show 2 * (t + 1) ≤ (2 * t + 1) + 1 by omega),
    zero_pow (by decide : 2 ≠ 0), add_zero]

/-- Twice the mean energy of the two possible sign extensions. No assumption on the
old coefficients is necessary for this identity. -/
theorem energy_snoc_pair {t : ℕ} (σ : Fin t → ℤ) :
    energy (Fin.snoc σ (1 : ℤ)) + energy (Fin.snoc σ (-1 : ℤ)) =
      2 * energy σ + 8 * (∑ i, σ i ^ 2) + 2 := by
  have hp (i : Fin t) :
      (diagonal σ (t + i) + 2 * (σ i * 1)) ^ 2 +
        (diagonal σ (t + i) + 2 * (σ i * (-1))) ^ 2 =
      2 * diagonal σ (t + i) ^ 2 + 8 * σ i ^ 2 := by ring
  have hs := congrArg (fun f : Fin t → ℤ ↦ ∑ i, f i) (funext hp)
  simp only [sum_add_distrib, ← mul_sum] at hs
  rw [energy_extend, energy_extend, energy, sum_blocks]
  linarith

private def nextSign {t : ℕ} (σ : Fin t → ℤ) : ℤ :=
  if energy (extend σ 1) ≤ energy (extend σ (-1)) then 1 else -1

-- Store the prefix once: comparing the two energies reads its entries many times.
private def signData : (t : ℕ) → Vector ℤ t
  | 0 => #v[]
  | t + 1 => let v := signData t; v.push (nextSign v.get)

/-- Explicit, compatible sign vectors: append whichever sign gives smaller energy,
breaking ties in favor of `+1`. -/
def signs (t : ℕ) : Fin t → ℤ := (signData t).get

private theorem signs_succ (t : ℕ) : signs (t + 1) = extend (signs t) (nextSign (signs t)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [signs, signData, extend, Vector.get_eq_getElem]

@[simp] theorem signs_castSucc {t : ℕ} (i : Fin t) :
    signs (t + 1) i.castSucc = signs t i := by simp [signs_succ, extend]

theorem signs_apply (t : ℕ) (i : Fin t) : signs t i = 1 ∨ signs t i = -1 := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [signs_succ, extend, Fin.snoc_last, nextSign]
      split <;> simp
    · simpa only [signs_castSucc] using ih j

private theorem energy_step {t : ℕ} (σ : Fin t → ℤ) :
    2 * energy (extend σ (nextSign σ)) ≤ 2 * energy σ + 8 * (∑ i, σ i ^ 2) + 2 := by
  rw [← energy_snoc_pair]
  simp only [nextSign, extend]
  split <;> omega

/-- The greedy vector has diagonal energy no greater than the random-sign mean. -/
theorem energy_signs_le (t : ℕ) : energy (signs t) ≤ 2 * (t : ℤ) ^ 2 - t := by
  induction t with
  | zero => simp [energy]
  | succ t ih =>
    have hs (i : Fin t) : signs t i ^ 2 = 1 := by
      rcases signs_apply t i with h | h <;> rw [h] <;> norm_num
    have hstep : 2 * energy (signs (t + 1)) ≤ 2 * energy (signs t) + 8 * (t : ℤ) + 2 := by
      simpa only [signs_succ, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        using energy_step (signs t)
    push_cast
    linarith

/-- Cauchy–Schwarz on the `2 * t - 1` possible diagonals. The sum on the left
is inclusive of `2 * t`; the two final terms are zero. -/
theorem sum_abs_sq_le_energy {t : ℕ} (σ : Fin t → ℤ) (ht : 0 < t) :
    (∑ h ∈ range (2 * t + 1), |diagonal σ h|) ^ 2 ≤ (2 * (t : ℤ) - 1) * energy σ := by
  let n := 2 * t - 1
  have hn : 2 * t = n + 1 := by dsimp [n]; omega
  have hcast : (n : ℤ) = 2 * (t : ℤ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hz := diagonal_eq_zero (h := 2 * t) σ (by omega)
  have hnz := diagonal_eq_zero (h := n) σ (by omega)
  have habs : ∑ h ∈ range (2 * t + 1), |diagonal σ h| = ∑ h ∈ range n, |diagonal σ h| := by
    rw [sum_range_succ, hz, hn, sum_range_succ, hnz]
    simp
  have he : energy σ = ∑ h ∈ range n, diagonal σ h ^ 2 := by
    rw [energy, hn, sum_range_succ, hnz]
    simp
  rw [habs, he, ← hcast]
  simpa only [card_range, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := range n) (f := fun h ↦ |diagonal σ h|))

/-- Strong squared error bound for the explicit vectors, valid even for `t = 0`. -/
theorem signs_sum_abs_sq_le (t : ℕ) :
    (∑ h ∈ range (2 * t + 1), |diagonal (signs t) h|) ^ 2 ≤
      (t : ℤ) * (2 * (t : ℤ) - 1) ^ 2 := by
  by_cases ht : 0 < t
  · calc
      _ ≤ (2 * (t : ℤ) - 1) * energy (signs t) := sum_abs_sq_le_energy _ ht
      _ ≤ (2 * (t : ℤ) - 1) * (2 * (t : ℤ) ^ 2 - t) :=
        mul_le_mul_of_nonneg_left (energy_signs_le t) (by omega)
      _ = _ := by ring
  · obtain rfl : t = 0 := by omega
    simp [diagonal]

/-- The unsquared real bound: the total absolute error is at most `(2t - 1)√t`. -/
theorem signs_sum_abs_le (t : ℕ) :
    (∑ h ∈ range (2 * t + 1), |(diagonal (signs t) h : ℝ)|) ≤
      (2 * (t : ℝ) - 1) * Real.sqrt t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [diagonal]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast Nat.succ_le_of_lt ht
  apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t), mul_comm _ (t : ℝ)]
  exact_mod_cast signs_sum_abs_sq_le t

/-- For every length there is a sign vector with total absolute diagonal error
at most `2 * t ^ (3 / 2)`, in a formulation entirely over the integers. -/
theorem exists_signs (t : ℕ) :
    ∃ σ : Fin t → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∑ h ∈ range (2 * t + 1), |diagonal σ h|) ^ 2 ≤ 4 * (t : ℤ) ^ 3 := by
  refine ⟨signs t, signs_apply t, (signs_sum_abs_sq_le t).trans ?_⟩
  cases t with
  | zero => norm_num
  | succ t => push_cast; nlinarith [sq_nonneg (t : ℤ)]

end BalancedSigns
