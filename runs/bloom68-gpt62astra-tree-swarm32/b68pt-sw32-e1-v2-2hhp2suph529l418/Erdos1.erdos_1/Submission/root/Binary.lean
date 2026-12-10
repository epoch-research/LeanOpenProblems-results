import Submission.Model

/-! # Signed-binary decoding

If a signed binary word with digits in `{-1,0,1}` sums to a multiple of
`2^t+1`, it is the zero word or it realizes a single carry involving its top bit.
-/

namespace DistinctSum

private theorem bin_bounds {n : ℕ} (x : Fin n → ℤ) (hx : ∀ j, Ternary (x j)) :
    |(∑ j, x j * (2 : ℤ) ^ (j : ℕ))| ≤ (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j => x j.castSucc) (fun j => hx j.castSucc)
    have hlast : |x (Fin.last n) * (2 : ℤ) ^ n| ≤ 2 ^ n := by
      rcases hx (Fin.last n) with hm | hz | hp <;> simp [*, abs_of_nonneg, pow_nonneg]
    simp only [Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, pow_succ]
    exact (abs_add_le _ _).trans (by omega)

private theorem bin_zero {n : ℕ} (x : Fin n → ℤ) (hx : ∀ j, Ternary (x j))
    (h : (∑ j, x j * (2 : ℤ) ^ (j : ℕ)) = 0) : ∀ j, x j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    have hbound := bin_bounds (fun (j : Fin n) => x j.castSucc) (fun j => hx j.castSucc)
    simp only [Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc] at h
    have hl : x (Fin.last n) = 0 := by
      rcases hx (Fin.last n) with hm | hz | hp
      · simp only [hm, neg_one_mul] at h; have := (abs_le.mp hbound).2; omega
      · exact hz
      · simp only [hp, one_mul] at h; have := (abs_le.mp hbound).1; omega
    simp only [hl, zero_mul, add_zero] at h
    exact Fin.lastCases hl (ih (fun j => x j.castSucc) (fun j => hx j.castSucc) h)

private lemma bin_unit {n : ℕ} (x : Fin n → ℤ) (hx : ∀ j, Ternary (x j))
    (h : (∑ j, x j * (2 : ℤ) ^ (j : ℕ)) = 1) :
    ∃ l : Fin n, ∀ j : Fin n, x j = (if j < l then -1 else if j = l then 1 else 0) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    let y (j : Fin n) := x j.succ
    have hy : ∀ j, Ternary (y j) := fun j ↦ hx j.succ
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at h
    change x 0 + (∑ j, y j * (2 : ℤ) ^ (j : ℕ)) * 2 = 1 at h
    rcases hx 0 with h0 | h0 | h0
    · obtain ⟨l, hl⟩ := ih y hy (by omega)
      refine ⟨l.succ, Fin.cases ?_ (fun j ↦ ?_)⟩
      · simpa using h0
      · simpa [y] using hl j
    · omega
    · have hz := bin_zero y hy (by omega)
      refine ⟨0, Fin.cases ?_ (fun j ↦ ?_)⟩
      · simpa using h0
      · simpa [y] using hz j

private lemma bin_signed_unit {n : ℕ} (x : Fin n → ℤ) (hx : ∀ j, Ternary (x j))
    {s : ℤ} (hs : s = 1 ∨ s = -1) (h : (∑ j, x j * (2:ℤ)^(j:ℕ)) = s) :
    ∃ l : Fin n, ∀ j : Fin n, x j = (if j < l then -s else if j = l then s else 0) := by
  rcases hs with rfl | rfl
  · exact bin_unit x hx h
  · have hx' : ∀ j, Ternary (-x j) := by
      intro j
      rcases hx j with h | h | h <;> simp [Ternary, h]
    have h' : (∑ j, (-x j) * (2:ℤ)^(j:ℕ)) = 1 := by
      simp only [neg_mul, Finset.sum_neg_distrib, h, neg_neg]
    obtain ⟨l, hl⟩ := bin_unit (fun j => -x j) hx' h'
    refine ⟨l, fun j => ?_⟩
    have hj := congrArg Neg.neg (hl j)
    by_cases h₁ : j < l <;> by_cases h₂ : j = l <;> simpa [h₁, h₂] using hj

private theorem bin_numer {t : ℕ} {u v : ℤ}
    (hu : |u| ≤ (2 : ℤ)^t - 1) (hv : Ternary v)
    (hd : (modulus t : ℤ) ∣ u + v * (2 : ℤ)^t) :
    (u = 0 ∧ v = 0) ∨ ((v = 1 ∨ v = -1) ∧ u = v) := by
  have hk : (0 : ℤ) < 2^t := pow_pos (by norm_num) _
  rcases abs_le.mp hu with ⟨hl, hr⟩
  have hq : (modulus t : ℤ) = (2 : ℤ)^t + 1 := by simp [modulus]
  rcases hd with ⟨m, hm⟩
  rw [hq] at hm
  have hmp : -1 ≤ m ∧ m ≤ 1 := by
    rcases hv with hv | hv | hv <;> subst v <;> constructor <;> by_contra! h
    all_goals first | nlinarith [mul_nonneg (show (0 : ℤ) ≤ -2 - m by omega) hk.le] | nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 2 by omega) hk.le]
  have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hv with hv | hv | hv <;> subst v <;> rcases hm' with h | h | h <;>
    subst m <;> simp only [neg_mul, one_mul, zero_mul, mul_neg, mul_one, mul_zero, add_zero] at hm <;> omega

theorem binary_classify {t : ℕ} (x : Fin (t+1) → ℤ) (hx : ∀ j, Ternary (x j))
    (hd : (modulus t : ℤ) ∣ (∑ j, x j * (2:ℤ)^(j:ℕ))) :
    (∀ j, x j = 0) ∨ ∃ (s : ℤ) (l : Fin t), (s = 1 ∨ s = -1) ∧
      x (Fin.last t) = s ∧ ∀ j : Fin t, x j.castSucc = (if j < l then -s else if j = l then s else 0) := by
  let y (j : Fin t) := x j.castSucc
  have hy : ∀ j, Ternary (y j) := fun j ↦ hx j.castSucc
  rw [Fin.sum_univ_castSucc] at hd
  simp only [Fin.val_castSucc, Fin.val_last] at hd
  rcases bin_numer (bin_bounds y hy) (hx (Fin.last t)) hd with h0 | h1
  · left
    exact Fin.lastCases h0.2 (bin_zero y hy h0.1)
  · rcases bin_signed_unit y hy h1.1 h1.2 with ⟨l, hl⟩
    exact Or.inr ⟨_, l, h1.1, rfl, hl⟩

end DistinctSum
