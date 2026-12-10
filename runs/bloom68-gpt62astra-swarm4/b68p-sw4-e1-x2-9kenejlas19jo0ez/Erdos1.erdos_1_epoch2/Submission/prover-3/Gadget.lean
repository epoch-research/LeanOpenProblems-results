import FormalConjecturesUtil

/-! # Almost two-to-one binary blocks

For even `d`, the modulus is `q = 2^d + 1`, and there are `d+1` signed
weights `w_j = (2*q*(-1)^j - 2^j)/3`. A nonzero signed combination
with digits in `{-1,0,1}` that is divisible by `q` is necessarily `±q`.
-/

namespace DSS1

structure Block (m q : ℕ) where
  w : Fin m → ℤ
  bound : ∀ j, 6 * (w j).natAbs ≤ 5 * q
  rigid : ∀ (e : Fin m → ℤ), (∀ j, -1 ≤ e j ∧ e j ≤ 1) →
    (q : ℤ) ∣ ∑ j, e j * w j →
    (∀ j, e j = 0) ∨ (∑ j, e j * w j) = (q : ℤ) ∨ (∑ j, e j * w j) = -(q : ℤ)

private def peval {n : ℕ} (a : ℤ) (e : Fin n → ℤ) : ℤ :=
  ∑ j, e j * a ^ (j : ℕ)

private def Digits {n : ℕ} (e : Fin n → ℤ) : Prop := ∀ j, -1 ≤ e j ∧ e j ≤ 1

private theorem peval_head {n : ℕ} (a : ℤ) (e : Fin (n+1) → ℤ) :
    peval a e = e 0 + a * peval a (fun j : Fin n => e j.succ) := by
  unfold peval
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem peval_last {n : ℕ} (a : ℤ) (e : Fin (n+1) → ℤ) :
    peval a e = peval a (fun j : Fin n => e j.castSucc) + e (Fin.last n) * a^n := by
  unfold peval
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem peval_bound {n : ℕ} (e : Fin n → ℤ) (he : Digits e) :
    -(2:ℤ)^n < peval 2 e ∧ peval 2 e < 2^n := by
  induction n with
  | zero => simp [peval]
  | succ n ih =>
    have ht := ih (fun j => e j.succ) (fun j => he j.succ)
    rw [peval_head, pow_succ]
    have := he 0
    omega

private theorem peval_zero {n : ℕ} (e : Fin n → ℤ) (he : Digits e) (hz : peval 2 e = 0) :
    ∀ j, e j = 0 := by
  induction n with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    rw [peval_head] at hz
    have h0 := he 0
    have ht := ih (fun j => e j.succ) (fun j => he j.succ) (by omega)
    exact Fin.cases (by omega) ht

private theorem peval_one {n : ℕ} (e : Fin n → ℤ) (he : Digits e) (hz : peval 2 e = 1) :
    peval (-1) e = 1 ∨ peval (-1) e = -2 := by
  induction n with
  | zero => simp [peval] at hz
  | succ n ih =>
    rw [peval_head] at hz
    rw [peval_head]
    have h0 := he 0
    by_cases hb : e 0 = 1
    · have ht := peval_zero (fun j : Fin n => e j.succ) (fun j => he j.succ) (by omega)
      simp [peval, hb, ht]
    · have ht := ih (fun j => e j.succ) (fun j => he j.succ) (by omega)
      omega

private def qnum (d : ℕ) : ℤ := 2^d+1

private def wt (d j : ℕ) : ℤ := (2*qnum d * (-1)^j - 2^j)/3

private theorem wt_spec (d j : ℕ) (hd : Even d) :
    3 * wt d j = 2*qnum d * (-1)^j - 2^j := by
  unfold wt
  apply Int.mul_ediv_cancel'
  apply Int.modEq_zero_iff_dvd.mp
  have h : (2:ℤ) ≡ -1 [ZMOD 3] := by decide
  have hd' := h.pow d
  rw [hd.neg_one_pow] at hd'
  have hm : 2*qnum d ≡ 1 [ZMOD 3] := by
    unfold qnum
    exact ((hd'.add_right 1).mul_left 2).trans (by decide)
  have hx := (hm.mul_right ((-1:ℤ)^j)).sub (h.pow j)
  simpa using hx

private theorem wt_bound (d : ℕ) (hd : Even d) (j : Fin (d+1)) :
    6 * (wt d j).natAbs ≤ 5 * (2^d+1) := by
  have hwt := wt_spec d j hd
  have hj : (j:ℕ) ≤ d := by omega
  have hp : (2:ℤ)^(j:ℕ) ≤ 2^d := pow_le_pow_right₀ (by decide) hj
  have hnn : 0 ≤ (2:ℤ)^(j:ℕ) := by positivity
  have hnn' : 0 ≤ (2:ℤ)^d := by positivity
  have ha : 6 * |wt d j| ≤ 5 * qnum d := by
    rcases neg_one_pow_eq_or ℤ (j:ℕ) with hs | hs
    · rw [hs, mul_one] at hwt
      unfold qnum at *
      cases le_total (wt d j) 0 with
      | inl h => rw [abs_of_nonpos h]; linarith
      | inr h => rw [abs_of_nonneg h]; linarith
    · have hne : (j:ℕ) ≠ d := by
        intro hj'
        rw [hj', hd.neg_one_pow] at hs
        omega
      have hp' : (2:ℤ)^((j:ℕ)+1) ≤ 2^d := pow_le_pow_right₀ (by decide) (by omega)
      rw [pow_succ] at hp'
      rw [hs, mul_neg_one] at hwt
      unfold qnum at *
      cases le_total (wt d j) 0 with
      | inl h => rw [abs_of_nonpos h]; linarith
      | inr h => rw [abs_of_nonneg h]; linarith
  unfold qnum at ha
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

private theorem wt_sum {d : ℕ} (hd : Even d) (e : Fin (d+1) → ℤ) :
    3 * (∑ j, e j * wt d (j:ℕ)) = 2*qnum d * peval (-1) e - peval 2 e := by
  unfold peval
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    have := wt_spec d j hd
    linear_combination e j * this

private theorem extreme {d : ℕ} (hd : Even d) (e : Fin (d+1) → ℤ) (he : Digits e)
    (hz : peval 2 e = qnum d) :
    (∑ j, e j * wt d (j:ℕ)) = qnum d ∨ (∑ j, e j * wt d (j:ℕ)) = -qnum d := by
  have hbound := peval_bound (fun j : Fin d => e j.castSucc) (fun j => he j.castSucc)
  have hz' := hz
  rw [peval_last] at hz'
  have htop := he (Fin.last d)
  have hpos : (0:ℤ) < 2^d := by positivity
  have ht : e (Fin.last d) = 1 := by
    by_contra hn
    have hnon : e (Fin.last d) ≤ 0 := by omega
    have := mul_nonpos_of_nonpos_of_nonneg hnon hpos.le
    unfold qnum at hz'
    linarith
  rw [ht, one_mul] at hz'
  unfold qnum at hz'
  have halt := peval_one (fun j : Fin d => e j.castSucc) (fun j => he j.castSucc) (by omega)
  have hsum := wt_sum hd e
  rw [hz, peval_last, hd.neg_one_pow, ht] at hsum
  rcases halt with halt | halt
  · left; rw [halt] at hsum; linarith
  · right; rw [halt] at hsum; linarith

private theorem wt_rigid {d : ℕ} (hd : Even d) (e : Fin (d+1) → ℤ) (he : Digits e)
    (hv : qnum d ∣ ∑ j, e j * wt d (j:ℕ)) :
    (∀ j, e j = 0) ∨ (∑ j, e j * wt d (j:ℕ)) = qnum d ∨
      (∑ j, e j * wt d (j:ℕ)) = -qnum d := by
  have hs := wt_sum hd e
  obtain ⟨v, hv⟩ := hv
  have hx : peval 2 e = qnum d * (2 * peval (-1) e - 3*v) := by
    rw [hv] at hs
    linear_combination hs
  have hb := peval_bound e he
  rw [pow_succ] at hb
  have hq : 0 < qnum d := by unfold qnum; positivity
  let k := 2 * peval (-1) e - 3*v
  change peval 2 e = qnum d * k at hx
  have hkb : -2 < k ∧ k < 2 := by
    constructor
    · by_contra! hh
      have := mul_le_mul_of_nonneg_left hh hq.le
      unfold qnum at *
      linarith
    · by_contra! hh
      have := mul_le_mul_of_nonneg_left hh hq.le
      unfold qnum at *
      linarith
  have hk : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk with h | h | h
  · left; exact peval_zero e he (by simpa [h] using hx)
  · right; exact extreme hd e he (by simpa [h] using hx)
  · right
    have hneg : ∀ (a:ℤ), peval a (fun j => -(e j)) = -peval a e := by
      intro a; simp [peval, Finset.sum_neg_distrib]
    have hne := extreme hd (fun j => -(e j)) (fun j => by change -1 ≤ -e j ∧ -e j ≤ 1; have := he j; omega)
      (by rw [hneg, hx, h]; ring)
    simp only [neg_mul, Finset.sum_neg_distrib] at hne
    omega

def makeBlock (d : ℕ) (hd : Even d) : Block (d+1) (2^d+1) where
  w j := wt d j
  bound := wt_bound d hd
  rigid e he hv := by simpa [qnum] using wt_rigid hd e he (by simpa [qnum] using hv)

end DSS1
