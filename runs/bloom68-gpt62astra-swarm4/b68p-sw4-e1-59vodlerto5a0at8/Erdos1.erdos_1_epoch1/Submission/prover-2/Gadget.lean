import Submission.Defs

/-!
# The local signed binary gadget

Write `q = 2^h + 1`. For the low digits we use `(2^i - 2q(-1)^i)/3`,
which is `((-1)^(i+1) * 2q + 2^i)/3`. The last coefficient is `-(q+1)/3`.
-/

namespace DSS

/-- Evaluate a finite digit string at a base, with the least significant digit first. -/
private def digitEval {n : ℕ} (b : ℤ) (z : Fin n → ℤ) : ℤ :=
  ∑ i, z i * b ^ (i : ℕ)

private theorem digitEval_succ {n : ℕ} (b : ℤ) (z : Fin (n + 1) → ℤ) :
    digitEval b z = z 0 + b * digitEval b (fun i : Fin n => z i.succ) := by
  simp only [digitEval, Fin.sum_univ_succ (fun i : Fin (n + 1) => z i * b ^ (i : ℕ)),
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem digitEval_neg {n : ℕ} (b : ℤ) (z : Fin n → ℤ) :
    digitEval b (fun i => -z i) = -digitEval b z := by
  simp [digitEval, Finset.sum_neg_distrib]

private theorem digitEval_bound {n : ℕ} (z : Fin n → ℤ) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1) :
    -((2 : ℤ) ^ n) < digitEval 2 z ∧ digitEval 2 z < (2 : ℤ) ^ n := by
  induction n with
  | zero => simp [digitEval]
  | succ n ih =>
    rw [digitEval_succ, pow_succ]
    have ht := ih (fun i : Fin n => z i.succ) (fun i => hz i.succ)
    have h0 := hz 0
    omega

/-- The only signed binary expansion of zero with digits in `{-1,0,1}` is zero. -/
private theorem digitEval_zero {n : ℕ} (z : Fin n → ℤ) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1)
    (e : digitEval 2 z = 0) : ∀ i, z i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [digitEval_succ] at e
    have h0 := hz 0
    have e0 : z 0 = 0 := by omega
    have et : digitEval 2 (fun i : Fin n => z i.succ) = 0 := by omega
    exact Fin.cases e0 (ih _ (fun i => hz i.succ) et)

/-- A signed binary expansion of one is either `1` with zero tail, or `-1`
with tail representing one. At the alternate base `-1`, its value is `1` or `-2`. -/
private theorem digitEval_one_alt {n : ℕ} (z : Fin n → ℤ) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1)
    (e : digitEval 2 z = 1) : digitEval (-1) z = 1 ∨ digitEval (-1) z = -2 := by
  induction n with
  | zero => simp [digitEval] at e
  | succ n ih =>
    rw [digitEval_succ] at e ⊢
    have h0 := hz 0
    have split0 : z 0 = 1 ∨ z 0 = -1 := by omega
    rcases split0 with hp | hm
    · have et : digitEval 2 (fun i : Fin n => z i.succ) = 0 := by omega
      have all0 := digitEval_zero _ (fun i => hz i.succ) et
      have at0 : digitEval (-1) (fun i : Fin n => z i.succ) = 0 := by simp [digitEval, all0]
      exact Or.inl (by omega)
    · have et : digitEval 2 (fun i : Fin n => z i.succ) = 1 := by omega
      have at1 := ih _ (fun i => hz i.succ) et
      omega

private def lowCoeff (q : ℤ) (i : ℕ) : ℤ := ((2 : ℤ) ^ i - 2 * q * (-1) ^ i) / 3

private theorem pow_two_mod_three (i : ℕ) : (2 : ℤ) ^ i ≡ (-1) ^ i [ZMOD 3] :=
  (show (2 : ℤ) ≡ -1 [ZMOD 3] by decide).pow i

private theorem triple_lowCoeff (q : ℤ) (hq : 3 ∣ q + 1) (i : ℕ) :
    3 * lowCoeff q i = (2 : ℤ) ^ i - 2 * q * (-1) ^ i := by
  apply Int.mul_ediv_cancel'
  apply Int.modEq_iff_dvd.mp
  have h₂ : 2 * q ≡ 1 [ZMOD 3] := by
    change (2 * q) % 3 = 1 % 3
    omega
  exact (by simpa using h₂.mul_right ((-1 : ℤ) ^ i) : 2 * q * (-1) ^ i ≡ (-1) ^ i [ZMOD 3]).trans
    (pow_two_mod_three i).symm

private theorem coeff_mod_three (h : ℕ) (he : Even h) : (3 : ℤ) ∣ 2 ^ h + 1 + 1 := by
  have hm := pow_two_mod_three h
  rw [he.neg_one_pow] at hm
  have := hm.eq
  omega

private theorem bound_lowCoeff {h : ℕ} (i : Fin h) (q : ℤ) (hqe : q = 2 ^ h + 1) (hq : 3 ∣ q + 1) :
    6 * |lowCoeff q i| ≤ 5 * q := by
  have hp := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℤ)) (show i.val + 1 ≤ h from i.isLt)
  rw [pow_succ] at hp
  have hqpos : 0 < q := by rw [hqe]; positivity
  have ha := congrArg abs (triple_lowCoeff q hq i)
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)] at ha
  have hb := abs_sub ((2 : ℤ) ^ (i : ℕ)) (2 * q * (-1) ^ (i : ℕ))
  rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity : 0 ≤ 2 * q),
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ (i : ℕ))] at hb
  omega

private def coeff (h : ℕ) (q : ℤ) : Fin (h + 1) → ℤ :=
  Fin.lastCases (-((q + 1) / 3)) (fun i => lowCoeff q i)

private theorem coeff_bound (h : ℕ) (hh : 0 < h) (q : ℤ) (hqe : q = 2 ^ h + 1) (hq : 3 ∣ q + 1) :
    ∀ i, 6 * |coeff h q i| ≤ 5 * q := by
  refine Fin.lastCases ?_ (fun i => ?_)
  · simp only [coeff, Fin.lastCases_last, abs_neg]
    have hp : (2 : ℤ) ^ 1 ≤ 2 ^ h := pow_le_pow_right₀ (by decide) hh
    rw [pow_one] at hp
    have hd := Int.mul_ediv_cancel' hq
    rw [abs_of_nonneg (show 0 ≤ (q + 1) / 3 by omega)]
    omega
  · simpa only [coeff, Fin.lastCases_castSucc] using bound_lowCoeff i q hqe hq

/-- Tripling the weighted sum exposes the binary value minus the last digit, up to a
known multiple of `q` involving the alternating digit sum. -/
private theorem triple_sum {h : ℕ} (q : ℤ) (hq : 3 ∣ q + 1) (z : Fin (h + 1) → ℤ) :
    3 * (∑ i, z i * coeff h q i) =
      digitEval 2 (fun i : Fin h => z i.castSucc) - z (Fin.last h) -
        q * (z (Fin.last h) + 2 * digitEval (-1) (fun i : Fin h => z i.castSucc)) := by
  have low : 3 * (∑ i : Fin h, z i.castSucc * lowCoeff q i) =
      digitEval 2 (fun i : Fin h => z i.castSucc) -
        (2 * q) * digitEval (-1) (fun i : Fin h => z i.castSucc) := by
    simp only [digitEval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination z i.castSucc * triple_lowCoeff q hq i
  rw [Fin.sum_univ_castSucc]
  simp only [coeff, Fin.lastCases_castSucc, Fin.lastCases_last, mul_add, low]
  linear_combination -(z (Fin.last h)) * Int.mul_ediv_cancel' hq

/-- For every positive even height, the signed coefficients form a local gadget. -/
theorem local_gadget (h : ℕ) (he : Even h) (hh : 0 < h) :
    ∃ c : Fin (h + 1) → ℤ, Local h c := by
  let q : ℤ := 2 ^ h + 1
  have hq : 3 ∣ q + 1 := coeff_mod_three h he
  refine ⟨coeff h q, coeff_bound h hh q rfl hq, ?_⟩
  intro z hz hd
  let a : Fin h → ℤ := fun i => z i.castSucc
  let t := z (Fin.last h)
  let W := ∑ i, z i * coeff h q i
  change q ∣ W at hd
  change (∀ i, z i = 0) ∨ W = q ∨ W = -q
  have ha (i : Fin h) : -1 ≤ a i ∧ a i ≤ 1 := hz i.castSucc
  have ht : -1 ≤ t ∧ t ≤ 1 := hz (Fin.last h)
  have id3 : 3 * W = digitEval 2 a - t - q * (t + 2 * digitEval (-1) a) := triple_sum q hq z
  -- The residue `digitEval 2 a - t` has magnitude strictly below `q`.
  have hd' : q ∣ digitEval 2 a - t := by
    obtain ⟨s, hs⟩ := hd
    refine ⟨3 * s + t + 2 * digitEval (-1) a, ?_⟩
    rw [hs] at id3
    linear_combination -id3
  have bnd := digitEval_bound a ha
  have small : |digitEval 2 a - t| < q := by
    rw [abs_lt]
    dsimp only [q]
    omega
  have e : digitEval 2 a = t := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd' small)
  rw [e, sub_self, zero_sub] at id3
  by_cases h0 : t = 0
  · exact Or.inl (Fin.lastCases h0 (digitEval_zero a ha (e.trans h0)))
  right
  have alts : t + 2 * digitEval (-1) a = 3 ∨ t + 2 * digitEval (-1) a = -3 := by
    rcases (show t = 1 ∨ t = -1 by omega) with hp | hm
    · have alt := digitEval_one_alt a ha (e.trans hp)
      omega
    · have hn (i : Fin h) : -1 ≤ -a i ∧ -a i ≤ 1 := by have := ha i; omega
      have en : digitEval 2 (fun i => -a i) = 1 := by rw [digitEval_neg, e, hm]; decide
      have alt := digitEval_one_alt (fun i => -a i) hn en
      rw [digitEval_neg] at alt
      omega
  rcases alts with e3 | e3 <;> rw [e3] at id3 <;> omega

end DSS
