import FormalConjecturesUtil

/-! A size potential for recurrences mixing a dense vertex elimination step and
a sparse localization step with small overlap. The sparse step is allowed
O(N / log² N) pieces and O(N / log² N) duplicated vertices. -/

namespace Erdos184.SizeRecursion

/-- A dyadic scale index, allowing the zero-size state. -/
def scale (n : ℕ) : ℝ := (Nat.log 2 n : ℝ) + 1

lemma scale_one_le (n : ℕ) : 1 ≤ scale n := by simp [scale]

lemma scale_mono : Monotone scale := by
  intro n m h
  unfold scale
  gcongr

lemma scale_half {n m : ℕ} (hn : 2 ≤ n) (h : 2*m ≤ n) : scale m ≤ scale n - 1 := by
  have h₁ : m ≤ n / 2 := by omega
  have h₂ := Nat.log_mono_right (b := 2) h₁
  have h₃ := Nat.log_of_one_lt_of_le Nat.one_lt_two hn
  unfold scale
  rw [add_sub_cancel_right]
  exact_mod_cast (by omega : Nat.log 2 m + 1 ≤ Nat.log 2 n)

private noncomputable def factor (c x : ℝ) : ℝ := 1 - 8*c / (x+16*c)

private lemma factor_bounds {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    1/2 ≤ factor c x ∧ factor c x ≤ 1 := by
  unfold factor
  have hden : 0 < x + 16*c := by positivity
  have hle : 8*c / (x + 16*c) ≤ 1/2 := (div_le_iff₀ hden).2 (by linarith)
  have hge : 0 ≤ 8*c / (x + 16*c) := by positivity
  constructor <;> linarith

private lemma factor_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    factor c x ≤ factor c y := by
  unfold factor
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private lemma factor_gap {c k : ℝ} (hc : 1 ≤ c) (hk : 16*c ≤ k) :
    2 * c / k^2 ≤ factor c k - factor c (k-1) := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have d0 : 0 < k-1+16*c := by linarith
  have d1 : 0 < k+16*c := by linarith
  have dBound : (k-1+16*c)*(k+16*c) ≤ (2*k)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  calc
    2*c/k^2 = 8*c/(2*k)^2 := by ring
    _ ≤ 8*c/((k-1+16*c)*(k+16*c)) := div_le_div_of_nonneg_left (by positivity) (by positivity) dBound
    _ = _ := by
      unfold factor
      let p := k-1+16*c
      let q := k+16*c
      change 8*c/(p*q) = 1 - 8*c/q - (1 - 8*c/p)
      have hp : p ≠ 0 := ne_of_gt d0
      have hq : q ≠ 0 := ne_of_gt d1
      field_simp [hp, hq]
      dsimp [p,q]
      ring

private lemma scale_step_cost {B c k : ℝ} (hB : 1 ≤ B) (hc : 1 ≤ c) (hk : 16*c ≤ k) :
    c/k^2 + B * factor c (k-1) * (1 + c/k^2) ≤ B * factor c k := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have cap : factor c (k-1) ≤ 1 := (factor_bounds hc0 (by linarith)).2
  have gap := factor_gap hc hk
  have hpc : 0 ≤ c/k^2 := by positivity
  have hpB : 0 ≤ B := by linarith
  have small : (c/k^2) ≤ B*(c/k^2) := le_mul_of_one_le_left hpc hB
  have hmul : B*factor c (k-1)*(c/k^2) ≤ B*(c/k^2) := by
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpc cap) hpB
    rwa [← mul_assoc] at this
  have gap' := mul_le_mul_of_nonneg_left gap hpB
  rw [mul_div_assoc] at gap'
  nlinarith

/-- Abstract recurrence for any property of pairs (size, cost). The fallback
bound is universal; the two recursion branches only need to hold above N.
The dense branch pays linearly in the number of vertices discarded; in the
sparse branch, the total new order and cost toll have inverse-square-log slack. -/
theorem linear_bound (P : ℕ → ℝ → Prop) (N : ℕ) (base c : ℝ) (hbase : 0 ≤ base) (hc : 1 ≤ c)
    (small : ∀ {n d}, P n d → d ≤ base * (n : ℝ)^2)
    (rec : ∀ {n d}, N ≤ n → P n d →
      (∃ m < n, ∃ w, P m w ∧ d ≤ w + c * ((n:ℝ)-m)) ∨
      ∃ (s : ℕ) (m : Fin s → ℕ) (w : Fin s → ℝ),
        (∀ i, 2*m i ≤ n ∧ P (m i) (w i)) ∧
        (∑ i, (m i:ℝ)) ≤ n * (1 + c/(scale n)^2) ∧
        d ≤ c*n/(scale n)^2 + ∑ i, w i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n d}, P n d → d ≤ K * n := by
  classical
  obtain ⟨j, hj⟩ := exists_nat_ge (16*c)
  let N' := max N (max 2 (2^j))
  let K : ℝ := 2 * (base*N' + c + 1)
  have hc0 : 0 < c := by linarith
  have hK : 2*c ≤ K := by dsimp [K]; nlinarith [mul_nonneg hbase (Nat.cast_nonneg (α:=ℝ) N')]
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKN : 2* (base*N') ≤ K := by dsimp [K]; linarith
  suffices H : ∀ {n d}, P n d → d ≤ K*n*factor c (scale n) by
    refine ⟨K, hK1, fun {n d} hd ↦ (H hd).trans ?_⟩
    exact mul_le_of_le_one_right (by positivity) (factor_bounds hc0 ((scale_one_le n).trans' zero_le_one)).2
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd
    have kn0 : 0 ≤ scale n := le_trans zero_le_one (scale_one_le n)
    have fn := (factor_bounds hc0 kn0).1
    have lower : c ≤ K*factor c (scale n) := by nlinarith [mul_nonneg hK0 (sub_nonneg.2 fn)]
    by_cases hsmall : n < N'
    · have hn : (n : ℝ) ≤ N' := Nat.cast_le.mpr hsmall.le
      have hq := small hd
      have hBn : base * n ≤ base * N' := mul_le_mul_of_nonneg_left hn hbase
      have hcoef : base*n ≤ K*factor c (scale n) := by nlinarith [mul_nonneg hK0 (sub_nonneg.2 fn)]
      exact hq.trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α:=ℝ) n)])
    · have hn : N' ≤ n := le_of_not_gt hsmall
      have hN : N ≤ n := (le_max_left _ _).trans hn
      have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hjn : 2^j ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hk : 16*c ≤ scale n := by
        have hlog : j ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hjn
        unfold scale
        exact hj.trans (le_trans (Nat.cast_le.mpr hlog) (by linarith))
      rcases rec hN hd with ⟨m,hm,w,hw,hbound⟩ | ⟨s,m,w,hs,hmass,hbound⟩
      · have hmi := ih m hm hw
        have hfm : factor c (scale m) ≤ factor c (scale n) :=
          factor_mono hc0 (le_trans zero_le_one (scale_one_le m)) (scale_mono hm.le)
        have step1 := mul_le_mul_of_nonneg_left hfm (show 0 ≤ K*(m:ℝ) by positivity)
        have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hm.le
        have step2 := mul_le_mul_of_nonneg_right lower (sub_nonneg.2 hmn)
        nlinarith
      · let f := factor c (scale n - 1)
        have f0 : 0 ≤ f := by dsimp [f]; linarith [(factor_bounds hc0 (by linarith : 0 ≤ scale n - 1)).1]
        have bounds (i : Fin s) : w i ≤ K*f*(m i) := by
          have hsmall := (hs i).1
          have hsub := ih (m i) (by omega) (hs i).2
          have hcoef : factor c (scale (m i)) ≤ f :=
            factor_mono hc0 (le_trans zero_le_one (scale_one_le _)) (scale_half hn2 hsmall)
          nlinarith [mul_le_mul_of_nonneg_left hcoef (show 0 ≤ K*(m i:ℝ) by positivity)]
        have hsum : ∑ i, w i ≤ K*f*(∑ i, (m i:ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ bounds i
        have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hmass (show 0 ≤ K*f by positivity))
        have hcost : c/(scale n)^2 + K*f*(1+c/(scale n)^2) ≤ K*factor c (scale n) :=
          scale_step_cost hK1 hc hk
        have hdone := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α:=ℝ) n)
        ring_nf at hbound hsum' hdone ⊢
        linarith

end Erdos184.SizeRecursion
