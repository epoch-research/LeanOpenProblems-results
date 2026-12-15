import Mathlib

/-! # Finite polynomial for signed resampling

The probability of avoiding a specified set of `j-x` slots when resampling
`l` of the `j` slots is `avoid j x l`. A signed combination of these tests
produces arbitrarily strong suppression except when the set is almost the
entire roster. In the latter range the additional deletion of `k` slots
out of `j+k` has small probability of avoiding all specified slots.
-/

namespace Erdos1057.Resample
open Finset
noncomputable section

def avoid (j x l : ℕ) : ℝ := (x.choose l : ℝ) / (j.choose l : ℝ)

lemma avoid_nonneg (j x l : ℕ) : 0 ≤ avoid j x l := by unfold avoid; positivity

lemma avoid_le {j x : ℕ} (hx : x ≤ j) (l : ℕ) : avoid j x l ≤ 1 := by
  unfold avoid
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose l hx)) (by positivity)

private lemma step (x l : ℕ) :
    (x.choose (l+1) : ℝ) * (l+1 : ℕ) = (x.choose l:ℝ) * ((x:ℝ)-l) := by
  rcases le_or_gt l x with h|h
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq x l)
    simpa only [Nat.cast_mul,Nat.cast_sub h] using e
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show x < l+1 by omega)]

lemma avoid_step {j l : ℕ} (h : l < j) (x : ℕ) :
    avoid j x (l+1) * ((j:ℝ)-l) = avoid j x l * ((x:ℝ)-l) := by
  have h₁ : (j.choose (l+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have h₂ : (j.choose l:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.le).ne'
  unfold avoid
  field_simp
  linear_combination (j.choose (l+1):ℝ) * (step x l) - (x.choose (l+1):ℝ) * (step j l)

lemma avoid_identity {j l : ℕ} (h : l < j) (x : ℕ) :
    avoid j x l * (1 - (x:ℝ)/j) =
      (1 - (l:ℝ)/j) * (avoid j x l - avoid j x (l+1)) := by
  have hj : (j:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt h).ne'
  field_simp
  linear_combination avoid_step h x

/-- Exact delta expansion and total variation estimate. -/
theorem coefficients {m j : ℕ} (hm : m ≤ j) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∑ l ∈ range (m+1), |c l|) ≤ 2^m ∧
      ∀ x : ℕ, (∑ l ∈ range (m+1), c l * avoid j x l) = (1 - (x:ℝ)/j)^m := by
  induction m with
  | zero => exact ⟨fun _ => 1, by simp [avoid]⟩
  | succ m ih =>
    obtain ⟨c,hc,hsum,he⟩ := ih (by omega)
    let b (l : ℕ) := if l ≤ m then c l * (1-(l:ℝ)/j) else 0
    let a (l : ℕ) := if l = 0 then 0 else b (l-1)
    have hzero : b (m+1) = 0 := if_neg (by omega)
    have ht (l : ℕ) (hl : l ∈ range (m+1)) : b l = c l * (1-(l:ℝ)/j) :=
      if_pos (Nat.le_of_lt_succ (mem_range.mp hl))
    have ha (l : ℕ) : a (l+1) = b l := by simp [a]
    have ha0 : a 0 = 0 := by simp [a]
    refine ⟨fun l => b l - a l, by simp [ha0,b,hc],?_,?_⟩
    · have hh : (∑ l ∈ range (m+1), |b l|) ≤ 2^m := by
        refine (sum_le_sum fun l hl => ?_).trans hsum
        rw [ht _ hl,abs_mul]
        have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
        have hl' : (l:ℝ) ≤ j := Nat.cast_le.mpr ((mem_range.mp hl).le.trans hm)
        apply mul_le_of_le_one_right (abs_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hj).mpr hl'))]
        exact sub_le_self _ (by positivity)
      refine (sum_le_sum fun l _ => abs_sub (b l) (a l)).trans ?_
      rw [sum_add_distrib, sum_range_succ, hzero, abs_zero,add_zero,
        sum_range_succ' (fun i => |a i|),ha0,abs_zero,add_zero]
      simp only [ha]
      rw [pow_succ,mul_two]
      exact add_le_add hh hh
    · intro x
      simp only [sub_mul,sum_sub_distrib]
      rw [sum_range_succ, hzero,zero_mul,add_zero,
        sum_range_succ' (fun i => a i * avoid j x i),ha0,zero_mul,add_zero]
      simp only [ha,← sum_sub_distrib]
      rw [pow_succ,← he,sum_mul]
      refine sum_congr rfl fun l hl => ?_
      have hj : l < j := (mem_range.mp hl).trans_le hm
      rw [ht _ hl,mul_assoc (c l) (avoid _ _ _),avoid_identity hj x]
      ring

lemma avoid_swap {j k x : ℕ} (hx : x ≤ j) :
    avoid (j+k) j (j-x) = avoid (j+k) (x+k) k := by
  have hj := Nat.choose_pos (show j-x ≤ j+k by omega)
  have hk := Nat.choose_pos (show k ≤ j+k by omega)
  unfold avoid
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hj.ne') (Nat.cast_ne_zero.mpr hk.ne')]
  have h := Nat.choose_mul (n := j+k) (s := j-x) (Nat.sub_le j x)
  rw [Nat.choose_symm_of_eq_add (show j+k = j+k from rfl),
    show j+k-(j-x)=x+k by omega,show j-(j-x)=x by omega,
    Nat.choose_symm_of_eq_add (show x+k=x+k from rfl)] at h
  rw [mul_comm,mul_comm _ ((j+k).choose (j-x):ℝ)]
  exact_mod_cast h

private lemma insert_prob (x k : ℕ) :
    ((x+k+1).choose (k+1):ℝ) * (k+1 : ℕ) = (x+k+1:ℕ) * ((x+k).choose k:ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq (x+k) k).symm

lemma deletion_step (j x k : ℕ) :
    avoid (j+k.succ) (x+k.succ) k.succ =
      ((x+k+1:ℕ):ℝ) / (j+k+1 : ℕ) * avoid (j+k) (x+k) k := by
  have hj := (Nat.choose_pos (show k ≤ j+k by omega)).ne'
  have hj' := (Nat.choose_pos (show k+1 ≤ j+k+1 by omega)).ne'
  unfold avoid
  rw [Nat.add_succ j k,Nat.add_succ x k]
  rw [div_mul_div_comm,div_eq_div_iff (Nat.cast_ne_zero.mpr hj')
    (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hj))]
  rw [← insert_prob,← insert_prob]
  ring

lemma deletion_bound {H j x : ℕ} (hH : 0 < H) (k : ℕ) (h : H*(x+k) ≤ j) :
    avoid (j+k) (x+k) k * H^k ≤ 1 := by
  induction k with
  | zero => simp [avoid]
  | succ k ih =>
    have hle : H * (x+k) ≤ j := (Nat.mul_le_mul_left _ (show x+k ≤ x+k.succ by omega)).trans h
    have he : ((x+k+1:ℕ):ℝ) / (j+k+1 : ℕ) * H ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one (by positivity : (0:ℝ) < (j+k+1:ℕ))]
      have h' : (x+k+1)*H ≤ j+k+1 := by rw [Nat.mul_comm]; exact h.trans (by omega)
      exact_mod_cast h'
    rw [deletion_step,pow_succ,mul_mul_mul_comm,mul_comm _ (H:ℝ)]
    exact (show _ = (((x+k+1:ℕ):ℝ) / (j+k+1:ℕ) * H) *
      (avoid (j+k) (x+k) k * (H:ℝ)^k) from by ring).trans_le
        (mul_le_one₀ he (mul_nonneg (avoid_nonneg (j+k) (x+k) k) (by positivity)) (ih hle))

private lemma bernoulli_half {x : ℝ} (n : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hn : 1 ≤ n*x) :
    2 * (1-x)^n ≤ 1 := by
  have he : 2 ≤ (1+x)^n := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ x by linarith) n)
    linarith
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg (sub_nonneg.mpr hx') n)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) (by nlinarith)

/-- Uniform square of the singular-value bound on every interaction order.
`x` is the number of inactive slots, so the order is `j-x`. -/
theorem spectral_bound {j x k a : ℕ} (hj : 0 < j) (hx : x ≤ j)
    (hk : 2*2^(a*2)*k ≤ j) :
    let m := 2*2^(a*2)*(a*k)
    ((1 - (x:ℝ)/j)^m)^2 * avoid (j+k) j (j-x) * 2^(a*2*k) ≤ 1 := by
  let H : ℕ := 2^(a*2)
  let m := 2*H*(a*k)
  let t := (x:ℝ)/j
  have ht : 0 ≤ t := by unfold t; positivity
  have hj' := Nat.cast_pos (α := ℝ) |>.mpr hj
  have ht' : t ≤ 1 := (div_le_one hj').mpr (Nat.cast_le.mpr hx)
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  change ((1-t)^m)^2 * avoid (j+k) j (j-x) * 2^(a*2*k) ≤ 1
  rw [avoid_swap hx]
  by_cases h : H * (x+k) ≤ j
  · have hdel := deletion_bound (by unfold H; positivity : 0 < H) k h
    have hh : (H:ℝ)^k = 2^(a*2*k) := by unfold H; push_cast; rw [pow_mul (2:ℝ) (a*2) k]
    rw [mul_assoc,← hh]
    exact mul_le_one₀ (pow_le_one₀ (pow_nonneg ht0 _) (pow_le_one₀ ht0
      (sub_le_self _ ht))) (mul_nonneg (avoid_nonneg ..) (by positivity)) hdel
  · have hh : 1 ≤ ((2*H:ℕ):ℝ)*t := by
      unfold t
      rw [← mul_div_assoc,le_div_iff₀ hj',one_mul]
      have h₁ : 2*H*k ≤ j := hk
      have h₂ : j ≤ 2 * H * x := by nlinarith
      exact_mod_cast h₂
    have hpow : 2^(a*k) * (1-t)^m ≤ 1 := by
      unfold m
      rw [pow_mul (1-t),← mul_pow]
      exact pow_le_one₀ (by positivity) (bernoulli_half _ ht ht' hh)
    have hdel : avoid (j+k) (x+k) k ≤ 1 := avoid_le (by omega) _
    have hsq : (2^(a*k) * (1-t)^m)^2 ≤ 1 := pow_le_one₀ (by positivity : 0 ≤ 2^(a*k) * (1-t)^m) hpow
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hdel)
      (by positivity : (0:ℝ) ≤ 2^(a*2*k))).trans (le_trans (le_of_eq ?_) hsq)
    rw [mul_pow,← pow_mul (2:ℝ) (a*k) 2,show a*2*k=a*k*2 by ring,mul_comm]

/-- The actual signed coefficients, including normalization, total
variation, and suppression on every interaction order simultaneously. -/
theorem signed_filter {j k a : ℕ} (hj : 0 < j) (hk : 2*2^(a*2)*k ≤ j)
    (hm : 2*2^(a*2)*(a*k) ≤ j) :
    let m := 2*2^(a*2)*(a*k)
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∑ l ∈ range (m+1), |c l|) ≤ 2^m ∧
      ∀ x : ℕ, x ≤ j → (∑ l ∈ range (m+1), c l * avoid j x l)^2 *
        avoid (j+k) j (j-x) * 2^(a*2*k) ≤ 1 := by
  obtain ⟨c,h₁,h₂,h₃⟩ := coefficients hm
  refine ⟨c,h₁,h₂,fun x hx => ?_⟩
  rw [h₃]
  exact spectral_bound hj hx hk

end
end Erdos1057.Resample
