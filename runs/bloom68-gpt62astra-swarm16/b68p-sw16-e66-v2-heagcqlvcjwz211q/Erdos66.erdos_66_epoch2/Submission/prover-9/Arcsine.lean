import FormalConjecturesUtil

/-! # An explicit real-valued density with logarithmic convolution

`arcsine n` is the central binomial coefficient normalized by `4^n`. Its self-convolution
is exactly constant. Multiplication by the slowly varying factor `√(log n)` gives a density
whose self-convolution is asymptotic to `log n`, without needing an integral evaluation.
-/

namespace Erdos66.Density

open Filter Finset Finset.HasAntidiagonal
open scoped Topology

/-- Normalized central binomial coefficients via their positive recurrence. -/
noncomputable def arcsine : ℕ → ℝ
  | 0 => 1
  | n+1 => (((n:ℝ) + 1/2)/((n:ℝ)+1)) * arcsine n

@[simp] theorem arcsine_zero : arcsine 0 = 1 := rfl

lemma arcsine_pos (n : ℕ) : 0 < arcsine n := by
  induction n with
  | zero => simp
  | succ n ih => rw [arcsine]; positivity

lemma arcsine_succ (n : ℕ) : ((n:ℝ)+1) * arcsine (n+1) = ((n:ℝ)+1/2) * arcsine n := by
  rw [arcsine]
  field_simp

lemma arcsine_antitone : Antitone arcsine := by
  apply antitone_nat_of_succ_le
  intro n
  rw [arcsine]
  apply mul_le_of_le_one_left (arcsine_pos n).le
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma nat_mul_arcsine_mono : Monotone (fun i : ℕ ↦ (i:ℝ) * arcsine i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Nat.cast_succ, arcsine_succ, add_mul]
  linarith [arcsine_pos n]

/-- Mean first coordinate under the symmetric antidiagonal weight. -/
private lemma mean_first (n : ℕ) :
    2*(∑ p ∈ antidiagonal n, (p.1:ℝ)*arcsine p.1*arcsine p.2) =
      (n:ℝ) * ∑ p ∈ antidiagonal n, arcsine p.1 * arcsine p.2 := by
  have hs := Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ (p.1:ℝ)*arcsine p.1*arcsine p.2)
  simp only [Prod.snd_swap, Prod.fst_swap] at hs
  conv_lhs => rw [two_mul]; lhs; rw [← hs]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro p hp
  have h : p.1+p.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [←h, Nat.cast_add]
  ring

/-- Exact convolution of the base density. -/
lemma sum_arcsine_mul (n : ℕ) : ∑ p ∈ antidiagonal n, arcsine p.1 * arcsine p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mean_first (n+1)
    have h₂ := mean_first n
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p ↦ (p.1:ℝ)*arcsine p.1*arcsine p.2)] at h₁
    dsimp only at h₁
    simp only [Nat.cast_add, Nat.cast_one, arcsine_succ] at h₁
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ih] at h₁ h₂
    apply (mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0))
    linarith

lemma arcsine_sq_upper (n : ℕ) : arcsine n ^ 2 * ((n:ℝ)+1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ = (arcsine n ^ 2 * ((n:ℝ)+1)) * ((((n:ℝ)+1/2)^2*(n+1+1))/(n+1)^3) := by
        rw [arcsine]; field_simp
      _ ≤ 1 * 1 := mul_le_mul ih (by rw [div_le_one (by positivity)]; nlinarith) (by positivity) (by positivity)
      _ = 1 := one_mul _

lemma arcsine_le (n : ℕ) : arcsine n ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have h := arcsine_sq_upper n
  have hn := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have he := mul_nonneg (arcsine_pos n).le (Real.sqrt_nonneg ((n:ℝ)+1))
  nlinarith [show (arcsine n * Real.sqrt ((n:ℝ)+1))^2 = arcsine n^2 * ((n:ℝ)+1) by rw [mul_pow,hn]]

lemma sum_arcsine (n : ℕ) : ∑ i ∈ range (n+1), arcsine i = (2*(n:ℝ)+1) * arcsine n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; linarith [arcsine_succ n]

lemma sum_arcsine_le (n : ℕ) : ∑ i ∈ range (n+1), arcsine i ≤ 2 * Real.sqrt ((n:ℝ)+1) := by
  rw [sum_arcsine]
  calc
    _ ≤ (2*(n:ℝ)+1)*(1 / Real.sqrt ((n:ℝ)+1)) := by gcongr; exact arcsine_le n
    _ ≤ _ := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- Elementary lower counterpart to `arcsine_sq_upper`. -/
lemma arcsine_sq_lower {n : ℕ} (hn : 1 ≤ n) : 1/4 ≤ arcsine n ^ 2 * (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [arcsine]
  | succ n hn ih =>
    push_cast
    calc
      _ ≤ arcsine n ^ 2 * (n:ℝ) := ih
      _ ≤ arcsine n ^ 2 * (((n:ℝ)+1/2)^2/(n+1)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [le_div_iff₀ (by positivity)]; nlinarith
      _ = _ := by rw [arcsine]; field_simp

lemma arcsine_lower {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * Real.sqrt (n:ℝ)) ≤ arcsine n := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ (by positivity)]
  have h₁ : 1/4 ≤ (arcsine n * Real.sqrt (n:ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx.le]; exact arcsine_sq_lower hn
  nlinarith [mul_nonneg (arcsine_pos n).le (Real.sqrt_nonneg (n:ℝ))]

/-- Slowly varying logarithmic density profile. -/
noncomputable def weight (n : ℕ) : ℝ := arcsine n * Real.sqrt (Real.log n)

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := mul_nonneg (arcsine_pos n).le (Real.sqrt_nonneg _)

lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  by_cases hn : n = 0
  · simp [weight,hn]
  have h₁ : Real.log n ≤ (n:ℝ)+1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero hn)
    linarith
  calc
    _ ≤ (1 / Real.sqrt ((n:ℝ)+1)) * Real.sqrt ((n:ℝ)+1) :=
      mul_le_mul (arcsine_le n) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _) (by positivity)
    _ = 1 := div_mul_cancel₀ _ (by positivity)

lemma weight_upper (n : ℕ) : weight n ≤ Real.sqrt (Real.log n) / Real.sqrt ((n:ℝ)+1) := by
  rw [← one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_right (arcsine_le n) (Real.sqrt_nonneg _)

lemma weight_lower {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (Real.log n) / (2 * Real.sqrt (n:ℝ)) ≤ weight n := by
  rw [← one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_right (arcsine_lower hn) (Real.sqrt_nonneg _)

/-- Base mass of pairs whose left summand is at most `n/k`. -/
noncomputable def leftMass (n k : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, if p.1 ≤ n/k then arcsine p.1 * arcsine p.2 else 0

lemma leftMass_le {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : leftMass n k ≤ 4 / Real.sqrt k := by
  let t := n/k
  have ht : t ≤ n := Nat.div_le_self ..
  have htn : t*k ≤ n := Nat.div_mul_le_self ..
  have htn₂ : 2*t ≤ n := (Nat.mul_le_mul_right t hk).trans (by simpa only [Nat.mul_comm] using htn)
  have he : (range (n+1)).filter (fun i ↦ i ≤ t) = range (t+1) := by
    ext i; simp; omega
  have hlt : 0 < Real.sqrt ((n-t:ℕ)+1:ℝ) := by positivity
  have hkt : ((t:ℝ)+1)*k ≤ 4*((n-t:ℕ)+1:ℝ) := by
    rw [Nat.cast_sub ht]
    have h₁ : (t:ℝ)*k ≤ n := by exact_mod_cast htn
    have h₂ : 2*(t:ℝ) ≤ n := by exact_mod_cast htn₂
    have h₃ : (k:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : Real.sqrt ((t:ℝ)+1) * Real.sqrt (k:ℝ) ≤ 2 * Real.sqrt ((n-t:ℕ)+1:ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ ((n-t:ℕ)+1:ℝ) by positivity)]
  unfold leftMass
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ if i ≤ t then arcsine i * arcsine j else 0), ← sum_filter, he]
  calc
    _ ≤ ∑ i ∈ range (t+1), arcsine i * arcsine (n-t) := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (arcsine_antitone (Nat.sub_le_sub_left h _)) (arcsine_pos i).le
    _ ≤ (2 * Real.sqrt ((t:ℝ)+1)) * (1 / Real.sqrt ((n-t:ℕ)+1:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul (sum_arcsine_le _) (arcsine_le _) (arcsine_pos _).le (by positivity)
    _ ≤ _ := by
      have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [mul_one_div, div_le_div_iff₀ hlt (by positivity)]
      linarith

private lemma log_nonneg_nat (n : ℕ) : 0 ≤ Real.log n := by
  rcases n with _ | n
  · simp
  · apply Real.log_nonneg; exact_mod_cast Nat.succ_le_succ n.zero_le

private lemma log_mono_nat {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases a with _|a
  · simpa using log_nonneg_nat b
  · exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private noncomputable def amp (i j : ℕ) : ℝ := Real.sqrt (Real.log i) * Real.sqrt (Real.log j)

private lemma amp_le {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : amp a b ≤ Real.log n := by
  calc
    _ ≤ Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
      mul_le_mul (Real.sqrt_le_sqrt (log_mono_nat ha)) (Real.sqrt_le_sqrt (log_mono_nat hb)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (log_nonneg_nat n)

private lemma amp_lower {n k a b : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (ha : n/k < a) (hb : n/k < b) :
    Real.log n - Real.log k ≤ amp a b := by
  have h (j : ℕ) (hj : n/k < j) : Real.log n - Real.log k ≤ Real.log j := by
    have he : n < k*j := (Nat.lt_mul_div_succ n (by omega : 0 < k)).trans_le (Nat.mul_le_mul_left k hj)
    have hl := log_mono_nat (le_of_lt he)
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (show k ≠ 0 by omega)) (by exact_mod_cast (show j ≠ 0 from (lt_of_le_of_lt (Nat.zero_le _) hj).ne'))] at hl
    linarith
  have hh : 0 ≤ Real.log n - Real.log k := sub_nonneg.mpr (log_mono_nat hn)
  rw [← Real.mul_self_sqrt hh]
  exact mul_le_mul (Real.sqrt_le_sqrt (h a ha)) (Real.sqrt_le_sqrt (h b hb)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The real-valued expected representation function. -/
noncomputable def conv (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, weight p.1 * weight p.2

private lemma prod_weight (a b : ℕ) : weight a * weight b = (arcsine a * arcsine b) * (amp a b) := by
  unfold weight amp; ring

lemma conv_le (n : ℕ) : conv n ≤ Real.log n := by
  unfold conv
  calc
    _ ≤ ∑ p ∈ antidiagonal n, (arcsine p.1 * arcsine p.2) * Real.log n := by
      apply sum_le_sum
      intro p hp
      rw [prod_weight]
      have h : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact mul_le_mul_of_nonneg_left (amp_le (by omega) (by omega)) (mul_nonneg (arcsine_pos _).le (arcsine_pos _).le)
    _ = _ := by rw [← sum_mul, sum_arcsine_mul, one_mul]

/-- Error is bounded by a small tail mass plus a fixed interior variation in `log`. -/
lemma log_sub_conv_le {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    Real.log n - conv n ≤ Real.log k + (8 / Real.sqrt k) * Real.log n := by
  let e (i : ℕ) : ℝ := if i ≤ n/k then Real.log n else 0
  have hterm (a b : ℕ) : Real.log n - amp a b ≤ Real.log k + e a + e b := by
    have hab : 0 ≤ amp a b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hkn := log_nonneg_nat k
    have hnn := log_nonneg_nat n
    by_cases ha : a ≤ n/k <;> by_cases hb : b ≤ n/k
    · simp only [e,ha,hb,if_true]; linarith
    · simp only [e,ha,hb,if_true,if_false]; linarith
    · simp only [e,ha,hb,if_true,if_false]; linarith
    · simp only [e,ha,hb,if_false]; linarith [amp_lower hk hn (lt_of_not_ge ha) (lt_of_not_ge hb)]
  have hLeft : (∑ p ∈ antidiagonal n, (arcsine p.1 * arcsine p.2) * e p.1) = (leftMass n k) * (Real.log n) := by
    rw [leftMass, sum_mul]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.1 ≤ n/k <;> simp [e,hp]
  have hRight : (∑ p ∈ antidiagonal n, (arcsine p.1 * arcsine p.2) * e p.2) = (leftMass n k) * (Real.log n) := by
    rw [← hLeft, ← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ (arcsine p.1*arcsine p.2)*e p.2)]
    apply sum_congr rfl; intro p _; simp only [Prod.snd_swap, Prod.fst_swap]; ring
  calc
    _ = ∑ p ∈ antidiagonal n, (arcsine p.1 * arcsine p.2) * (Real.log n - amp p.1 p.2) := by
      simp only [conv, prod_weight, mul_sub, sum_sub_distrib, ← sum_mul, sum_arcsine_mul, one_mul]
    _ ≤ ∑ p ∈ antidiagonal n, (arcsine p.1 * arcsine p.2) * (Real.log k + e p.1 + e p.2) := by
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hterm ..) (mul_nonneg (arcsine_pos _).le (arcsine_pos _).le)
    _ = Real.log k + 2 * leftMass n k * Real.log n := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_arcsine_mul, one_mul, hLeft,hRight]; ring
    _ ≤ _ := by
      rw [show (8:ℝ) / Real.sqrt k = 2*(4 / Real.sqrt k) by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (leftMass_le hk hn) (show (0:ℝ) ≤ 2 by norm_num)) (log_nonneg_nat n)) _

/-- The normalized convolution of the slowly varying density tends to one. -/
theorem tendsto_conv_log : Tendsto (fun n : ℕ ↦ conv n / Real.log n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₀ := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (8:ℝ))
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop 2).and (h₀.eventually_lt_const (by linarith : (0:ℝ) < ε/2))).exists
  have h₁ := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (Real.log (k:ℝ)))
  filter_upwards [eventually_ge_atTop k, h₁.eventually_lt_const (by linarith : (0:ℝ) < ε/2)] with n hn hn'
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsub := log_sub_conv_le hk hn
  have hlim : (Real.log n - conv n) / Real.log n ≤ (Real.log k / Real.log n) + 8 / Real.sqrt k := by
    rw [div_le_iff₀ hln, add_mul, div_mul_cancel₀ _ hln.ne']
    exact hsub
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hln).mpr (conv_le n))), neg_sub,
      ← div_self hln.ne', ← sub_div]
  apply hlim.trans_lt
  exact (add_lt_add hn' hk').trans_eq (by ring)

end Erdos66.Density
