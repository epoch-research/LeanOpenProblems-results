import FormalConjecturesUtil

/-!
# Totient weights for conductor sums

Elementary, finite estimates. The logarithm is `Real.log`; the constant in
both the individual estimate and the summed estimate is the explicit `2`.

* `div_totient_le_one_add_two_log` follows from the integral Euler-product
  bound `le_card_add_one_mul_totient`.
* `sum_dvd_one_div_totient_le` bounds the `q ∣ v*d` row by `2 L² / q`,
  with `L = 1 + log (Y + 2)`, by comparison with a harmonic sum.
* `sum_divisor_tail_le` sums that row estimate against a nonnegative `F`.
  Neither squarefreeness nor any coprimality hypothesis is used.
-/

namespace BVMultiplicity30

open Finset

/-- Insert the largest element `a`. If there are already `k` elements, then
`a ≥ k + 2`, so `a * (k + 1) ≤ (k + 2) * (a - 1)`. This is the
cross-multiplied telescoping estimate, requiring no primality assumption. -/
private theorem prod_le_card_mul_prod_pred (s : Finset ℕ) :
    (∀ a ∈ s, 2 ≤ a) →
    (∏ a ∈ s, a) ≤ (s.card + 1) * ∏ a ∈ s, (a - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    intro h
    have ha : 2 ≤ a := h a (mem_insert_self ..)
    have hs : ∀ b ∈ s, 2 ≤ b := fun b hb ↦ h b (mem_insert_of_mem hb)
    have hsub : s ⊆ Ico 2 a := fun b hb ↦ mem_Ico.mpr ⟨hs b hb, hmax b hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hk : s.card + 1 ≤ a - 1 := by omega
    have hstep : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
      cases a with
      | zero => omega
      | succ b =>
        simp only [Nat.succ_sub_one] at hk ⊢
        nlinarith only [hk]
    have ha' : a ∉ s := fun hmem ↦ lt_irrefl _ (hmax a hmem)
    rw [prod_insert ha', card_insert_of_notMem ha', prod_insert ha']
    calc
      _ ≤ a * ((s.card + 1) * ∏ b ∈ s, (b - 1)) := Nat.mul_le_mul_left _ (ih hs)
      _ = (a * (s.card + 1)) * ∏ b ∈ s, (b - 1) := by ac_rfl
      _ ≤ ((s.card + 1 + 1) * (a - 1)) * ∏ b ∈ s, (b - 1) := Nat.mul_le_mul_right _ hstep
      _ = _ := by ac_rfl

/-- Integral form of the Euler-product estimate `n / φ(n) ≤ ω(n) + 1`. -/
theorem le_card_add_one_mul_totient (n : ℕ) : n ≤ (n.primeFactors.card + 1) * n.totient := by
  have h := prod_le_card_mul_prod_pred n.primeFactors fun _ hp ↦
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hp : 0 < ∏ p ∈ n.primeFactors, (p - 1) := prod_pos fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    n * (∏ p ∈ n.primeFactors, (p - 1)) = n.totient * ∏ p ∈ n.primeFactors, p :=
      (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

/-- A convenient real version at positive `n`. -/
theorem div_totient_le_card_add_one {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ (n.primeFactors.card : ℝ) + 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn) : (0 : ℝ) < n.totient)).mpr
  exact_mod_cast le_card_add_one_mul_totient n

/-- `2 ^ ω(n) ≤ n`, hence `ω(n) ≤ 2 log n`. -/
private theorem omega_le_two_log {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log n := by
  have hpow : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog := Real.le_log_of_pow_le (x := 2) (y := (n : ℝ)) (by norm_num)
    (show (2 : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast hpow)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  linarith only [hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

/-- A crude logarithmic bound, including `n = 1`. -/
theorem div_totient_le_one_add_two_log {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 1 + 2 * Real.log n := by
  linarith only [div_totient_le_card_add_one hn, omega_le_two_log hn]

/-- The shifted logarithmic majorant with explicit constant `2`. -/
theorem div_totient_le_log {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr hn : (0 : ℝ) < n) (le_add_of_nonneg_right zero_le_one)
  linarith only [div_totient_le_one_add_two_log hn, hl]

/-- In a fixed `q` row the quotients `v*d/q` are distinct, positive, and at
most `v*D/q`. No coprimality of `v` and `q` is needed. -/
theorem sum_dvd_recip_le_harmonic {v : ℕ} (hv : 0 < v) (D q : ℕ) :
    (∑ d ∈ Icc 1 D with q ∣ v * d, (1 : ℝ) / (v * d : ℕ)) ≤
      (harmonic (v * D / q) : ℝ) / q := by
  let s := (Icc 1 D).filter fun d ↦ q ∣ v * d
  let f (d : ℕ) := v * d / q
  have hfac (d : ℕ) (hd : d ∈ s) : q * f d = v * d := Nat.mul_div_cancel' (mem_filter.mp hd).2
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro a ha b hb heq
    apply Nat.mul_left_cancel hv
    rw [← hfac a ha, ← hfac b hb, heq]
  have him : s.image f ⊆ Icc 1 (v * D / q) := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hpos := Nat.mul_pos hv hd1
    have hdvd := (mem_filter.mp hd).2
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_dvd_of_pos hdvd hpos),
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hdD)⟩
  change (∑ d ∈ s, (1 : ℝ) / (v * d : ℕ)) ≤ _
  calc
    _ = (∑ d ∈ s, (f d : ℝ)⁻¹) / q := by
      rw [sum_div]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [← hfac d hd, Nat.cast_mul, one_div, mul_inv_rev, div_eq_mul_inv]
    _ = (∑ t ∈ s.image f, (t : ℝ)⁻¹) / q := by rw [sum_image hinj]
    _ ≤ (∑ t ∈ Icc 1 (v * D / q), (t : ℝ)⁻¹) / q :=
      div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg him fun _ _ _ ↦ by positivity)
        (Nat.cast_nonneg _)
    _ = _ := by simp [harmonic_eq_sum_Icc]

private theorem log_nat_le_shift {n Y : ℕ} (hle : n ≤ Y) :
    Real.log n ≤ Real.log ((Y : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Y])
  · exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hle).trans (by linarith))

/-- A pointwise majorant uniform up to `Y`. -/
theorem one_div_totient_le {n Y : ℕ} (hn : 0 < n) (hle : n ≤ Y) :
    (1 : ℝ) / n.totient ≤ 2 * (1 + Real.log ((Y : ℝ) + 2)) * (1 / n) := by
  have h : (n : ℝ) / n.totient ≤ 2 * (1 + Real.log ((Y : ℝ) + 2)) := by
    linarith only [div_totient_le_one_add_two_log hn, log_nat_le_shift hle]
  calc
    _ = ((n : ℝ) / n.totient) * (1 / n) := by
      rw [mul_one_div, div_right_comm, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- Fixed-conductor estimate with no restrictions on `q` or `D`. -/
theorem sum_dvd_one_div_totient_le {v D Y : ℕ} (hv : 0 < v) (hsize : v * D ≤ Y) (q : ℕ) :
    (∑ d ∈ Icc 1 D with q ∣ v * d, (1 : ℝ) / (v * d).totient) ≤
      2 * (1 + Real.log ((Y : ℝ) + 2)) ^ 2 / q := by
  let L := 1 + Real.log ((Y : ℝ) + 2)
  have hL : 0 ≤ L := add_nonneg zero_le_one <| Real.log_nonneg <| by
    linarith only [Nat.cast_nonneg (α := ℝ) Y]
  have hh : (harmonic (v * D / q) : ℝ) ≤ L := (harmonic_le_one_add_log _).trans
    (add_le_add_right (log_nat_le_shift ((Nat.div_le_self ..).trans hsize)) _)
  calc
    _ ≤ ∑ d ∈ Icc 1 D with q ∣ v * d, 2 * L * ((1 : ℝ) / (v * d : ℕ)) := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd1, hdD⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact one_div_totient_le (Nat.mul_pos hv hd1) ((Nat.mul_le_mul_left _ hdD).trans hsize)
    _ = (2 * L) * ∑ d ∈ Icc 1 D with q ∣ v * d, (1 : ℝ) / (v * d : ℕ) := by rw [mul_sum]
    _ ≤ (2 * L) * ((harmonic (v * D / q) : ℝ) / q) :=
      mul_le_mul_of_nonneg_left (sum_dvd_recip_le_harmonic hv D q) (by positivity)
    _ ≤ (2 * L) * (L / q) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * L ^ 2 / q := by ring

/-- Exact finite rearrangement before estimating the weights. Both functions
may be signed here. The outer modulus `v*d` occurs once for each `d`. -/
theorem sum_divisor_tail_eq {v : ℕ} (hv : 0 < v) (D H : ℕ) (w F : ℕ → ℝ) :
    (∑ d ∈ Icc 1 D, w d * ∑ q ∈ (v * d).divisors with H < q, F q) =
      ∑ q ∈ Ioc H (v * D), (∑ d ∈ Icc 1 D with q ∣ v * d, w d) * F q := by
  have hrow (d : ℕ) (hd : d ∈ Icc 1 D) :
      (v * d).divisors.filter (H < ·) = (Ioc H (v * D)).filter (fun q ↦ q ∣ v * d) := by
    ext q
    have hpos := Nat.mul_pos hv (mem_Icc.mp hd).1
    have hle := Nat.mul_le_mul_left v (mem_Icc.mp hd).2
    constructor
    · intro h
      obtain ⟨hm, hH⟩ := mem_filter.mp h
      have hdvd := (Nat.mem_divisors.mp hm).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hH, (Nat.le_of_dvd hpos hdvd).trans hle⟩, hdvd⟩
    · intro h
      obtain ⟨hm, hdvd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hpos.ne'⟩, (mem_Ioc.mp hm).1⟩
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ q ∈ Ioc H (v * D), if q ∣ v * d then w d * F q else 0 := by
      refine sum_congr rfl fun d hd ↦ ?_
      rw [hrow d hd, sum_filter, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by rw [sum_comm]; simp only [sum_filter, sum_mul, ite_mul, zero_mul]

/-- Arithmetic conductor summation. The factor `1/q` occurs exactly once on
the right; the conductor numerator `F q` on the left is unnormalized. -/
theorem sum_divisor_tail_le {v D Y : ℕ} (hv : 0 < v) (hsize : v * D ≤ Y)
    (H : ℕ) (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ d ∈ Icc 1 D, (1 / ((v * d).totient : ℝ)) *
      ∑ q ∈ (v * d).divisors with H < q, F q) ≤
      2 * (1 + Real.log ((Y : ℝ) + 2)) ^ 2 * ∑ q ∈ Ioc H (v * D), F q / q := by
  rw [sum_divisor_tail_eq hv D H (fun d ↦ 1 / ((v * d).totient : ℝ)) F, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  calc
    _ ≤ (2 * (1 + Real.log ((Y : ℝ) + 2)) ^ 2 / q) * F q :=
      mul_le_mul_of_nonneg_right (sum_dvd_one_div_totient_le hv hsize q) (hF q)
    _ = _ := by ring

/-- Division form, for modulus-wise errors whose entire numerator is divided by `φ(v*d)`. -/
theorem sum_divisor_tail_div_totient_le {v D Y : ℕ} (hv : 0 < v) (hsize : v * D ≤ Y)
    (H : ℕ) (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ d ∈ Icc 1 D, (∑ q ∈ (v * d).divisors with H < q, F q) / ((v * d).totient : ℝ)) ≤
      2 * (1 + Real.log ((Y : ℝ) + 2)) ^ 2 * ∑ q ∈ Ioc H (v * D), F q / q := by
  simpa only [one_div_mul_eq_div] using sum_divisor_tail_le hv hsize H F hF

/-- Principal weights retain a factor `1/v`: use the fixed-conductor bound with `q = v`. -/
theorem sum_one_div_totient_le {v D Y : ℕ} (hv : 0 < v) (hsize : v * D ≤ Y) :
    (∑ d ∈ Icc 1 D, (1 : ℝ) / (v * d).totient) ≤ 2 * (1 + Real.log ((Y : ℝ) + 2)) ^ 2 / v := by
  simpa using sum_dvd_one_div_totient_le hv hsize v

end BVMultiplicity30
