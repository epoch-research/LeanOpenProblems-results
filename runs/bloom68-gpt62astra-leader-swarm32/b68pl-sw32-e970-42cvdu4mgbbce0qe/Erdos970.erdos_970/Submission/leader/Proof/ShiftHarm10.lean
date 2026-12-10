import Submission.Proof.NaturalMass10

/-!
# Harmonic mass up to a real cutoff, avoiding a finite set of primes

For a subproduct `d`, the mass on multiples is `harmonic ⌊r / d⌋₊ / d`.
Thus its main term contains `-log d` in addition to `log r + γ`. Summing
this term by exact inclusion–exclusion produces the positive prime shift
`∑ p ∈ P, log p / (p - 1)`, even though the lower endpoint is fixed at one.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Diag10

open Finset

/-- Bound the remainder at one real endpoint, relative to Euler's constant. -/
theorem harmonic_endpoint {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    |(harmonic ⌊t⌋₊ : ℝ) - Real.log t - Real.eulerMascheroniConstant| ≤
      (5 / δ) * t ^ (-δ) := by
  have hc : 2 ≤ 5 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  by_cases ht₁ : 1 ≤ t
  · have hn := Nat.floor_pos.mpr ht₁
    have hn' : 0 < (⌊t⌋₊ : ℝ) := by exact_mod_cast hn
    have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊t⌋₊
    have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌊t⌋₊
    simp only [Real.eulerMascheroniSeq] at hlo
    simp only [Real.eulerMascheroniSeq', hn.ne', if_false] at hhi
    have htlo := Real.log_le_log hn' (Nat.floor_le ht.le)
    have hthi := Real.log_le_log ht (Nat.lt_floor_add_one t).le
    have hgap : Real.log ((⌊t⌋₊ : ℝ) + 1) - Real.log ⌊t⌋₊ ≤ (⌊t⌋₊ : ℝ)⁻¹ := calc
      _ = Real.log (((⌊t⌋₊ : ℝ) + 1) / ⌊t⌋₊) := (Real.log_div (by positivity) hn'.ne').symm
      _ ≤ ((⌊t⌋₊ : ℝ) + 1) / ⌊t⌋₊ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp; ring
    calc
      _ ≤ (⌊t⌋₊ : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ 2 * t⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hn' ht]
        linarith [Nat.div_two_lt_floor ht₁]
      _ ≤ 2 * t ^ (-δ) := by
        rw [← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith))
          (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)
  · have htlt := lt_of_not_ge ht₁
    simp only [Nat.floor_eq_zero.mpr htlt, harmonic_zero, Rat.cast_zero, zero_sub]
    have hp : 1 ≤ t ^ (-δ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht htlt.le (neg_nonpos.mpr hδ.le)
    have hlog := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hδ
    rw [Real.log_inv, ← Real.rpow_neg_eq_inv_rpow] at hlog
    have hlarge : 1 ≤ (5 / δ) * t ^ (-δ) := by
      simpa using mul_le_mul (show (1 : ℝ) ≤ 5 / δ by linarith) hp zero_le_one (by positivity)
    have hmajor : t ^ (-δ) / δ ≤ (5 / δ) * t ^ (-δ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    exact abs_le.mpr
      ⟨by linarith [Real.log_nonpos ht.le htlt.le, Real.eulerMascheroniConstant_lt_two_thirds],
       by linarith [Real.one_half_lt_eulerMascheroniConstant]⟩

/-- Exact reciprocal mass of the positive multiples of `d` up to a real cutoff. -/
theorem sum_multiples_eq_harmonic (r : ℝ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Icc 1 ⌊r⌋₊ with d ∣ n, (n : ℝ)⁻¹) = (harmonic ⌊r / d⌋₊ : ℝ) / d := by
  have hset : (Icc 1 ⌊r⌋₊).filter (d ∣ ·) =
      (Icc 1 ⌊r / d⌋₊).image (fun m : ℕ ↦ m * d) := by
    rw [Nat.floor_div_natCast]
    ext n
    simp only [mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hn, hnr⟩, hdvd⟩
      exact ⟨n / d, ⟨Nat.div_pos (Nat.le_of_dvd hn hdvd) hd,
        (Nat.div_mul_cancel hdvd).le.trans hnr⟩, Nat.div_mul_cancel hdvd⟩
    · rintro ⟨m, ⟨hm, hmr⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hm hd, hmr⟩, Nat.dvd_mul_left d m⟩
  rw [hset, sum_image (fun _ _ _ _ h ↦ Nat.mul_right_cancel hd h), harmonic_eq_sum_Icc,
    Rat.cast_sum, sum_div]
  simp only [Nat.cast_mul, mul_inv, div_eq_mul_inv, Rat.cast_inv, Rat.cast_natCast]

/-- The one-endpoint estimate for a single divisor; no assumption `d ≤ r` is needed. -/
theorem shift_multiple_harmonic {r δ : ℝ} {d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    |(∑ n ∈ Icc 1 ⌊r⌋₊ with d ∣ n, (n : ℝ)⁻¹) -
      (Real.log r + Real.eulerMascheroniConstant - Real.log d) / d| ≤
      (5 / δ) * r ^ (-δ) * (d : ℝ) ^ (-1 + δ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog : Real.log r + Real.eulerMascheroniConstant - Real.log d =
      Real.log (r / d) + Real.eulerMascheroniConstant := by rw [Real.log_div hr.ne' hd'.ne']; ring
  rw [sum_multiples_eq_harmonic r hd, ← sub_div, hlog, sub_add_eq_sub_sub, abs_div, abs_of_pos hd']
  calc
    _ ≤ (5 / δ) * (r / d) ^ (-δ) / d :=
      div_le_div_of_nonneg_right (harmonic_endpoint (div_pos hr hd') hδ hδ₁) hd'.le
    _ = _ := by
      rw [Real.div_rpow hr.le hd'.le, Real.rpow_neg hd'.le δ, div_inv_eq_mul,
        show -1 + δ = δ - 1 by ring, Real.rpow_sub_one hd'.ne']
      ring

private noncomputable def ieTerm (A : ℝ) (s : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ s.card * ((A - Real.log (∏ p ∈ s, (p : ℝ))) / (∏ p ∈ s, (p : ℝ)))

/-- The signed subset main term, for an arbitrary additive constant `A`.
Only `p > 1`, not primality, is needed for this finite Euler-product identity. -/
theorem shift_euler_main (P : Finset ℕ) (A : ℝ) (hP : ∀ p ∈ P, 1 < p) :
    (∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
      ((A - Real.log (∏ p ∈ s, (p : ℝ))) / (∏ p ∈ s, (p : ℝ)))) =
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * (A + ∑ p ∈ P, Real.log p / ((p : ℝ) - 1)) := by
  classical
  change (∑ s ∈ P.powerset, ieTerm A s) = _
  induction P using Finset.induction_on generalizing A with
  | empty => simp [ieTerm]
  | @insert p P hp ih =>
    have h₁ : 1 < (p : ℝ) := by exact_mod_cast hP p (mem_insert_self ..)
    have h₀ : 0 < (p : ℝ) := zero_lt_one.trans h₁
    have hQ : ∀ q ∈ P, 1 < q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have insert_term (s : Finset ℕ) (hs : s ∈ P.powerset) :
        ieTerm A (insert p s) = -(p : ℝ)⁻¹ * ieTerm (A - Real.log p) s := by
      have hps : p ∉ s := fun h ↦ hp (mem_powerset.mp hs h)
      have hd : 0 < ∏ q ∈ s, (q : ℝ) := prod_pos fun q hq ↦ by
        exact_mod_cast (Nat.zero_lt_one.trans (hQ q (mem_powerset.mp hs hq)))
      simp only [ieTerm, card_insert_of_notMem hps, pow_succ, prod_insert hps,
        Real.log_mul h₀.ne' hd.ne', div_eq_mul_inv, mul_inv]
      ring
    rw [sum_powerset_insert hp, sum_congr rfl insert_term, ← mul_sum, ih A hQ,
      ih (A - Real.log p) hQ, prod_insert hp, sum_insert hp]
    field_simp [h₀.ne', (sub_pos.mpr h₁).ne']
    ring

/-- The shifted harmonic estimate with the actual finite error product, without a
prime cutoff or an asymptotic restriction on `r`. -/
theorem shift_harmonic_prod (P : Finset ℕ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hP : ∀ p ∈ P, Nat.Prime p) :
    |(∑ n ∈ Icc 1 ⌊r⌋₊ with ∀ p ∈ P, ¬p ∣ n, (n : ℝ)⁻¹) -
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) *
        (Real.log r + Real.eulerMascheroniConstant + ∑ p ∈ P, Real.log p / ((p : ℝ) - 1))| ≤
      (5 / δ) * r ^ (-δ) * (∏ p ∈ P, (1 + (p : ℝ) ^ (-1 + δ))) := by
  classical
  let d (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
  let A := Real.log r + Real.eulerMascheroniConstant
  let mass (s : Finset ℕ) := ∑ n ∈ Icc 1 ⌊r⌋₊ with d s ∣ n, (n : ℝ)⁻¹
  have main : (∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * ((A - Real.log (d s)) / d s)) =
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * (A + ∑ p ∈ P, Real.log p / ((p : ℝ) - 1)) := by
    simpa only [d, Nat.cast_prod] using shift_euler_main P A (fun p hp ↦ (hP p hp).one_lt)
  rw [Erdos970.Long10.rough_sum_eq P (Icc 1 ⌊r⌋₊) hP (fun n ↦ (n : ℝ)⁻¹), ← main,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ P.powerset, |(-1 : ℝ) ^ s.card * mass s -
        (-1 : ℝ) ^ s.card * ((A - Real.log (d s)) / d s)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset, (5 / δ) * r ^ (-δ) * (d s : ℝ) ^ (-1 + δ) := by
      refine sum_le_sum fun s hs ↦ ?_
      rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
      exact shift_multiple_harmonic hr (d := d s)
        (prod_pos fun p hp ↦ (hP p (mem_powerset.mp hs hp)).pos) hδ hδ₁
    _ = _ := by
      rw [prod_one_add, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      simp only [d, Nat.cast_prod]
      rw [Real.finsetProd_rpow s (fun p : ℕ ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p)]

/-- The harmonic mass up to `r` avoiding any palette of primes at most `W`, with its
Euler–Mascheroni constant, finite prime shift, and explicit uniform error. -/
theorem shift_harmonic (P : Finset ℕ) {r W δ : ℝ} (hr : 0 < r) (hW : 1 ≤ W)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hP : ∀ p ∈ P, Nat.Prime p ∧ (p : ℝ) ≤ W) :
    |(∑ n ∈ Icc 1 ⌊r⌋₊ with ∀ p ∈ P, ¬p ∣ n, (n : ℝ)⁻¹) -
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) *
        (Real.log r + Real.eulerMascheroniConstant + ∑ p ∈ P, Real.log p / ((p : ℝ) - 1))| ≤
      (5 / δ) * r ^ (-δ) * Real.exp (W ^ δ * (1 + Real.log W)) :=
  (shift_harmonic_prod P hr hδ hδ₁ fun p hp ↦ (hP p hp).1).trans <|
    mul_le_mul_of_nonneg_left (Erdos970.Long10.euler_error P hW
      (fun p hp ↦ ⟨(hP p hp).1.pos, (hP p hp).2⟩) hδ.le) (by positivity)

end Erdos970.Diag10
