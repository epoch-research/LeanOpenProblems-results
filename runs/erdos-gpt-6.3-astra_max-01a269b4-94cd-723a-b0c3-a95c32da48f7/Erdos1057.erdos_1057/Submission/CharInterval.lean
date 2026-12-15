import Submission.Moment

/-! Interval estimates for Dirichlet characters by inclusion-exclusion at the level. -/

namespace Erdos1057

open Finset DirichletCharacter
open scoped ArithmeticFunction.Moebius

private lemma interval_moebius {m : ℕ} [NeZero m] (n : ℕ) :
    (∑ d ∈ m.divisors with d ∣ n, (μ d : ℂ)) = if m.Coprime n then 1 else 0 := by
  have h : m.divisors.filter (· ∣ n) = (m.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, NeZero.ne m,
      (Nat.gcd_pos_of_pos_left n (NeZero.pos m)).ne']
  rw [h]
  change (∑ d ∈ (m.gcd n).divisors, (μ : ArithmeticFunction ℂ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Expand the coprimality restriction and parameterize the multiples of each `d` by `d * i`. -/
private lemma coprime_interval {m : ℕ} [NeZero m] (f : ℕ → ℂ) (A : ℕ) :
    (∑ n ∈ Ico 1 (A + 1) with m.Coprime n, f n) =
      ∑ d ∈ m.divisors, (μ d : ℂ) * ∑ i ∈ Ico 1 (A / d + 1), f (d * i) := by
  have he (n : ℕ) : (if m.Coprime n then f n else 0) =
      ∑ d ∈ m.divisors, if d ∣ n then (μ d : ℂ) * f n else 0 := by
    rw [← sum_filter, ← sum_mul, interval_moebius, ite_mul, one_mul, zero_mul]
  rw [sum_filter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd₀ := Nat.pos_of_mem_divisors hd
  rw [← sum_filter, mul_sum]
  refine sum_bij' (fun n _ ↦ n / d) (fun i _ ↦ d * i) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdv⟩ := mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hdv) hd₀,
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ h₂))⟩
  · intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hd₀ h₁, ?_⟩, dvd_mul_right ..⟩
    rw [mul_comm]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₀).mp (Nat.le_of_lt_succ h₂))
  · exact fun _ hn ↦ Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun i _ ↦ Nat.mul_div_cancel_left i hd₀
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private lemma interval_on_units {m : ℕ} (χ : DirichletCharacter ℂ m) (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, IsUnit (n : ZMod m) → χ n = f n) (A : ℕ) :
    (∑ n ∈ Ico 1 (A + 1), χ n) = ∑ n ∈ Ico 1 (A + 1) with m.Coprime n, f n := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  have hu : IsUnit (n : ZMod m) ↔ m.Coprime n :=
    (ZMod.isUnit_iff_coprime n m).trans Nat.coprime_comm
  split
  · exact hf n (hu.mpr ‹_›)
  · exact χ.map_nonunit (mt hu.mp ‹_›)

private lemma interval_norm_moebius (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

/-- Each divisor contributes at most one period of the primitive character. -/
theorem char_interval {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (h : χ ≠ 1) (A : ℕ) :
    ‖∑ n ∈ Ico 1 (A + 1), χ n‖ ≤ (χ.conductor : ℝ) * m.divisors.card := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply h
    rw [← χ.changeLevel_primitiveCharacter, he, changeLevel_one]
  have hf (n : ℕ) (hu : IsUnit (n : ZMod m)) : χ n = χ.primitiveCharacter n := by
    have he := χ.primitiveCharacter.changeLevel_eq_cast_of_dvd χ.conductor_dvd_level hu.unit
    rwa [changeLevel_primitiveCharacter, IsUnit.unit_spec,
      ZMod.cast_natCast χ.conductor_dvd_level] at he
  rw [interval_on_units χ (fun n ↦ χ.primitiveCharacter n) hf, coprime_interval]
  calc
    _ ≤ ∑ _d ∈ m.divisors, (χ.conductor : ℝ) := by
      refine norm_sum_le_of_le _ fun d _ ↦ ?_
      simp only [Nat.cast_mul, map_mul, ← mul_sum, norm_mul]
      refine (mul_le_of_le_one_left (by positivity) (interval_norm_moebius d)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one d)).trans
        (moment_char_bound _ hp _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma interval_coprime_card {m : ℕ} [NeZero m] (A : ℕ) :
    (#{n ∈ Ico 1 (A + 1) | m.Coprime n} : ℂ) =
      ∑ d ∈ m.divisors, (μ d : ℂ) * ↑(A / d) := by
  simpa only [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel, mul_one] using
    coprime_interval (m := m) (fun _ ↦ 1) A

/-- Compute the density by applying the same formula to a complete interval. -/
private lemma interval_density (m : ℕ) [NeZero m] :
    (m.totient : ℂ) / m = ∑ d ∈ m.divisors, (μ d : ℂ) / d := by
  have hc : #{n ∈ Ico 1 (m + 1) | m.Coprime n} = m.totient := by
    rw [add_comm m, Nat.filter_coprime_Ico_eq_totient]
  rw [← hc, interval_coprime_card, Finset.sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), ← mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma interval_div_error (A d : ℕ) :
    ‖((A / d : ℕ) : ℂ) - (A : ℂ) / d‖ ≤ 1 := by
  have h := Nat.lt_floor_add_one ((A : ℝ) / d)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  rw [norm_sub_rev, ← Complex.ofReal_natCast A, ← Complex.ofReal_natCast d,
    ← Complex.ofReal_natCast (A / d), ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
  linarith

/-- For the principal character only the rounding errors in counting multiples remain. -/
theorem principal_interval {m : ℕ} [NeZero m] (A : ℕ) :
    ‖(∑ n ∈ Ico 1 (A + 1), (1 : DirichletCharacter ℂ m) n) - (A : ℂ) * m.totient / m‖ ≤
      (2 : ℝ) * m.divisors.card := by
  rw [interval_on_units _ (fun _ ↦ 1) (fun _ hu ↦ MulChar.one_apply hu),
    sum_const, nsmul_eq_mul, mul_one, interval_coprime_card, mul_div_assoc,
    interval_density, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun d _ ↦ ?_
      rw [show (A : ℂ) * ((μ d : ℂ) / d) = (μ d : ℂ) * ((A : ℂ) / d) by ring,
        ← mul_sub, norm_mul]
      exact mul_le_one₀ (interval_norm_moebius d) (norm_nonneg _) (interval_div_error A d)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one, two_mul]; simp

end Erdos1057
