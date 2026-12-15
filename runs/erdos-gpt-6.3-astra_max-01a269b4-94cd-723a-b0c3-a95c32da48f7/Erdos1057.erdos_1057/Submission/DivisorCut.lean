import Submission.ShiftCut
import Submission.CharInterval

/-! Twisted hyperbolic cuts with a truncated divisor sum as the second label. -/

namespace Erdos1057
open Finset DirichletCharacter

noncomputable def divisorLabel (J : ℕ) (u : ℕ → ℂ) (b : ℕ) : ℂ :=
  ∑ e ∈ Ico 1 (J + 1), if e ∣ b then u e else 0

noncomputable def admissibleMass (A d : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ a ∈ Ico 1 (A + 1), if Nat.Coprime a d then f a / (a : ℂ) else 0

noncomputable def labelNorm (A : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ a ∈ Ico 1 (A + 1), ‖f a‖

private lemma sum_cut_multiples {a e B H : ℕ} (ha : 0 < a) (he : 0 < e)
    (hB : H ≤ a * B) (v : ℕ → ℂ) :
    (∑ b ∈ Ico 1 (B + 1) with a * b ≤ H - 1 ∧ e ∣ b, v b) =
      ∑ t ∈ Ico 1 ((H - 1) / (a * e) + 1), v (e * t) := by
  symm
  refine sum_bij (fun t _ => e * t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨ht, hu⟩ := mem_Ico.mp ht
    have hb : a * (e * t) ≤ H - 1 := by
      rw [← mul_assoc, mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos ha he)).mp (Nat.le_of_lt_succ hu)
    have hle : e * t ≤ B :=
      Nat.le_of_mul_le_mul_left (hb.trans ((Nat.sub_le _ _).trans hB)) ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos he ht, Nat.lt_succ_of_le hle⟩,
      hb, dvd_mul_right ..⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he h
  · intro b hb
    obtain ⟨hb, h, t, rfl⟩ := mem_filter.mp hb
    refine ⟨t, mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left (mem_Ico.mp hb).1, ?_⟩, rfl⟩
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.mul_pos ha he), mul_comm, mul_assoc]
    exact h

/-- On the support of `f`, the hyperbolic cutoff already implies `b ≤ B`.
Writing `b = e * t` therefore leaves an entire initial interval in `t`. -/
theorem twistCut_divisorLabel {d : ℕ} (A B H J : ℕ) (f u : ℕ → ℂ)
    (hf : ∀ a ∈ Ico 1 (A + 1), f a ≠ 0 → H ≤ a * B) (χ : DirichletCharacter ℂ d) :
    twistCut A B H f (divisorLabel J u) χ =
      ∑ a ∈ Ico 1 (A + 1), ∑ e ∈ Ico 1 (J + 1),
        f a * χ a * (u e * χ e) * ∑ t ∈ Ico 1 ((H - 1) / (a * e) + 1), χ t := by
  unfold twistCut boxCut
  refine sum_congr rfl fun a ha => ?_
  by_cases h : f a = 0
  · simp [h]
  rw [← sum_filter]
  simp only [divisorLabel, sum_mul, mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter, filter_filter, sum_cut_multiples (mem_Ico.mp ha).1 (mem_Ico.mp he).1
    (hf a ha h)]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_mul, map_mul]
  ring

/-- The endpoint `(H - 1) / n` differs from the real endpoint `H / n` by at most one,
including when `H = 0`. -/
private lemma divisor_endpoint (H n : ℕ) (hn : 0 < n) :
    ‖(((H - 1) / n : ℕ) : ℂ) - (H : ℂ) / n‖ ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hlo : (((H - 1) / n : ℕ) : ℝ) ≤ (H : ℝ) / n := by
    rw [le_div_iff₀ hn']
    exact_mod_cast (Nat.div_mul_le_self (H - 1) n).trans (Nat.sub_le H 1)
  have hhi : (H : ℝ) / n ≤ (((H - 1) / n : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hn']
    have h : H - 1 < ((H - 1) / n + 1) * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    exact_mod_cast (show H ≤ ((H - 1) / n + 1) * n by omega)
  rw [norm_sub_rev, ← Complex.ofReal_natCast H, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_natCast ((H - 1) / n), ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact sub_le_iff_le_add'.mpr hhi

private lemma divisor_interval {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (H n : ℕ) (hn : 0 < n) :
    ‖(∑ t ∈ Ico 1 ((H - 1) / n + 1), χ t) -
      (if χ.conductor = 1 then (H : ℂ) / n * d.totient / d else 0)‖ ≤
      4 * (χ.conductor : ℝ) * d.divisors.card := by
  by_cases h : χ.conductor = 1
  · rw [if_pos h, h, Nat.cast_one, mul_one]
    have hχ : χ = 1 := eq_one_iff_conductor_eq_one.mpr h
    subst χ
    let N := (H - 1) / n
    have ht : ‖(d.totient : ℂ) / d‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
        div_le_one (Nat.cast_pos.mpr (NeZero.pos d))]
      exact_mod_cast Nat.totient_le d
    have hr : ‖(N : ℂ) * d.totient / d - (H : ℂ) / n * d.totient / d‖ ≤ 1 := by
      rw [mul_div_assoc, mul_div_assoc ((H : ℂ) / n), ← sub_mul, norm_mul]
      exact mul_le_one₀ (divisor_endpoint H n hn) (norm_nonneg _) ht
    have hc : (1 : ℝ) ≤ d.divisors.card := by
      exact_mod_cast (show 1 ≤ d.divisors.card from
        card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne d)⟩)
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((N : ℂ) * d.totient / d) _).trans ?_
    exact (add_le_add (principal_interval (m := d) N) hr).trans (by linarith only [hc])
  · rw [if_neg h, sub_zero, mul_assoc]
    have hχ : χ ≠ 1 := mt eq_one_iff_conductor_eq_one.mp h
    exact (char_interval χ hχ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

private lemma admissibleMass_eq (A d : ℕ) (f : ℕ → ℂ) :
    admissibleMass A d f =
      ∑ a ∈ Ico 1 (A + 1), f a * (1 : DirichletCharacter ℂ d) a / a := by
  unfold admissibleMass
  refine sum_congr rfl fun a _ => ?_
  by_cases h : Nat.Coprime a d
  · rw [if_pos h, MulChar.one_apply ((ZMod.isUnit_iff_coprime a d).mpr h), mul_one]
  · rw [if_neg h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime a d).mp h),
      mul_zero, zero_div]

private lemma divisor_main {d : ℕ} [NeZero d] (A H J : ℕ) (f u : ℕ → ℂ)
    (χ : DirichletCharacter ℂ d) :
    (if χ.conductor = 1 then ((H : ℂ) * d.totient / d) * admissibleMass A d f *
      admissibleMass J d u else 0) =
      ∑ a ∈ Ico 1 (A + 1), ∑ e ∈ Ico 1 (J + 1), f a * χ a * (u e * χ e) *
        (if χ.conductor = 1 then (H : ℂ) / ↑(a * e) * d.totient / d else 0) := by
  by_cases h : χ.conductor = 1
  · have hχ : χ = 1 := eq_one_iff_conductor_eq_one.mpr h
    subst χ
    rw [if_pos h, admissibleMass_eq, admissibleMass_eq, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [if_pos h, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [h]

/-- The twisted divisor cut has a density term only for the principal character. -/
theorem twist_divisor {d : ℕ} [NeZero d] (A B H J : ℕ) (f u : ℕ → ℂ)
    (hf : ∀ a ∈ Ico 1 (A + 1), f a ≠ 0 → H ≤ a * B) (χ : DirichletCharacter ℂ d) :
    ‖twistCut A B H f (divisorLabel J u) χ -
      (if χ.conductor = 1 then ((H : ℂ) * d.totient / d) * admissibleMass A d f *
        admissibleMass J d u else 0)‖ ≤
      4 * (χ.conductor : ℝ) * d.divisors.card * labelNorm A f * labelNorm J u := by
  have hw (z : ℂ) (n : ℕ) : ‖z * χ n‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  rw [twistCut_divisorLabel A B H J f u hf χ, divisor_main, ← sum_sub_distrib]
  conv_rhs => rw [labelNorm, labelNorm, mul_assoc, sum_mul, mul_sum]
  refine norm_sum_le_of_le _ fun a ha => ?_
  rw [← sum_sub_distrib]
  conv_rhs => rw [mul_sum, mul_sum]
  refine norm_sum_le_of_le _ fun e he => ?_
  rw [← mul_sub, norm_mul, norm_mul]
  conv_rhs => rw [mul_comm]
  have hae : 0 < a * e := Nat.mul_pos (mem_Ico.mp ha).1 (mem_Ico.mp he).1
  exact mul_le_mul (mul_le_mul (hw _ _) (hw _ _) (norm_nonneg _) (norm_nonneg _))
    (divisor_interval χ H _ hae) (norm_nonneg _) (by positivity)

end Erdos1057
