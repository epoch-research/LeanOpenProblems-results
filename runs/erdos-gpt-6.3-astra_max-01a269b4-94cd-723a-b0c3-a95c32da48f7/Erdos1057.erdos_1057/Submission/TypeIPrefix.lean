import Submission.Bilinear
import Submission.Prefix

namespace Erdos1057
open Finset ArithmeticFunction

private theorem typeI_log_mono : Monotone (fun n : ℕ => Real.log n) := by
  intro m n h
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

/-- Exchange the divisor and prefix sums. Only divisors at most `X` need a
coefficient bound, even if the support cutoff `D` is larger. -/
private theorem typeI_divisor_prefix {D X : ℕ} {w : ℕ → ℝ} {E B : ℝ}
    (hp : PrefixEstimate D X (fun n => (w n : ℂ)) E)
    (b : ℕ → ℝ) (hB : 0 ≤ B) (hb : ∀ d ≤ X, |b d| ≤ B)
    (hs : ∀ d, D < d → b d = 0) (H : ℕ) (hH : H ≤ X) :
    |∑ z ∈ range (H+1), (w z - 1) * ∑ d ∈ z.divisors, b d| ≤ B * E := by
  let R (d : ℕ) := ∑ z ∈ Ico 1 (H+1), if d ∣ z then w z - 1 else 0
  have hR (d : ℕ) : ‖prefixError (fun n => (w n : ℂ)) d H‖ = |R d| := by
    have he : prefixError (fun n => (w n : ℂ)) d H = (R d : ℂ) := by
      unfold prefixError R
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun z _ => ?_
      split <;> simp
    rw [he, Complex.norm_real, Real.norm_eq_abs]
  have heq : (∑ z ∈ range (H+1), (w z - 1) * ∑ d ∈ z.divisors, b d) =
      ∑ d ∈ Ico 1 (D+1), b d * R d := by
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ H+1 from Nat.succ_pos H), sum_range_one]
    simp only [Nat.divisors_zero, sum_empty, mul_zero, zero_add, R, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    have hz0 : 0 < z := (mem_Ico.mp hz).1
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro d hd hout
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [mem_Ico] at hout
      rw [hs d (by omega), mul_zero]
    · intro d _ hout
      have hnd : ¬d ∣ z := fun h => hout (Nat.mem_divisors.mpr ⟨h, hz0.ne'⟩)
      rw [if_neg hnd, mul_zero]
    · intro d hd _
      rw [if_pos (Nat.mem_divisors.mp hd).1, mul_comm]
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hp H hH) hB))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [hR, abs_mul]
  by_cases hd : d ≤ X
  · exact mul_le_mul_of_nonneg_right (hb d hd) (abs_nonneg _)
  · have hz : R d = 0 := by
      refine sum_eq_zero fun z hz => if_neg ?_
      obtain ⟨hz0, hzH⟩ := mem_Ico.mp hz
      exact fun hdvd => hd ((Nat.le_of_dvd hz0 hdvd).trans ((Nat.lt_succ_iff.mp hzH).trans hH))
    simp [hz]

/-- Summation by parts costs at most twice the maximum logarithm. -/
private theorem typeI_log_prefix {X : ℕ} {B : ℝ} (g : ℕ → ℝ) (hB : 0 ≤ B)
    (hg : ∀ H ≤ X, |∑ z ∈ range (H+1), g z| ≤ B) (H : ℕ) (hH : H ≤ X) :
    |∑ z ∈ range (H+1), Real.log z * g z| ≤ 2 * (1 + Real.log X) * B := by
  have heq := sum_range_by_parts (fun z => Real.log z) g (H+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at heq
  rw [heq]
  refine (abs_sub _ _).trans ?_
  have hterm : |Real.log H * ∑ i ∈ range (H+1), g i| ≤ Real.log H * B := by
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg H)]
    exact mul_le_mul_of_nonneg_left (hg H hH) (Real.log_natCast_nonneg H)
  have hrest : |∑ z ∈ range H, (Real.log (z+1 : ℕ) - Real.log z) *
      ∑ i ∈ range (z+1), g i| ≤ Real.log H * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ range H, (Real.log (z+1 : ℕ) - Real.log z) * B := by
        refine sum_le_sum fun z hz => ?_
        have hn := sub_nonneg.mpr (typeI_log_mono (Nat.le_succ z))
        rw [abs_mul, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hg z ((mem_range.mp hz).le.trans hH)) hn
      _ = _ := by
        rw [← sum_mul, sum_range_sub (fun z => Real.log z)]
        simp
  refine (add_le_add hterm hrest).trans ?_
  have hlog : Real.log H ≤ 1 + Real.log X :=
    (typeI_log_mono hH).trans (le_add_of_nonneg_left zero_le_one)
  linarith only [mul_le_mul_of_nonneg_right hlog hB]

private theorem typeI_log_eq (a : ArithmeticFunction ℝ) (z : ℕ) :
    (a * ArithmeticFunction.log) z = Real.log z * (∑ d ∈ z.divisors, a d) -
      ∑ d ∈ z.divisors, a d * Real.log d := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * ArithmeticFunction.log j),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨hdz, hz⟩ := Nat.mem_divisors.mp hd
  rw [log_apply, Nat.cast_div hdz hd0, Real.log_div (Nat.cast_ne_zero.mpr hz) hd0]
  ring

private theorem typeI_interval {X : ℕ} {B : ℝ} (g : ℕ → ℝ)
    (hg : ∀ H ≤ X, |∑ z ∈ range (H+1), g z| ≤ B) :
    |∑ z ∈ Ioc (X/4) X, g z| ≤ B + B := by
  have h := Nat.div_le_self X 4
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sub _ (Nat.add_le_add_right h 1)]
  exact (abs_sub _ _).trans (add_le_add (hg X le_rfl) (hg _ h))

/-- A uniform discrepancy estimate for prefixes gives both Type I bounds. -/
theorem typeI_of_prefix {D X : ℕ} {w : ℕ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hp : PrefixEstimate D X (fun n => (w n : ℂ)) E) (a : ArithmeticFunction ℝ)
    (ha : ∀ i, |a i| ≤ 1 + Real.log i) (hs : ∀ i, D < i → a i = 0) :
    |convError X w a ArithmeticFunction.log| ≤ 10 * (1 + Real.log X)^2 * E ∧
    |convError X w a ArithmeticFunction.zeta| ≤ 10 * (1 + Real.log X)^2 * E := by
  let L := 1 + Real.log X
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hL : 0 ≤ L := zero_le_one.trans hL1
  have hsq := mul_nonneg (sq_nonneg L) hE
  have hb (d : ℕ) (hd : d ≤ X) : |a d| ≤ L :=
    (ha d).trans (add_le_add_right (typeI_log_mono hd) 1)
  let g (z : ℕ) := (w z - 1) * ∑ d ∈ z.divisors, a d
  let k (z : ℕ) := (w z - 1) * ∑ d ∈ z.divisors, a d * Real.log d
  have hg : ∀ H ≤ X, |∑ z ∈ range (H+1), g z| ≤ L * E :=
    typeI_divisor_prefix hp a hL hb hs
  have hk : ∀ H ≤ X, |∑ z ∈ range (H+1), k z| ≤ L^2 * E := by
    refine typeI_divisor_prefix hp (fun d => a d * Real.log d) (sq_nonneg L) ?_ ?_
    · intro d hd
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d), sq]
      exact mul_le_mul (hb d hd) ((typeI_log_mono hd).trans (le_add_of_nonneg_left zero_le_one))
        (Real.log_natCast_nonneg d) hL
    · intro d hd
      rw [hs d hd, zero_mul]
  constructor
  · have heq : convError X w a ArithmeticFunction.log =
        (∑ z ∈ Ioc (X/4) X, Real.log z * g z) - ∑ z ∈ Ioc (X/4) X, k z := by
      unfold convError
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [typeI_log_eq]
      dsimp only [g, k]
      ring
    rw [heq]
    have hlog := typeI_log_prefix g (mul_nonneg hL hE) hg
    refine (abs_sub _ _).trans ((add_le_add (typeI_interval _ hlog) (typeI_interval k hk)).trans ?_)
    linarith only [hsq]
  · simp only [convError, coe_mul_zeta_apply]
    refine (typeI_interval g hg).trans ?_
    linarith only [hsq, mul_le_mul_of_nonneg_right hL1 (mul_nonneg hL hE)]

end Erdos1057
