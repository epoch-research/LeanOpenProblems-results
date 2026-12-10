import Submission.R970.MertensPrelim
import Submission.R970.Support
/-! Abel summation converts the bounded-error Mertens estimate into `PrimeBand`. -/
namespace Erdos970.Mertens
open Real MeasureTheory Finset
open scoped ArithmeticFunction BigOperators
private noncomputable def coeff (n : ℕ) : ℝ := Λ n / (n:ℝ)
private lemma partial_eq (n : ℕ) :
    ∑ k ∈ Icc 0 n, coeff k = mertensPartialSum n := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, mertensPartialSum, ← Icc_add_one_left_eq_Ioc]
  simp [coeff]
private lemma floor_sum_est : ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 2 ≤ t →
    |∑ k ∈ Icc 0 ⌊t⌋₊, coeff k - log t| ≤ C := by
  obtain ⟨C,hC,h⟩ := mertensEstimate
  refine ⟨C + log 2, by positivity, ?_⟩
  intro t ht
  have hn : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hn' : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < ⌊t⌋₊ := by linarith
  have hupper : t ≤ 2 * ⌊t⌋₊ := by linarith [Nat.lt_floor_add_one t]
  have hlog := log_le_log (show 0 < t by linarith) hupper
  rw [log_mul (by norm_num) hn0.ne'] at hlog
  rw [partial_eq]
  exact (abs_sub_le (mertensPartialSum ⌊t⌋₊) (log ⌊t⌋₊) (log t)).trans
    (add_le_add (h hn) (abs_le.mpr ⟨by linarith, by
      linarith [log_le_log hn0 (Nat.floor_le (show 0 ≤ t by linarith)), log_nonneg (by norm_num : 1 ≤ (2:ℝ))]⟩))

theorem prime_band_le : ∃ K : ℝ, 0 < K ∧ ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
    ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ) ≤ log (log b / log a) + K/log a := by
  obtain ⟨C,hC,h⟩ := floor_sum_est
  refine ⟨2*C, by positivity, ?_⟩
  intro a b ha hab
  let w := fun t : ℝ => (log t)⁻¹
  let dw := fun t : ℝ => -t⁻¹ / (log t)^2
  let A := fun t : ℝ => ∑ k ∈ Icc 0 ⌊t⌋₊, coeff k
  have hA {t : ℝ} (ht : 2 ≤ t) : |A t - log t| ≤ C := h ht
  have hlog {t : ℝ} (ht : 2 ≤ t) : 0 < log t := log_pos (by linarith)
  have hderiv {t : ℝ} (ht : 2 ≤ t) : HasDerivAt w (dw t) t :=
    (hasDerivAt_log (show t ≠ 0 by linarith)).inv (hlog ht).ne'
  have hder : Set.EqOn (deriv w) dw (Set.Icc a b) := fun t ht => (hderiv (ha.trans ht.1)).deriv
  have hcontlog : ContinuousOn log (Set.Icc a b) :=
    fun t ht => (continuousAt_log (show t ≠ 0 by linarith [ht.1])).continuousWithinAt
  have hcont : ContinuousOn dw (Set.Icc a b) :=
    ((continuousOn_id.inv₀ (fun t ht => by exact ne_of_gt (by linarith [ht.1] : 0 < t))).neg).div
      (hcontlog.pow 2) (fun t ht => pow_ne_zero 2 (hlog (ha.trans ht.1)).ne')
  have hi := (hcont.congr hder).integrableOn_Icc (μ:=volume)
  have habel := sum_mul_eq_sub_sub_integral_mul coeff (a:=a) (b:=b) (f:=w) (by linarith) hab
    (fun _ ht => (hderiv (ha.trans ht.1)).differentiableAt) hi
  rw [← intervalIntegral.integral_of_le hab] at habel
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * coeff k)
    = w b * A b - w a * A a - ∫ t in a..b, deriv w t * A t at habel
  have hiA : IntervalIntegrable (fun t => deriv w t * A t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_mul_sum_Icc coeff (a:=a) (b:=b) (m:=0) (by linarith) hi))
  let F := fun t : ℝ => C*w t - log (log t)
  have hF {t : ℝ} (ht : 2 ≤ t) : HasDerivAt F (dw t * (log t + C)) t := by
    have hh := ((hderiv ht).const_mul C).sub
      ((hasDerivAt_log (by linarith : t ≠ 0)).log (hlog ht).ne')
    rw [show dw t * (log t+C) = C * dw t - t⁻¹ / log t by
      dsimp [dw]; field_simp [(hlog ht).ne']; ring]
    exact hh
  have hiF : IntervalIntegrable (fun t => dw t * (log t+C)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hcont.mul (hcontlog.add continuousOn_const)).integrableOn_Icc)
  have htF := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F)
    (fun t ht => hF (ha.trans ((Set.uIcc_of_le hab ▸ ht : t ∈ Set.Icc a b).1))) hiF
  have hmono : ∫ t in a..b, dw t * (log t + C) ≤ ∫ t in a..b, deriv w t * A t := by
    apply intervalIntegral.integral_mono_on hab hiF hiA
    intro t ht
    rw [hder ht]
    have hh := (abs_le.mp <| hA (ha.trans ht.1)).2
    apply mul_le_mul_of_nonpos_left (by linarith)
    dsimp [dw]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos_of_nonneg (inv_nonneg.mpr (by linarith [ht.1]))) (sq_nonneg _)
  rw [htF] at hmono
  have hcong : ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1:ℝ)/p ≤
      ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w k * coeff k := by
    rw [sum_filter]
    apply sum_le_sum
    intro n hn
    have hn' : 2 < (n:ℝ) := ha.trans_lt (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1)
    have hlogn := hlog hn'.le
    by_cases hnp : n.Prime
    · simp only [hnp,if_true,coeff,w,ArithmeticFunction.vonMangoldt_apply_prime hnp]
      field_simp [hlogn.ne']; rfl
    · simp only [hnp,if_false,coeff,w]
      positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]
  have hupper := mul_le_mul_of_nonneg_left
    (show A b ≤ log b+C by linarith [(abs_le.mp (hA (ha.trans hab))).2]) (inv_nonneg.mpr (hlog (ha.trans hab)).le)
  have hlower := mul_le_mul_of_nonneg_left
    (show log a-C ≤ A a by linarith [(abs_le.mp (hA ha)).1]) (inv_nonneg.mpr (hlog ha).le)
  rw [log_div (hlog (ha.trans hab)).ne' (hlog ha).ne']
  apply hcong.trans
  rw [habel]
  dsimp [F,w] at hmono ⊢
  have hb1 := inv_mul_cancel₀ (hlog (ha.trans hab)).ne'
  have ha1 := inv_mul_cancel₀ (hlog ha).ne'
  simp only [div_eq_mul_inv,mul_add,mul_sub] at hupper hlower ⊢
  linarith only [hupper,hlower,hmono,hb1,ha1]

theorem primeBand_exists : ∃ K > (0:ℝ), Support.PrimeBand K := by
  obtain ⟨K,hK,h⟩ := prime_band_le
  refine ⟨K,hK,fun {p z} hp hpz => ?_⟩
  simpa using h (a:=p) (b:=z) (by exact_mod_cast hp) (by exact_mod_cast hpz)

end Erdos970.Mertens
