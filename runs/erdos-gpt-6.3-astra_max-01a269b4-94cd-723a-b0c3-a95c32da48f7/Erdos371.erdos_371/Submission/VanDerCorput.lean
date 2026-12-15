import Submission.Common
import Submission.VdcInduction

/-!
# Power-saving cancellation for the logarithmic phase, uniformly in a linear twist

We use the scale `P = M^δ` for a small fixed `δ > 0`. Starting at `⌊M⌋₊ + 1`, we
control the phase on an enlarged interval to accommodate all subsequent shifts.

* `VdcSums` proves a first difference test and an averaging inequality.
* `VdcPhase` tracks derivative bounds. A difference of translates with gap `h`
  removes the twist and changes the size parameter from `T` to `T h/M`.
* `VdcInduction` uses gaps between `M/P³` and `M/P`, reducing `T` by at least a
  factor `P` until the first difference test applies. Each level costs a fourth
  root of the saving, but the number of levels depends only on `b` and `B`.
-/

noncomputable section
namespace ET
open Finset Real Filter

namespace Vdc

/-- The phase `t log(x+a)` together with all its derivatives. -/
def logPhase (t a : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => t * log (x+a)
  | j+1 => fun x => (-1 : ℝ)^j * j.factorial * t / (x+a)^(j+1)

private lemma logPhase_deriv (t : ℝ) {x a : ℝ} (hx : 0 < x+a) (j : ℕ) :
    HasDerivAt (logPhase t a j) (logPhase t a (j+1) x) x := by
  have hd := (hasDerivAt_id' x).add_const a
  cases j with
  | zero => simpa [logPhase, div_eq_mul_inv] using (hd.log hx.ne').const_mul t
  | succ j =>
    have h := (hasDerivAt_const x ((-1 : ℝ)^j * j.factorial * t)).fun_div
      (hd.fun_pow (j+1)) (pow_ne_zero _ hx.ne')
    rw [logPhase, logPhase]
    convert! h using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

private def logLow (n j : ℕ) : ℝ := (j.factorial : ℝ) / ((n : ℝ)+5)^(j+1)
private def logHigh (j : ℕ) : ℝ := j.factorial

private lemma log_smooth (n : ℕ) (t : ℝ) {M a : ℝ} (hM : 0 < M)
    (ha : M ≤ a) (ha' : a ≤ 2*M) :
    Smooth M |t| (((n : ℝ)+3)*M) (logLow n) logHigh (logPhase t a) := by
  constructor
  · intro j x hx _
    exact logPhase_deriv t (by linarith) j
  · intro j x hx hx'
    have h₁ : M ≤ x+a := by linarith
    have h₂ : x+a ≤ ((n : ℝ)+5)*M := by linarith
    have hp := hM.trans_le h₁
    simp only [logPhase, logLow, logHigh, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_of_pos hp]
    constructor
    · calc
        _ = (j.factorial : ℝ) * |t| / (((n : ℝ)+5)*M)^(j+1) := by
          rw [mul_pow, div_mul_eq_mul_div, div_div]
        _ ≤ _ := by gcongr
    · gcongr

private lemma dyad_eq_block {M : ℝ} (t : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ n ∈ dyad M, z^n * chi t n‖ =
      ‖block (⌊2*M⌋₊ - ⌊M⌋₊) z (logPhase t (⌊M⌋₊+1 : ℕ))‖ := by
  rw [dyad, box, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  have e (a i : ℕ) : z^(a+i) * chi t (a+i) = z^a * sample z (logPhase t a) i := by
    simp only [chi, sample, logPhase, Nat.cast_add, pow_add, mul_assoc, add_comm (a : ℝ) (i : ℝ)]
  simp_rw [e, ← mul_sum, norm_mul, norm_pow, hz, one_pow, one_mul]
  rfl

/-- A finite-scale estimate with all constants uniform in `t` and `z`. -/
theorem logRange (n : ℕ) :
    ∃ r : ℝ, ∀ {M P Q : ℝ}, r ≤ P → 24 ≤ Q → Q ^ (4^(n+1) : ℕ) ≤ P → P^8 ≤ M →
      ∀ t : ℤ, P^5 ≤ |(t : ℝ)| → |(t : ℝ)| ≤ M * P^n →
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ dyad M, z^i * chi t i‖ ≤ M/Q := by
  have hL (j : ℕ) : 0 < logLow (n+1) j := by
    unfold logLow
    have := Nat.factorial_pos j
    positivity
  have hU (j : ℕ) : 0 < logHigh j := by
    unfold logHigh
    exact_mod_cast Nat.factorial_pos j
  obtain ⟨r, hs⟩ := powerSaving (n+1) _ _ hL hU
  refine ⟨r, ?_⟩
  intro M P Q hr hQ hqp hM t ht ht' z hz
  have hp : 1 ≤ P := (one_le_pow₀ (by linarith : 1 ≤ Q)).trans hqp
  have hp₀ : 0 < P := by linarith
  have hm : 1 ≤ M := (one_le_pow₀ hp).trans hM
  have hm₀ : 0 < M := by linarith
  have hn : ((⌊2*M⌋₊ - ⌊M⌋₊ : ℕ) : ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have ha : M ≤ ((⌊M⌋₊+1 : ℕ) : ℝ) := by rw [Nat.cast_add_one]; exact (Nat.lt_floor_add_one M).le
  have ha' : ((⌊M⌋₊+1 : ℕ) : ℝ) ≤ 2*M := by
    rw [Nat.cast_add_one]; linarith [Nat.floor_le hm₀.le]
  have hlo := (pow_le_pow_right₀ hp (by decide : 2 ≤ 5)).trans ht
  have hhi : |(t : ℝ)| ≤ M/P * P^(n+1) := by
    calc |(t : ℝ)| ≤ M * P^n := ht'
         _ = _ := by rw [pow_succ]; field_simp
  rw [dyad_eq_block t hz]
  exact hs hr hQ hqp hM hlo hhi (Or.inr ⟨Nat.succ_pos n, ht⟩) hn hz
    (log_smooth (n+1) t hm₀ ha ha')

end Vdc

/-- Uniform power saving on a dyadic interval, with any unit linear twist. -/
theorem logPhaseSaving (b B : ℝ) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℝ in Filter.atTop, ∀ t : ℤ, M ^ b ≤ |(t:ℝ)| → |(t:ℝ)| ≤ M ^ B →
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ dyad M, z^n * chi t n‖ ≤ M * M ^ (-c) := by
  let δ := min (b/5) (1/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h₅ : δ * 5 ≤ b := by linarith [show δ ≤ b/5 from min_le_left _ _]
  have h₈ : δ * 8 ≤ 1 := by linarith [show δ ≤ 1/8 from min_le_right _ _]
  obtain ⟨n, hn⟩ := exists_nat_ge (B/δ)
  have hB : B ≤ δ * n := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hn
  obtain ⟨r, hs⟩ := Vdc.logRange n
  let k : ℕ := 4^(n+1)
  let c := δ / (k : ℝ)
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hδ).eventually_ge_atTop r,
    (tendsto_rpow_atTop hc).eventually_ge_atTop 24] with M hM hp hq
  intro t ht ht' z hz
  have hm : 0 ≤ M := by linarith
  have hqp : (M^c)^k ≤ M^δ := by
    rw [← Real.rpow_mul_natCast hm, show c * k = δ from div_mul_cancel₀ _ hk.ne']
  have hpM : (M^δ)^8 ≤ M := by
    rw [← Real.rpow_mul_natCast hm]
    calc _ ≤ M^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by simpa using h₈)
         _ = M := Real.rpow_one _
  have hlo : (M^δ)^5 ≤ |(t : ℝ)| := by
    rw [← Real.rpow_mul_natCast hm]
    exact (Real.rpow_le_rpow_of_exponent_le hM (by simpa using h₅)).trans ht
  have hhi : |(t : ℝ)| ≤ M * (M^δ)^n := by
    calc |(t : ℝ)| ≤ M^B := ht'
         _ ≤ M^(δ*n) := Real.rpow_le_rpow_of_exponent_le hM hB
         _ = (M^δ)^n := Real.rpow_mul_natCast hm _ _
         _ ≤ M * (M^δ)^n := le_mul_of_one_le_left (by positivity) hM
  rw [Real.rpow_neg hm, ← div_eq_mul_inv]
  exact hs hp hq hqp hpM t hlo hhi z hz

end ET
