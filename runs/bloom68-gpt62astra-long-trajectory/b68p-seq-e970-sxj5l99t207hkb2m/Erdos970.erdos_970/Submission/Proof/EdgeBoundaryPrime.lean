import Submission.Proof.EdgeBoundaryBump
import Submission.Proof.EdgePrime

/-! # Sharp leading prime mass on the smoothed parity boundary

Sum reciprocal primes in each moving interval *before* undoing the positive
mixture. In particular the interval error is charged only against the tent
mass `h²`, never against the number of primes or the number of subintervals.
There is no model/recursion interface in these statements.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real MeasureTheory Parity
noncomputable section

/-- The half-open prime band `(x,y]`. -/
def primeBand (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem mem_primeBand {q : ℕ} {x y : ℝ} : q ∈ primeBand x y ↔
    q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ y := mem_primesLE_sdiff_floor

def recipBand (x y : ℝ) : ℝ := ∑ q ∈ primeBand x y, (q : ℝ)⁻¹

theorem recipBand_exp_bounds {a b : ℝ} (ha : 2 ≤ exp a) (hab : a ≤ b) :
    (b-a)/b - primeReciprocalConst/a ≤ recipBand (exp a) (exp b) ∧
    recipBand (exp a) (exp b) ≤ (b-a+primeReciprocalConst)/a := by
  have ha₀ : 0 < a := one_lt_exp_iff.mp (one_lt_two.trans_le ha)
  have hb₀ := ha₀.trans_le hab
  have he := abs_le.mp (prime_reciprocal_interval_bound ha (exp_le_exp.mpr hab))
  simp only [log_exp] at he
  unfold recipBand primeBand
  have hl := one_sub_inv_le_log_of_pos (div_pos hb₀ ha₀)
  have hu := log_le_sub_one_of_pos (div_pos hb₀ ha₀)
  rw [inv_div] at hl
  constructor
  · rw [sub_div, div_self hb₀.ne']; linarith only [hl, he.1]
  · rw [add_div, sub_div, div_self ha₀.ne']; linarith only [hu, he.2]

/-- Primes with `t < q ≤ exp(3h)t`; the weight vanishes at both ends. -/
def windowPrimes (h t : ℝ) := primeBand t (exp (3*h) * t)

/-- The tent times the reciprocal mass of the moving prime band. -/
def primeSlice (h t x : ℝ) : ℝ :=
  ∑ q ∈ windowPrimes h t, sliced h (log (t/q)) x * (q : ℝ)⁻¹

theorem primeSlice_intervalIntegrable (h t : ℝ) : IntervalIntegrable (primeSlice h t) volume 0 (2*h) := by
  have he : primeSlice h t = ∑ q ∈ windowPrimes h t, fun x => sliced h (log (t/q)) x * (q : ℝ)⁻¹ := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [he]
  exact IntervalIntegrable.sum _ (fun q _ => (sliced_intervalIntegrable ..).mul_const _)

theorem primeSlice_eq {h t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc 0 (2*h)) :
    primeSlice h t x = tent h x * recipBand (exp (log t+2*h-x)) (exp (log t+3*h-x)) := by
  classical
  let a := log t+2*h-x
  let b := log t+3*h-x
  have hat : t ≤ exp a := (log_le_iff_le_exp ht).mp (by dsimp [a]; linarith only [hx.2])
  have hbt : exp b ≤ exp (3*h)*t := by
    rw [← exp_log ht, ← exp_add]
    apply exp_le_exp.mpr
    dsimp [b]; linarith only [hx.1]
  have hf : primeBand (exp a) (exp b) = (windowPrimes h t).filter
      (fun q : ℕ => x ∈ Set.Ioc (log (t/q)+2*h) (log (t/q)+3*h)) := by
    ext q
    rw [mem_primeBand, mem_filter, windowPrimes, mem_primeBand]
    by_cases hq : q.Prime
    · have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
      rw [log_div ht.ne' hq₀.ne', Set.mem_Ioc, ← lt_log_iff_exp_lt hq₀, ← log_le_iff_le_exp hq₀]
      constructor
      · rintro ⟨_, h₁, h₂⟩
        refine ⟨⟨hq, hat.trans_lt ((lt_log_iff_exp_lt hq₀).mp h₁),
          ((log_le_iff_le_exp hq₀).mp h₂).trans hbt⟩, ?_, ?_⟩ <;> dsimp [a,b] at * <;> linarith
      · rintro ⟨_, h₁, h₂⟩
        exact ⟨hq, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    · simp [hq]
  change _ = tent h x * recipBand (exp a) (exp b)
  rw [recipBand, hf, sum_filter, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : x ∈ Set.Ioc (log (t/q)+2*h) (log (t/q)+3*h) <;> simp [sliced, hq]

private theorem primeSlice_bounds {h t x : ℝ} (hh : 0 < h) (ht : 2 ≤ t)
    (hx : x ∈ Set.Icc 0 (2*h)) :
    tent h x * (h/(log t+3*h) - primeReciprocalConst/log t) ≤ primeSlice h t x ∧
    primeSlice h t x ≤ tent h x * ((h+primeReciprocalConst)/log t) := by
  have ht₁ := one_lt_two.trans_le ht
  have hL := log_pos ht₁
  let a := log t+2*h-x
  let b := log t+3*h-x
  have hat : log t ≤ a := by dsimp [a]; linarith only [hx.2]
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : b ≤ log t+3*h := by dsimp [b]; linarith only [hx.1]
  have he := recipBand_exp_bounds (ht.trans ((log_le_iff_le_exp (zero_lt_one.trans ht₁)).mp hat)) hab
  rw [show b-a = h by dsimp [a,b]; ring] at he
  rw [primeSlice_eq (zero_lt_one.trans ht₁) hx]
  have h₁ := div_le_div_of_nonneg_left hh.le (hL.trans_le (hat.trans hab)) hb
  have h₂ := div_le_div_of_nonneg_left primeReciprocalConst_pos.le hL hat
  have h₃ := div_le_div_of_nonneg_left (add_pos hh primeReciprocalConst_pos).le hL hat
  exact ⟨mul_le_mul_of_nonneg_left ((sub_le_sub h₁ h₂).trans he.1) (tent_nonneg hh.le x),
    mul_le_mul_of_nonneg_left (he.2.trans h₃) (tent_nonneg hh.le x)⟩

theorem integral_primeSlice {h t : ℝ} (hh : 0 ≤ h) : (∫ x in 0..2*h, primeSlice h t x) =
      ∑ q ∈ windowPrimes h t, bump h (log (t/q)) * (q : ℝ)⁻¹ := by
  unfold primeSlice
  rw [intervalIntegral.integral_finsetSum fun q _ => (sliced_intervalIntegrable ..).mul_const _]
  simp only [intervalIntegral.integral_mul_const, ← bump_eq_integral_sliced hh]

/-- Unscaled two-sided estimate for the spline against reciprocal primes. -/
theorem prime_spline_bounds {h t : ℝ} (hh : 0 < h) (ht : 2 ≤ t) :
    h^2 * (h/(log t+3*h) - primeReciprocalConst/log t) ≤
      (∑ q ∈ windowPrimes h t, bump h (log (t/q)) * (q : ℝ)⁻¹) ∧
    (∑ q ∈ windowPrimes h t, bump h (log (t/q)) * (q : ℝ)⁻¹) ≤
      h^2 * ((h+primeReciprocalConst)/log t) := by
  rw [← integral_primeSlice hh.le, ← integral_tent_mass hh.le, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  have hc := (continuous_tent h).intervalIntegrable (μ := volume) 0 (2*h)
  exact ⟨intervalIntegral.integral_mono_on (by positivity) (hc.mul_const _) (primeSlice_intervalIntegrable ..)
      (fun x hx => (primeSlice_bounds hh ht hx).1),
    intervalIntegral.integral_mono_on (by positivity) (primeSlice_intervalIntegrable ..) (hc.mul_const _)
      (fun x hx => (primeSlice_bounds hh ht hx).2)⟩

theorem odd_prime_sum_eq (h t : ℝ) : (∑ q ∈ windowPrimes h t, parityWeight (-1) h t q) =
      2*t/h^3 * (∑ q ∈ windowPrimes h t, bump h (log (t/q)) * (q : ℝ)⁻¹) := by
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [parityWeight, trialWeight, lam_prime (mem_primeBand.mp hq).1]
  ring

/-- Prime contribution alone, in leading units. The lower factor retains the
variation of `log q` across the support, separately from the Mertens error. -/
theorem odd_prime_bounds {h t : ℝ} (hh : 0 < h) (ht : 2 ≤ t) :
    2*t/log t * (log t/(log t+3*h) - primeReciprocalConst/h) ≤
      (∑ q ∈ windowPrimes h t, parityWeight (-1) h t q) ∧
    (∑ q ∈ windowPrimes h t, parityWeight (-1) h t q) ≤
      2*t/log t * (1+primeReciprocalConst/h) := by
  have ht₀ := (by norm_num : (0 : ℝ) < 2).trans_le ht
  have hL := log_pos (one_lt_two.trans_le ht)
  have hL' : 0 < log t + 3*h := by positivity
  rw [odd_prime_sum_eq]
  obtain ⟨hlo,hhi⟩ := prime_spline_bounds hh ht
  have hk : 0 ≤ 2*t/h^3 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo hk)
    field_simp
  · refine (mul_le_mul_of_nonneg_left hhi hk).trans_eq ?_
    field_simp

/-- Raw target set: no divisor of a target may belong to `P`. -/
def targets (P : Finset ℕ) (h t : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊exp (3*h)*t⌋₊).filter fun n => ∀ q ∈ P, ¬q ∣ n

theorem mem_targets {P : Finset ℕ} {h t : ℝ} {n : ℕ} : n ∈ targets P h t ↔
    0 < n ∧ (n : ℝ) ≤ exp (3*h)*t ∧ ∀ q ∈ P, ¬q ∣ n := by
  rw [targets, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨hn, hN⟩, hs⟩ => ⟨hn, (Nat.le_floor_iff' hn.ne').mp hN, hs⟩,
    fun ⟨hn, hN, hs⟩ => ⟨⟨hn, (Nat.le_floor_iff' hn.ne').mpr hN⟩, hs⟩⟩

/-- No primality or lower bound is needed on the *cutoff* for this inclusion. -/
theorem windowPrimes_subset_targets {h t : ℝ} {p : ℕ} (hp : (p : ℝ) ≤ t) :
    windowPrimes h t ⊆ targets (Nat.primesBelow p) h t := by
  intro q hq
  obtain ⟨hq, hqt, hqe⟩ := mem_primeBand.mp hq
  refine mem_targets.mpr ⟨hq.pos, hqe, fun r hr hd => ?_⟩
  obtain ⟨hrp,hr'⟩ := Nat.mem_primesBelow.mp hr
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr' hq).mp hd
  exact hqt.not_ge ((Nat.cast_le.mpr hrp.le).trans hp)

/-- Sharp leading lower bound on the odd sifted mass, even without an
oversieving assumption. In particular `p` may be a prime in `[√t,t]`. -/
theorem odd_exit_lower {h t : ℝ} {p : ℕ} (hh : 0 < h) (ht : 2 ≤ t) (hp : (p : ℝ) ≤ t) :
    2*t/log t * (1 - 3*h/log t - primeReciprocalConst/h) ≤
      ∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight (-1) h t n := by
  have hL := log_pos (one_lt_two.trans_le ht)
  have ht₀ := (by norm_num : (0 : ℝ) ≤ 2).trans ht
  have hL' : 0 < log t + 3*h := by positivity
  have hrat : 1 - 3*h/log t ≤ log t/(log t+3*h) := by
    field_simp
    nlinarith only [sq_nonneg h]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hrat _) (by positivity)).trans
    ((odd_prime_bounds hh ht).1.trans (sum_le_sum_of_subset_of_nonneg (windowPrimes_subset_targets hp)
      fun n _ _ => parityWeight_nonneg (by norm_num) hh.le ht₀ n))

end
end Erdos970.Research.Brun.Edge.Boundary
