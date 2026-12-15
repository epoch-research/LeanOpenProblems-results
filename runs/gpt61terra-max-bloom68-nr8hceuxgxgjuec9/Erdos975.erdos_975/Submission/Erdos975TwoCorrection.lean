import Submission.Erdos975ArithmeticMeanTransfer
import Submission.Erdos975EightArithmetic

/-!
# An explicit correction at the prime 2

The multiplicative correction has Euler factor `(1 + d*T)/(1 + T)` at 2
and trivial local factors elsewhere.  Its weighted coefficients form an
absolutely summable geometric series, with total mass `(d+2)/3`.  This
handles the noninvertible prime in the scaled quadratic family.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975TwoCorrection

open Erdos975SourceAudit Erdos975QuadraticArithmetic

/-- Coefficients of `(1 + d*T)/(1 + T)`. -/
noncomputable def correctionCoeff (d : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (d - 1) * (-1 : ℝ) ^ (k - 1)

/-- The corresponding arithmetic function, supported on powers of 2. -/
noncomputable def twoCorrection (d : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.ofPowerSeries 2 (PowerSeries.mk (correctionCoeff d))

lemma twoCorrection_multiplicative (d : ℝ) : (twoCorrection d).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow 2 Nat.prime_two.isPrimePow
  simp [correctionCoeff]

lemma twoCorrection_pow (d : ℝ) (k : ℕ) :
    twoCorrection d (2 ^ k) = correctionCoeff d k := by
  rw [twoCorrection, ArithmeticFunction.ofPowerSeries_apply_pow (by norm_num), PowerSeries.coeff_mk]

lemma twoCorrection_one (d : ℝ) : twoCorrection d 1 = 1 :=
  (twoCorrection_multiplicative d).map_one

lemma twoCorrection_two_pow_succ (d : ℝ) (k : ℕ) :
    twoCorrection d (2 ^ (k + 1)) = (d - 1) * (-1 : ℝ) ^ k := by
  rw [twoCorrection_pow]
  simp [correctionCoeff]

lemma twoCorrection_zero_of_not_pow (d : ℝ) (n : ℕ) (hn : ¬ ∃ k : ℕ, 2 ^ k = n) :
    twoCorrection d n = 0 := by
  rw [twoCorrection, ArithmeticFunction.ofPowerSeries_apply (by norm_num),
    Function.extend_apply' _ _ _ hn, Pi.zero_apply]

lemma twoCorrection_prime_pow_odd (d : ℝ) (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    twoCorrection d (p ^ (k + 1)) = 0 := by
  apply twoCorrection_zero_of_not_pow
  rintro ⟨j, hj⟩
  cases j with
  | zero =>
    have hpow : 1 < p ^ (k + 1) := Nat.one_lt_pow (by omega) hp.one_lt
    simp only [pow_zero] at hj
    omega
  | succ j =>
    have h := Nat.Prime.pow_inj Nat.prime_two hp hj
    exact hp2 h.1.symm

lemma twoCorrection_summable_norm (d : ℝ) :
    Summable (fun n : ℕ ↦ ‖twoCorrection d n / (n : ℝ)‖) := by
  let f : ℕ → ℝ := fun n ↦ ‖twoCorrection d n / (n : ℝ)‖
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ k) := Nat.pow_right_injective (by norm_num)
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 ^ k), f n = 0 := by
    intro n hn
    have hn' : ¬ ∃ k : ℕ, 2 ^ k = n := by simpa [Set.mem_range] using hn
    simp [f, twoCorrection_zero_of_not_pow d n hn']
  apply (hinj.summable_iff hsupp).mp
  have hgeom : Summable (fun k : ℕ ↦ (‖d - 1‖ / 2) * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  apply (summable_nat_add_iff (f := f ∘ fun k : ℕ ↦ 2 ^ k) 1).mp
  apply hgeom.congr
  intro k
  change (‖d - 1‖ / 2) * ((1 / 2 : ℝ) ^ k) =
    ‖twoCorrection d (2 ^ (k + 1)) / (((2 ^ (k + 1) : ℕ) : ℝ))‖
  rw [twoCorrection_two_pow_succ, norm_div, norm_mul, norm_pow]
  norm_num only [norm_neg, norm_one, one_pow, mul_one, Real.norm_natCast, Nat.cast_pow]
  rw [pow_succ, div_pow]
  simp only [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k * 2)]
  ring

/-- The normalized correction has exactly the expected Euler factor. -/
theorem twoCorrection_mass (d : ℝ) :
    (∑' n : ℕ, twoCorrection d n / (n : ℝ)) = (d + 2) / 3 := by
  let f : ℕ → ℝ := fun n ↦ twoCorrection d n / (n : ℝ)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ k) := Nat.pow_right_injective (by norm_num)
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ ↦ 2 ^ k) := by
    intro n hn
    by_contra hnot
    have hn' : ¬ ∃ k : ℕ, 2 ^ k = n := by simpa [Set.mem_range] using hnot
    have hz : f n = 0 := by simp [f, twoCorrection_zero_of_not_pow d n hn']
    exact hn hz
  have hreindex := hinj.tsum_eq hsupp
  have hs : Summable (fun k : ℕ ↦ f (2 ^ k)) := by
    exact (twoCorrection_summable_norm d).of_norm.comp_injective hinj
  change (∑' n : ℕ, f n) = _
  rw [← hreindex, hs.tsum_eq_zero_add]
  have hzero : f (2 ^ 0) = 1 := by simp [f, twoCorrection_one]
  rw [hzero]
  have hterm (k : ℕ) : f (2 ^ (k + 1)) = ((d - 1) / 2) * ((-1 / 2 : ℝ) ^ k) := by
    dsimp [f]
    rw [twoCorrection_two_pow_succ, Nat.cast_pow, pow_succ, div_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(-1 / 2 : ℝ)‖ < 1)]
  norm_num
  ring

lemma twoCorrection_mass_pos (d : ℝ) (hd : 0 ≤ d) :
    0 < ∑' n : ℕ, twoCorrection d n / (n : ℝ) := by
  rw [twoCorrection_mass]
  positivity

#print axioms twoCorrection_multiplicative
#print axioms twoCorrection_summable_norm
#print axioms twoCorrection_mass
end Erdos975TwoCorrection
