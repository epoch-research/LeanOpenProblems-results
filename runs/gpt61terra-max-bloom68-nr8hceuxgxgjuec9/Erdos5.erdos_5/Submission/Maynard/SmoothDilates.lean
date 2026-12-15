import Submission.Maynard.MovingDetector
import Submission.GPY.BVViaPrimitive

/-!
# Logarithmic moving tuples with fixed prime support

The separated moving-tuple theorem applies to any injective fixed coefficient
vector multiplied by a positive moving factor whose prime divisors are all in
the wheel.  Here we verify a concrete moving factor, a power of two comparable
to `log X` on a sparse sequence of scales.  The prime pair produced by the
detector is *not* asserted to be consecutive.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.SmoothDilates

open Maynard.MovingDetector Maynard.SeparatedLocal Maynard.GrowingWheel
open Maynard.Admissible GPY.SelbergBridge GPY.ScaleBounds

/-- Multiplying a fixed injective tuple by a factor supported on the wheel
preserves the difference-separation hypothesis. -/
theorem eventually_separates_dilates {k : ℕ} (a : Fin k → ℕ)
    (hinj : Function.Injective a) (q : ℕ → ℕ)
    (hq : ∀ᶠ X : ℕ in atTop,
      ∀ p, p.Prime → p ∣ q X → p ∣ wheel X) :
    ∀ᶠ X : ℕ in atTop,
      SeparatesDifferences (fun i => a i * q X) (wheel X) := by
  let H := (Finset.univ : Finset (Fin k)).sup a
  have hbound : ∀ i, a i ≤ H := fun i => Finset.le_sup (Finset.mem_univ i)
  filter_upwards [eventually_separates_fixed a hinj hbound, hq] with X hsep hqX
  intro i j hij p hp hdist
  have hdist' : p ∣ Nat.dist (a i) (a j) * q X := by
    simpa only [Nat.dist_mul_right] using hdist
  rcases hp.dvd_mul.mp hdist' with hfixed | hfactor
  · exact hsep i j hij p hp hfixed
  · exact hqX p hp hfactor

/-- If the coefficients are distinct factorial multiples, every positive
common dilate gives an admissible tuple of the same cardinality. -/
theorem dilates_admissible {k : ℕ} (a : Fin k → ℕ)
    (hinj : Function.Injective a) (hmul : ∀ i, k.factorial ∣ a i)
    {q : ℕ} (hq : 0 < q) :
    Admissible (Finset.univ.image (fun i => a i * q)) := by
  have hinj' : Function.Injective (fun i => a i * q) := by
    intro i j hij
    apply hinj
    exact Nat.mul_right_cancel (by omega : 0 < q) hij
  apply factorial_multiples_admissible k (Finset.univ.image (fun i => a i * q))
  · rw [Finset.card_image_of_injective _ hinj']
    simp
  · intro h hh
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    exact dvd_mul_of_dvd_left (hmul i) q

/-- A logarithmically bounded common dilate is eventually below the ambient
scale in every fixed coordinate. -/
theorem eventually_dilates_le_scale {k : ℕ} (a : Fin k → ℕ) (q : ℕ → ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ᶠ X : ℕ in atTop, (q X : ℝ) ≤ C * logScale X) :
    ∀ᶠ X : ℕ in atTop, ∀ i, a i * q X ≤ X := by
  let H := (Finset.univ : Finset (Fin k)).sup a
  have hbound : ∀ i, a i ≤ H := fun i => Finset.le_sup (Finset.mem_univ i)
  have hsmall := (Maynard.PresieveBV.tendsto_logScale_pow_div_rpow 1
    (ε := (1 : ℝ)) (by norm_num)).const_mul ((H : ℝ) * C)
  have hsmall' : Tendsto (fun X : ℕ =>
      ((H : ℝ) * C) * (logScale X / (X : ℝ))) atTop (𝓝 0) := by
    simpa using hsmall
  have hevent : ∀ᶠ X : ℕ in atTop,
      ((H : ℝ) * C) * (logScale X / (X : ℝ)) < 1 :=
    hsmall'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hq, hevent, eventually_ge_atTop 1] with X hqX hs hX i
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHR : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hqR : (0 : ℝ) ≤ q X := Nat.cast_nonneg _
  have hcoef : (a i : ℝ) ≤ H := by exact_mod_cast hbound i
  have hlt : ((H : ℝ) * C) * logScale X < X := by
    have hs' : ((H : ℝ) * C * logScale X) / (X : ℝ) < 1 := by
      simpa only [mul_div_assoc] using hs
    exact (div_lt_one hXR).mp hs'
  have hreal : ((a i * q X : ℕ) : ℝ) ≤ X := by
    push_cast
    calc
      _ ≤ (H : ℝ) * (q X : ℝ) := mul_le_mul_of_nonneg_right hcoef hqR
      _ ≤ (H : ℝ) * (C * logScale X) := mul_le_mul_of_nonneg_left hqX hHR
      _ = ((H : ℝ) * C) * logScale X := by ring
      _ ≤ X := hlt.le
  exact_mod_cast hreal

/-- A fixed-prime-support, logarithmically bounded common dilate of any
factorial-multiple 10,000-tuple has two prime entries at every sufficiently
large dyadic scale. -/
theorem eventually_dilated_dhl_10000_2 (a : Fin 10000 → ℕ)
    (hinj : Function.Injective a) (hmul : ∀ i, Nat.factorial 10000 ∣ a i)
    (q : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hqpos : ∀ᶠ X : ℕ in atTop, 0 < q X)
    (hqsupport : ∀ᶠ X : ℕ in atTop,
      ∀ p, p.Prime → p ∣ q X → p ∣ wheel X)
    (hqsize : ∀ᶠ X : ℕ in atTop, (q X : ℝ) ≤ C * logScale X) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      1 < (Finset.univ.filter (fun i : Fin 10000 => (n + a i * q X).Prime)).card := by
  apply eventually_moving_dhl_10000_2 (fun X i => a i * q X)
    (eventually_separates_dilates a hinj q hqsupport)
    (eventually_dilates_le_scale a q C hC hqsize)
  filter_upwards [hqpos] with X hX
  exact dilates_admissible a hinj hmul hX

/-- A positive power of two, at logarithmic size along suitable sparse scales. -/
noncomputable def twoDilate (b X : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (Nat.log 2 X) - b)

theorem twoDilate_pos (b X : ℕ) : 0 < twoDilate b X := by
  simp [twoDilate]

theorem twoDilate_prime_dvd {b X p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ twoDilate b X) : p = 2 := by
  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2

theorem eventually_twoDilate_support (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ p, p.Prime → p ∣ twoDilate b X → p ∣ wheel X := by
  filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hX p hp hdiv
  have hp2 : p = 2 := twoDilate_prime_dvd hp hdiv
  subst p
  change 2 ∣ primorial (wheelDepth X)
  exact Nat.prime_two.dvd_primorial_iff.mpr hX

theorem twoDilate_le_natLog {b X : ℕ} (hX : 2 ≤ X) :
    twoDilate b X ≤ Nat.log 2 X := by
  have hlog : 0 < Nat.log 2 X := Nat.log_pos (by norm_num) hX
  calc
    twoDilate b X ≤ 2 ^ Nat.log 2 (Nat.log 2 X) := by
      unfold twoDilate
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    _ ≤ Nat.log 2 X := Nat.pow_log_le_self 2 hlog.ne'

theorem eventually_twoDilate_size (b : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (twoDilate b X : ℝ) ≤ (Real.log 2)⁻¹ * logScale X := by
  filter_upwards [eventually_ge_atTop 2] with X hX
  have h := twoDilate_le_natLog (b := b) hX
  exact (show (twoDilate b X : ℝ) ≤ (Nat.log 2 X : ℝ) by exact_mod_cast h).trans
    (GPY.BVViaPrimitive.natLog_two_le_logScale X)

/-- Concrete logarithmic-scale moving DHL, without a consecutiveness claim. -/
theorem eventually_twoDilate_dhl_10000_2 (a : Fin 10000 → ℕ)
    (hinj : Function.Injective a) (hmul : ∀ i, Nat.factorial 10000 ∣ a i)
    (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      1 < (Finset.univ.filter
        (fun i : Fin 10000 => (n + a i * twoDilate b X).Prime)).card := by
  exact eventually_dilated_dhl_10000_2 a hinj hmul (twoDilate b) _
    (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
    (Filter.Eventually.of_forall (twoDilate_pos b))
    (eventually_twoDilate_support b) (eventually_twoDilate_size b)

#print axioms eventually_separates_dilates
#print axioms dilates_admissible
#print axioms eventually_dilates_le_scale
#print axioms eventually_dilated_dhl_10000_2
#print axioms eventually_twoDilate_dhl_10000_2

end Maynard.SmoothDilates
