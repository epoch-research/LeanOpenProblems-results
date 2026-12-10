import Submission.RootMean.RootFieldLocalControl
import Submission.RootMean.LocalToGlobal

/-!
# Unconditional means for polynomial congruence-root counts

The root-field comparison, finite root lifting, ideal Möbius coefficients, and
local-to-global absolute convergence discharge all assumptions of the analytic
convolution transfer. These are root-count means, not the divisor-value mean
asserted in Erdős 975.
-/

open Polynomial Filter Finset
open scoped Topology

namespace RootMean975

/-- The canonical root-field correction is absolutely summable at one and has
strictly positive sum, for every nonconstant irreducible integer polynomial. -/
theorem correction_summable_and_pos_of_irreducible {f : ℤ[X]}
    (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    letI : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
    Summable (fun d : ℕ => ‖correction (RootField f) f d / (d : ℝ)‖) ∧
      0 < ∑' d : ℕ, correction (RootField f) f d / (d : ℝ) := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  obtain ⟨S, C, hC, hgood, _, hlocal⟩ := exists_rootField_correction_local_control hf hd
  have hm := correction_isMultiplicative (RootField f) f
  have hl : ∀ p : ℕ, p.Prime → Summable
      (fun k : ℕ => ‖correction (RootField f) f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) := by
    intro p hp
    exact (summable_nat_add_iff 1).mpr (hlocal p hp).1
  have hb : ∀ p : ℕ, p.Prime → p ∉ S →
      (∑' k : ℕ, ‖correction (RootField f) f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤
        (2 * C) / (p : ℝ) ^ 2 := fun p hp hS => (hgood p hp hS).2.2
  exact ⟨summable_norm_div_of_quadratic_local_bound hm hl S (2 * C) (by positivity) hb,
    tsum_div_pos_of_quadratic_local_bound hm hl S (2 * C) (by positivity) hb
      (fun p hp => (hlocal p hp).2)⟩

/-- The positive root-count mean input is unconditional for every nonconstant
irreducible polynomial in `ℤ[X]`. -/
theorem rootMeanInput_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) : RootMeanInput f := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  obtain ⟨hs, hp⟩ := correction_summable_and_pos_of_irreducible hf hd
  exact rootMeanInput_of_correction (RootField f) f hs hp

/-- A stronger statement: both the ordinary root count and its harmonic sum
have the same positive normalized limit. -/
theorem exists_pos_root_means {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    ∃ κ > (0 : ℝ),
      Tendsto (fun x : ℝ => (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) / x)
        atTop (𝓝 κ) ∧
      Tendsto (fun x : ℝ =>
        (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x)
        atTop (𝓝 κ) := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  obtain ⟨hs, hp⟩ := correction_summable_and_pos_of_irreducible hf hd
  let κ : ℝ := NumberField.dedekindZeta_residue (RootField f) *
    ∑' d : ℕ, correction (RootField f) f d / (d : ℝ)
  have hmean : Tendsto (fun x : ℝ => partialSum (rhoReal f) x / x) atTop (𝓝 κ) := by
    rw [← correction_mul_idealCoeff (RootField f) f]
    exact ideal_convolution_mean (RootField f) (correction (RootField f) f) hs
  have hnat : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, rhoReal f n) / N)
      atTop (𝓝 κ) := by
    simpa only [Function.comp_def, partialSum_nat] using hmean.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ⟨κ, mul_pos (NumberField.dedekindZeta_residue_pos (RootField f)) hp,
    by simpa only [partialSum_rhoReal] using hmean,
    by simpa only [partialSum_harmonicWeight_rhoReal] using logarithmic_mean (rhoReal f) hnat⟩

end RootMean975
