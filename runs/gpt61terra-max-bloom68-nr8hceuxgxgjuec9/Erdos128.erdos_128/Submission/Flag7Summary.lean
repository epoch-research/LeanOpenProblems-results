import Submission.Flag7Certificate
import Submission.Flag7CatalogUnique

/-!
# Results of the exact seven-point certificate

This optional summary connects the checked residual counts and minimum to the
actual local SOS coefficients. The imported catalog-uniqueness theorem shows
that its 107 entries are exactly the seven-vertex triangle-free graph types.
The weighted inequality itself is `Flag7Certificate.weighted_triangle_free_19over80`.
-/

set_option Elab.async false

namespace FiniteFlagAlgebra.Flag7Summary

open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Certificate
open FiniteFlagAlgebra.Flag7ResidualData
open scoped BigOperators

/-- The exact rational coefficient remaining after subtracting all 17 SOS
blocks from the target on a catalog representative. -/
def residual (i : Fin 107) : ℚ :=
  target ℚ (Flag7Catalog.representative i) -
    ∑ b, (blocks b).coefficient (Flag7Catalog.representative i)

/-- The computed table is the actual certificate residual. -/
theorem residual_value (i : Fin 107) : residual i = residualValues i :=
  residual_exact i

/-- Exactly 71 of the 107 pairwise non-isomorphic triangle-free seven-vertex
representatives have zero residual; the other 36 have positive residual. -/
theorem residual_counts_actual :
    (Finset.univ.filter (fun i : Fin 107 => residual i = 0)).card = 71 ∧
    (Finset.univ.filter (fun i : Fin 107 => 0 < residual i)).card = 36 := by
  simpa only [residual_value] using residual_counts

/-- The smallest positive actual residual is attained and bounds every
nonzero residual from below. -/
theorem leastPositive_actual :
    0 < leastPositive ∧ (∃ i : Fin 107, residual i = leastPositive) ∧
      (∀ i : Fin 107, residual i = 0 ∨ leastPositive ≤ residual i) := by
  simpa only [residual_value] using leastPositive_spec

/-- The same exact positive gap holds for every labeled simple triangle-free
seven-position table, not only the catalog representatives. -/
theorem local_zero_or_gap (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) :
    target ℚ D - (∑ b, (blocks b).coefficient D) = 0 ∨
      leastPositive ≤ target ℚ D - (∑ b, (blocks b).coefficient D) := by
  obtain ⟨i, hi⟩ := local_residual_in_table D hs ht
  rw [hi]
  exact leastPositive_spec.2.2 i

/-- The total local coefficient of the 17 PSD blocks, cast to the reals. -/
def sosCoefficient (D : Configuration (Fin 7) Unit) : ℝ :=
  ∑ b, (((blocks b).coefficient D : ℚ) : ℝ)

/-- The local remainder, with the exact rational value cast to the reals. -/
def residualCoefficient (D : Configuration (Fin 7) Unit) : ℝ :=
  ((target ℚ D - ∑ b, (blocks b).coefficient D : ℚ) : ℝ)

/-- The seven-point target is exactly the SOS plus residual, with no
admissibility or weight-normalization assumptions. -/
theorem density_decomposition {V : Type*} [Fintype V]
    (wt : V → ℝ) (H : Configuration V Unit) :
    density wt H (target ℝ) =
      density wt H sosCoefficient + density wt H residualCoefficient := by
  have heq (D : Configuration (Fin 7) Unit) :
      target ℝ D = sosCoefficient D + residualCoefficient D := by
    rw [target_rat_cast]
    simp only [sosCoefficient, residualCoefficient, Rat.cast_sub, Rat.cast_sum]
    ring
  calc
    density wt H (target ℝ) =
        density wt H (fun D => sosCoefficient D + residualCoefficient D) := by
      congr 1
      funext D
      exact heq D
    _ = density wt H sosCoefficient + density wt H residualCoefficient := by
      exact average_add wt _ _

/-- Explicit global exact identity for the requested motif polynomial. -/
theorem polynomial_decomposition {V : Type*} [Fintype V]
    (wt : V → ℝ) (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) -
      (3 / 2) * (rho wt H)^2 + (6 / 25) * rho wt H =
        density wt H sosCoefficient + density wt H residualCoefficient := by
  rw [← density_target wt hunit H]
  exact density_decomposition wt H

/-- The SOS density is nonnegative on every finite weighted graph. -/
theorem sos_density_nonnegative {V : Type*} [Fintype V]
    (wt : V → ℝ) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) : 0 ≤ density wt H sosCoefficient :=
  total_sos_nonnegative_real wt hwt hunit H

/-- The residual density is nonnegative on every simple triangle-free graph;
weights need not be normalized for this part. -/
theorem residual_density_nonnegative {V : Type*} [Fintype V]
    (wt : V → ℝ) (hwt : ∀ v, 0 ≤ wt v) (H : Configuration V Unit)
    (hs : H.Simple) (ht : H.TriangleFree) :
    0 ≤ density wt H residualCoefficient := by
  unfold density
  apply average_nonneg wt hwt
  intro s
  have hc := local_check_of_representatives representative_check
    (H.pull s) (hs.pull s) (ht.pull s)
  change 0 ≤ (((target ℚ (H.pull s) - ∑ b, (blocks b).coefficient (H.pull s) : ℚ) : ℝ))
  exact_mod_cast sub_nonneg.mpr hc

end FiniteFlagAlgebra.Flag7Summary
