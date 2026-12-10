import Submission.Proof.SliceLineLift
import Submission.Proof.LayerWallReading
import Mathlib.RingTheory.LaurentSeries

/-! # The reading place on an intermediate Laurent-series field

Restriction of the `T`-adic valuation is already normalized: the field contains
the rational clock itself. Convert a congruence modulo `T²` to both `Reads`
statements for the existing function-field clock derivative.
-/
namespace Audit104.SliceLine
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall
open scoped LaurentSeries PowerSeries WithZero

variable {K : Type*} [Field K]

/-- The clock acts by its usual expansion at zero. Scope the Laurent-series
instance alone, not the general rational-function lift (which has diamonds). -/
scoped instance expansion : Algebra (RatFunc K) K⸨X⸩ := RatFunc.liftAlgebra _ _

variable (F : IntermediateField (RatFunc K) K⸨X⸩)

/-- Use the constants through the designated rational clock. This avoids two
nondefinitionally equal scalar actions on the ambient Hahn series. -/
scoped instance fieldConstants : Algebra K F :=
  ((algebraMap (RatFunc K) F).comp (algebraMap K (RatFunc K))).toAlgebra

scoped instance clockTower : IsScalarTower K (RatFunc K) F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem expansion_const (a : K) : algebraMap (RatFunc K) K⸨X⸩ (algebraMap K (RatFunc K) a) =
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a) := by
  change algebraMap (RatFunc K) K⸨X⸩ (RatFunc.C a) = _
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply (Polynomial K)]
  simp

private theorem coe_const (a : K) : ((algebraMap K F a : F) : K⸨X⸩) =
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a) := expansion_const a

/-- The actual normalized place, not just a specialization of polynomial rings. -/
def seriesPlace : Place K F where
  valuation := Valuation.comap F.val.toRingHom Valued.v
  valuation_surjective := by
    intro γ
    rcases eq_or_ne γ 0 with rfl | hn
    · exact ⟨0, map_zero _⟩
    · refine ⟨(clock K F) ^ (-WithZero.log γ), ?_⟩
      change Valued.v (F.val ((clock K F) ^ _)) = _
      rw [map_zpow₀]; change Valued.v ((algebraMap (RatFunc K) K⸨X⸩ RatFunc.X) ^ _) = _
      rw [RatFunc.coe_X, ← RatFunc.single_zpow, LaurentSeries.valuation_single_zpow,
        neg_neg, WithZero.exp_log hn]
  isTrivialOn := by
    apply _root_.Valuation.IsTrivialOn.of_le_one; intro a
    change Valued.v ((algebraMap K F a : F) : K⸨X⸩) ≤ 1
    rw [coe_const]
    simpa using (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 0)
      (PowerSeries.C a)).mpr (by simp)

theorem ord_clock : (seriesPlace F).ord (clock K F) = 1 := by
  rw [Place.ord_def]
  change -WithZero.log (Valued.v ((algebraMap (RatFunc K) K⸨X⸩) RatFunc.X)) = _
  rw [RatFunc.coe_X, LaurentSeries.valuation_single_zpow]; simp

/-- The actual pair of ordinary readings from a single second-order congruence. -/
theorem reads_of_series [IsAlgClosed K] [CharZero K] [FunctionField K F]
    {y : F} {g : K⟦X⟧} (hy : (y : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K g)
    (z w : K) (hg : g - linearSeries z w ∈ jetIdeal K) :
    Reads (seriesPlace F) y z ∧ Reads (seriesPlace F) (clockDeriv K F y) w := by
  let P := seriesPlace F
  have ht : P.ord (clock K F) = 1 := ord_clock F
  have hu : Above P (clock K F) (some 0) := by simp [ht]
  apply reads_of_taylor P (clock_transcendental K F) hu
  simp only [map_zero, sub_zero, cast_ramificationIdx P hu, baseUniformizer, ht]
  let δ := y - (algebraMap K F z + algebraMap K F w * clock K F)
  change AtLeast P (1+1) δ
  rcases eq_or_ne δ 0 with h | h
  · exact Or.inl h
  apply Or.inr
  have hv : P.valuation δ ≤ WithZero.exp (-(2 : ℤ)) := by
    have he : F.val δ = HahnSeries.ofPowerSeries ℤ K (g-linearSeries z w) := by
      simp only [δ,linearSeries,map_sub,map_add,map_mul]
      change (y : K⸨X⸩) - _ = _
      rw [hy]; congr 2
      · exact coe_const F z
      · rw [show F.val (algebraMap K F w) = _ from coe_const F w]
        congr 1; exact RatFunc.coe_X.trans PowerSeries.coe_X.symm
    change Valued.v (F.val δ) ≤ _; rw [he]
    apply (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 2) _).mpr
    rwa [jetIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hg
  rw [P.valuation_eq_exp_neg_ord h, WithZero.exp_le_exp] at hv; omega

end
end Audit104.SliceLine
