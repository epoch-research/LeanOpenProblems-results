import Submission.Maynard.IndependentCollisions

/-!
# Evaluation of the multidimensional mass diagonal

The independent-coordinate logarithmic box limit, together with the
power-saving squarefree collision bound, evaluates the actual Maynard mass
`y`-diagonal for every bounded continuous test supported in the unit
simplex.  The product cutoff is exact on the support of the test.  This is
an unconditional fixed-tuple arithmetic ingredient; the prime-coordinate
slice evaluation and a positive sieve margin are not asserted here.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.MassDiagonalEvaluation

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.CollisionBudget
open Maynard.IndependentCollisions Maynard.WheelProductLimit Maynard.RelativeErrors
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open GPY.DivisorHarmonic GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- A positive vector whose normalized logarithms lie in the simplex obeys
the multiplicative cutoff. -/
theorem product_le_of_log_simplex {k R : ℕ} (hR : 2 ≤ R) (u : Fin k → ℕ)
    (hpos : ∀ i, 0 < u i)
    (hsimplex : (fun i => Real.log (u i : ℝ) / Real.log (R : ℝ)) ∈ simplex k) :
    (∏ i, u i) ≤ R := by
  have hRreal : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos hRreal
  have hRpos : (0 : ℝ) < R := by linarith
  have hprodpos : (0 : ℝ) < ((∏ i, u i : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos (fun i hi => hpos i))
  have hsum : (∑ i : Fin k, Real.log (u i : ℝ)) / Real.log (R : ℝ) ≤ 1 := by
    rw [Finset.sum_div]
    exact hsimplex.2
  have hlogprod : Real.log (((∏ i, u i : ℕ) : ℝ)) =
      ∑ i : Fin k, Real.log (u i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i hi
    exact_mod_cast (hpos i).ne'
  have hlogle : Real.log (((∏ i, u i : ℕ) : ℝ)) ≤ Real.log (R : ℝ) := by
    rw [hlogprod]
    have h := (div_le_iff₀ hlogR).mp hsum
    linarith
  exact_mod_cast ((Real.log_le_log_iff hprodpos hRpos).mp hlogle)

/-- A nonzero independent squarefree sample of a simplex-supported test is
in the actual valid vector support. -/
theorem valid_of_nonzero_squarefree_sample {k R W : ℕ} (hR : 2 ≤ R)
    (F : (Fin k → ℝ) → ℝ) (hsupp : Function.support F ⊆ simplex k)
    {u : Fin k → ℕ} (hu : u ∈ boxTuples k R)
    (hw : vectorHarmonicWeight W u ≠ 0) (hF : sampledY R F u ≠ 0)
    (hsq : Squarefree (∏ i, u i)) : u ∈ validVectors k R W := by
  have hbox : ∀ i, 0 < u i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)).1
  have hc : Nat.Coprime W (∏ i, u i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    exact (coordinate_conditions_of_vectorWeight_ne_zero hw i).2
  have hx : (fun i => Real.log (u i : ℝ) / Real.log (R : ℝ)) ∈ simplex k := by
    apply hsupp
    exact Function.mem_support.mpr hF
  exact mem_validVectors_iff.mpr ⟨hbox, product_le_of_log_simplex hR u hbox hx, hsq, hc⟩

/-- The actual mass diagonal is the valid part of the independent weighted
box sum. -/
theorem sampledMassDiagonal_eq_valid_box {k R W : ℕ} (F : (Fin k → ℝ) → ℝ) :
    sampledMassDiagonal R W F =
      ∑ u ∈ boxTuples k R, if u ∈ validVectors k R W then
        vectorHarmonicWeight W u * (sampledY R F u) ^ 2 else 0 := by
  have hfilter : (boxTuples k R).filter (fun u => u ∈ validVectors k R W) =
      validVectors k R W := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hu
      exact ⟨(Finset.mem_filter.mp hu).1, hu⟩
  rw [← Finset.sum_filter, hfilter]
  unfold sampledMassDiagonal
  apply Finset.sum_congr rfl
  intro u hu
  rw [vectorHarmonicWeight_of_valid hu]
  ring

/-- Pointwise comparison between the missing valid-support term and the
nonsquarefree collision weight. -/
theorem invalid_sample_le_bad {k R W : ℕ} (hR : 2 ≤ R)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (hsupp : Function.support F ⊆ simplex k)
    {u : Fin k → ℕ} (hu : u ∈ boxTuples k R) :
    (if u ∈ validVectors k R W then 0 else
      vectorHarmonicWeight W u * (sampledY R F u) ^ 2) ≤
    (if Squarefree (∏ i, u i) then 0 else vectorHarmonicWeight W u) := by
  have hw0 := vectorHarmonicWeight_nonneg W u
  have hf : (sampledY R F u) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hF _)
  by_cases hv : u ∈ validVectors k R W
  · simp only [hv, if_true]
    split_ifs <;> simp [hw0]
  · simp only [hv, if_false]
    by_cases hs : Squarefree (∏ i, u i)
    · simp only [hs, if_true]
      by_cases hw : vectorHarmonicWeight W u = 0
      · simp [hw]
      · by_cases hsample : sampledY R F u = 0
        · simp [hsample]
        · exact (hv (valid_of_nonzero_squarefree_sample hR F hsupp hu hw hsample hs)).elim
    · simp only [hs, if_false]
      nlinarith

/-- The finite difference between the independent box sample and the actual
mass diagonal is nonnegative and bounded by the nonsquarefree weight. -/
theorem independentBox_sub_massDiagonal_le {k R W : ℕ} (hR : 2 ≤ R)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (hsupp : Function.support F ⊆ simplex k) :
    0 ≤ independentBoxSum k R W (fun x => F x ^ 2) - sampledMassDiagonal R W F ∧
    independentBoxSum k R W (fun x => F x ^ 2) - sampledMassDiagonal R W F ≤
      badSquarefreeMass k W R := by
  have heq : independentBoxSum k R W (fun x => F x ^ 2) - sampledMassDiagonal R W F =
      ∑ u ∈ boxTuples k R, if u ∈ validVectors k R W then 0 else
        vectorHarmonicWeight W u * (sampledY R F u) ^ 2 := by
    rw [sampledMassDiagonal_eq_valid_box F]
    unfold independentBoxSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    change vectorHarmonicWeight W u * (sampledY R F u) ^ 2 -
      (if u ∈ validVectors k R W then vectorHarmonicWeight W u * (sampledY R F u) ^ 2 else 0) = _
    by_cases hv : u ∈ validVectors k R W <;> simp [hv]
  rw [heq]
  constructor
  · apply Finset.sum_nonneg
    intro u hu
    split_ifs
    · norm_num
    · exact mul_nonneg (vectorHarmonicWeight_nonneg W u) (sq_nonneg _)
  · unfold badSquarefreeMass
    exact Finset.sum_le_sum (fun u hu => invalid_sample_le_bad hR F hF hsupp hu)

/-- The actual sampled Maynard mass diagonal converges to the unit-cube
mass integral on the natural growing-wheel scale. -/
theorem tendsto_sampledMassDiagonal (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (F : (Fin k → ℝ) →ᵇ ℝ) (hF : ∀ x, |F x| ≤ 1)
    (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ => sampledMassDiagonal (level δ X) (wheel X) F /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (unitMass k F)) := by
  have hbox := tendsto_independentBox_density_normalized k δ hδ (F ^ 2)
  have hFpow : (⇑(F ^ 2) : (Fin k → ℝ) → ℝ) = fun x => F x ^ 2 := by
    funext x
    simp
  rw [hFpow] at hbox
  have hbox' : Tendsto (fun X : ℕ =>
      independentBoxSum k (level δ X) (wheel X) (fun x => F x ^ 2) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (unitMass k F)) := by
    simpa only [BoundedContinuousFunction.pow_apply, mul_pow, unitMass] using hbox
  have hbad := tendsto_badSquarefreeMass_relative k (level δ)
  have herr : Tendsto (fun X : ℕ =>
      (independentBoxSum k (level δ X) (wheel X) (fun x => F x ^ 2) -
        sampledMassDiagonal (level δ X) (wheel X) F) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hbad
    · filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      have hdiff := independentBox_sub_massDiagonal_le (W := wheel X) hX F hF hsupp
      exact div_nonneg hdiff.1 (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
        have := logScale_ge_one (level δ X); linarith) _))
    · filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      exact div_le_div_of_nonneg_right
        (independentBox_sub_massDiagonal_le (W := wheel X) hX F hF hsupp).2
        (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
          have := logScale_ge_one (level δ X); linarith) _))
  have hlim := hbox'.sub herr
  have hlim' : Tendsto (fun X : ℕ =>
      independentBoxSum k (level δ X) (wheel X) (fun x => F x ^ 2) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k) -
      (independentBoxSum k (level δ X) (wheel X) (fun x => F x ^ 2) -
        sampledMassDiagonal (level δ X) (wheel X) F) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (unitMass k F)) := by simpa only [sub_zero] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms product_le_of_log_simplex
#print axioms valid_of_nonzero_squarefree_sample
#print axioms independentBox_sub_massDiagonal_le
#print axioms tendsto_sampledMassDiagonal

end Maynard.MassDiagonalEvaluation
