import Submission.GPY.ValueContourScale
import Submission.GPY.NonrealSiegelWalfisz

/-!
# Reducing the real-character obstruction to values at 1

This file isolates a uniform lower bound for `‖L(1,χ)‖` in polylogarithmic
conductor ranges and proves its implications for the real-character contour.
The classical Siegel lower bound implies it here; `SiegelValueEquivalence`
proves the converse, and `SiegelRealValue` proves the bound unconditionally.
The propositions are definitions, not axioms.
-/

open Complex Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 15000000
namespace GPY.RealValueReduction
open GPY.ValueContourScale GPY.CharacterValueZeroFree GPY.RealCharacterStripConstants
open GPY.CharacterContourScale GPY.NonrealSiegelWalfisz GPY.NonrealContourControl
open GPY.ZetaZeroFreeConstants GPY.ZetaThreeFourOne GPY.ContourScale GPY.ContourShift
open GPY.ScaleBounds GPY.CharacterContour GPY.PrimitiveCharacter GPY.VaughanReduction
open GPY.SWComponents GPY.ContourToSW

/-- A uniform lower bound in each polylogarithmic conductor range, stated as
a proposition.  It is proved later in `GPY.SmallGaps`. -/
def PolylogRealLValue : Prop :=
  ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q], q ∈ Finset.Icc 2 ⌊logScale N ^ D⌋₊ →
      ∀ χ ∈ primitiveSet q, χ ^ 2 = 1 →
        c / logScale (N + 1) ^ (1 / 8 : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖

/-- The standard Siegel lower bound for primitive real characters, stated
as a proposition and proved in `GPY.SiegelRealValue`. -/
def SiegelRealLValue : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 = 1 →
        c / (q : ℝ) ^ eps ≤ ‖DirichletCharacter.LFunction χ 1‖

/-- The classical arbitrary-exponent lower bound implies the polylogarithmic
lower bound needed by the slow contour.  The converse is proved separately. -/
theorem polylogRealLValue_of_siegel (hSiegel : SiegelRealLValue) : PolylogRealLValue := by
  intro D
  let eps : ℝ := 1 / (8 * ((D : ℝ) + 1))
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have heps : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨c, hc, hvalue⟩ := hSiegel eps heps
  refine ⟨c, hc, ?_⟩
  filter_upwards [] with N q hq0 hq χ hχ hsq
  let Q := logScale (N + 1)
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hLN : 0 ≤ logScale N := by have := logScale_ge_one N; linarith
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfloor : (q : ℝ) ≤ logScale N ^ D := by
    have hqle : q ≤ ⌊logScale N ^ D⌋₊ := (Finset.mem_Icc.mp hq).2
    have hcast : (q : ℝ) ≤ (⌊logScale N ^ D⌋₊ : ℝ) := by exact_mod_cast hqle
    exact hcast.trans (Nat.floor_le (pow_nonneg hLN _))
  have hqbound : (q : ℝ) ≤ Q ^ D := by
    have hmono := GPY.CharacterConvolution.logScale_mono (Nat.le_succ N)
    exact hfloor.trans (pow_le_pow_left₀ hLN hmono D)
  have hexponent : (D : ℝ) * eps ≤ 1 / 8 := by
    dsimp [eps]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (show 0 < 8 * ((D : ℝ) + 1) by positivity)).2
    nlinarith
  have hp : (q : ℝ) ^ eps ≤ Q ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ (Q ^ D) ^ eps := Real.rpow_le_rpow hqpos.le hqbound heps.le
      _ = Q ^ ((D : ℝ) * eps) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
      _ ≤ Q ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ hexponent
  have hQpow : 0 < Q ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hQp _
  calc
    _ ≤ c / (q : ℝ) ^ eps := div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hqpos _) hp
    _ ≤ ‖DirichletCharacter.LFunction χ 1‖ := hvalue q hq2 χ ((mem_primitiveSet χ).1 hχ) hsq

/-- A polylogarithmic value lower bound supplies uniform zero-free rectangles
and polynomial logarithmic-derivative bounds for the real-character branch. -/
theorem real_contour_control_of_value (hvalue : PolylogRealLValue) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ∈ Finset.Icc 2 ⌊logScale N ^ D⌋₊ →
        ∀ χ ∈ primitiveSet q, χ ^ 2 = 1 →
          ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
            DirichletCharacter.LFunction χ s ≠ 0 ∧
              ‖negLogDeriv χ s‖ ≤ C * logScale (N + 1) ^ 13 := by
  obtain ⟨A, hA, hreal⟩ := exists_zeta_real_norm_bound
  obtain ⟨c, hc, hv⟩ := hvalue D
  let C : ℝ := zetaD * valueStripConstant A * characterLogConstant D ^ 12 / min c 1
  have hA0 : 0 ≤ A := by linarith
  have hC : 0 ≤ C := by
    dsimp [C, valueStripConstant]
    have := zetaK_pos A hA0
    have := zetaD_pos
    have := characterLogConstant_ge_one D
    have : 0 < min c 1 := lt_min hc (by norm_num)
    positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hv, eventually_value_strip_contains_contour D A c hA0 hc] with N hvN hstrip q hq0 hq χ hχ hsq s hs
  let Q := logScale (N + 1)
  let H := contourHeight 1 N
  let M := characterHeightIndex D N
  let lval := contourValue c N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hLN : 0 ≤ logScale N := by have := logScale_ge_one N; linarith
  have hfloor : (q : ℝ) ≤ logScale N ^ D := by
    have hqle : q ≤ ⌊logScale N ^ D⌋₊ := (Finset.mem_Icc.mp hq).2
    have hcast : (q : ℝ) ≤ (⌊logScale N ^ D⌋₊ : ℝ) := by exact_mod_cast hqle
    exact hcast.trans (Nat.floor_le (pow_nonneg hLN _))
  have hqbound : (q : ℝ) ≤ Q ^ D := by
    have hmono := GPY.CharacterConvolution.logScale_mono (Nat.le_succ N)
    exact hfloor.trans (pow_le_pow_left₀ hLN hmono D)
  have hrect := Complex.mem_reProdIm.mp hs
  have hrelo : contourLeft 1 N ≤ s.re := hrect.1.1
  have hrehi : s.re ≤ contourRight N := hrect.1.2
  have him : |s.im| ≤ H := abs_le.mpr hrect.2
  have hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ) :=
    character_cutoff_le_index D N q hqbound s.im him
  have hχne : χ ≠ 1 := primitive_ne_one χ ((mem_primitiveSet χ).1 hχ) (by have := (Finset.mem_Icc.mp hq).1; omega)
  have hlval : 0 < lval := contourValue_pos c hc N
  have hlval1 : lval ≤ 1 := contourValue_le_one c hc N
  have hvalue' : lval ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    (contourValue_le_uncapped c N).trans (hvN q hq χ hχ hsq)
  obtain ⟨hz, hb⟩ := LFunction_logderiv_from_value χ hχne A hA hreal M
    (characterHeightIndex_pos D N) lval hlval hlval1 hvalue' s
    (hstrip.1.trans hrelo) (hrehi.trans hstrip.2) hcut
  refine ⟨hz, hb.trans ?_⟩
  simpa only [C, Q, M, lval] using value_contour_logderiv_bound D N A c hA0 hc

/-- The weak value bound implies the full real-character Siegel--Walfisz
estimate by the verified Perron contour argument. -/
theorem realCharacterSW_of_value (hvalue : PolylogRealLValue) : RealCharacterSW := by
  intro D B
  obtain ⟨C, hC, hbox⟩ := real_contour_control_of_value hvalue D
  obtain ⟨K, hK, hcharacter⟩ := exists_character_sum_bound_of_rectangle
  let A : ℝ := 4 + 4 * Real.exp 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  refine ⟨2 * (A * C) + 2 * K, by positivity, ?_⟩
  filter_upwards [hbox, eventually_contour_sizes 1 (by norm_num), eventually_edges_le 1 (by norm_num),
    eventually_polyHeight_le 1 (by norm_num) 13 B (A * C) hAC,
    eventually_polyHeight_le 1 (by norm_num) 2 B K hK.le] with N hbox hs he hpoly htrunc q hq χ hχ hsq
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  letI : NeZero q := ⟨by omega⟩
  have hχne : χ ≠ 1 := primitive_ne_one χ ((mem_primitiveSet χ).1 hχ) (by omega)
  let M : ℝ := C * logScale (N + 1) ^ 13
  have hM : 0 ≤ M := by
    dsimp [M]
    have := logScale_ge_one (N + 1)
    positivity
  have hz : ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
      DirichletCharacter.LFunction χ s ≠ 0 := fun s hs => (hbox q hq χ hχ hsq s hs).1
  have hm : ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
      ‖negLogDeriv χ s‖ ≤ M := fun s hs => (hbox q hq χ hχ hsq s hs).2
  have hrect := hcharacter q χ hχne N (contourLeft 1 N) (contourHeight 1 N) M
    hs.1 (by linarith [hs.2.2.1]) hs.2.2.2.2.2.2.1
    (by linarith [hs.2.2.2.2.2.2.2.1]) hM hz hm
  have hedge := he M hM
  have hedge' :
      (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft 1 N / contourLeft 1 N) *
          (2 * contourHeight 1 N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight 1 N) *
          (contourRight N - contourLeft 1 N)) ≤
      (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 13 / contourHeight 1 N := by
    calc
      _ ≤ A * M * ((N + 1 : ℕ) : ℝ) / contourHeight 1 N := hedge
      _ = _ := by dsimp [M]; ring
  calc
    _ ≤ (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft 1 N / contourLeft 1 N) *
          (2 * contourHeight 1 N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight 1 N) *
          (contourRight N - contourLeft 1 N)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight 1 N := hrect
    _ ≤ (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 13 / contourHeight 1 N +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight 1 N :=
      add_le_add_left hedge' _
    _ ≤ (2 * (A * C)) * (N : ℝ) / logScale N ^ B +
        (2 * K) * (N : ℝ) / logScale N ^ B := add_le_add hpoly htrunc
    _ = _ := by ring

/-- The requested cofinal `C = 0` gap statement follows from the single
explicit polylogarithmic real-character value bound. -/
theorem small_gap_of_polylog_real_L_value (hvalue : PolylogRealLValue) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_real_character_SW (realCharacterSW_of_value hvalue)

/-- The corresponding subsequence converges to zero, not merely to an
unspecified finite limit. -/
theorem zero_subsequence_of_polylog_real_L_value (hvalue : PolylogRealLValue) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_real_character_SW (realCharacterSW_of_value hvalue)

/-- The classical Siegel lower bound would also suffice. -/
theorem small_gap_of_siegel_real_L_value (hSiegel : SiegelRealLValue) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_polylog_real_L_value (polylogRealLValue_of_siegel hSiegel)

#print axioms polylogRealLValue_of_siegel
#print axioms real_contour_control_of_value
#print axioms realCharacterSW_of_value
#print axioms small_gap_of_polylog_real_L_value
#print axioms zero_subsequence_of_polylog_real_L_value
#print axioms small_gap_of_siegel_real_L_value
end GPY.RealValueReduction
