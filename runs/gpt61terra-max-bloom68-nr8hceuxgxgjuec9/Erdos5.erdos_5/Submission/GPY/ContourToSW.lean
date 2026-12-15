import Submission.GPY.ContourScale
import Submission.GPY.CombinedSmallGaps

/-!
# From quantitative zero-free rectangles to Siegel--Walfisz and GPY

This file isolates two *unproved propositions*: uniform zero-free rectangles
with polynomial logarithmic-derivative bounds for (1) the pole-removed zeta
function and (2) primitive nonprincipal characters of polylogarithmic
conductor.  It proves, using the verified Perron and contour estimates, that
these propositions imply the quantitative PNT and nonprincipal
Siegel--Walfisz components, respectively.  Consequently they also imply the
cofinal `C = 0` GPY conclusion.  The propositions are explicit assumptions,
not axioms and not unconditional theorems.

The classical route to the nonprincipal proposition needs a quantitative
zero-free region, a logarithmic-derivative bound, and a Siegel-type bound to
exclude an exceptional real zero in this conductor range.
-/

open Complex Real Set Filter Finset
open scoped Topology ArithmeticFunction
set_option maxHeartbeats 10000000
namespace GPY.ContourToSW
open GPY.ScaleBounds GPY.ContourScale GPY.ContourShift GPY.CharacterContour
open GPY.PrincipalContour GPY.PrimitiveCharacter GPY.PrimePowersCharacters
open GPY.SWComponents GPY.SmallConductors GPY.CombinedSmallGaps GPY.VaughanReduction

/-- **Unproved principal contour input**: a zero-free rectangle for the
pole-removed zeta function with polynomial logarithmic-derivative growth. -/
def ZetaContourControl : Prop :=
  ∃ (a C : ℝ) (m : ℕ), 0 < a ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
      zetaRegularized s ≠ 0 ∧
        ‖zetaRegularizedLogDeriv s‖ ≤ C * logScale (N + 1) ^ m

/-- **Unproved nonprincipal contour input**: for each fixed logarithmic
conductor range, the same kind of rectangle and polynomial bound hold
uniformly for all primitive characters in that range. -/
def NonprincipalContourControl : Prop :=
  ∀ D : ℕ, ∃ (a C : ℝ) (m : ℕ), 0 < a ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q], q ∈ Finset.Icc 2 ⌊logScale N ^ D⌋₊ →
      ∀ χ ∈ primitiveSet q,
        ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
          DirichletCharacter.LFunction χ s ≠ 0 ∧
            ‖negLogDeriv χ s‖ ≤ C * logScale (N + 1) ^ m

/-- The nonprincipal rectangle input implies the exact uniform character-sum
component of Siegel--Walfisz, with an arbitrary fixed logarithmic saving. -/
theorem nonprincipalSW_of_contourControl (hcontrol : NonprincipalContourControl) :
    NonprincipalSiegelWalfisz := by
  intro D B
  obtain ⟨a, C, m, ha, hC, hbox⟩ := hcontrol D
  obtain ⟨K, hK, hcharacter⟩ := exists_character_sum_bound_of_rectangle
  let A : ℝ := 4 + 4 * Real.exp 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  refine ⟨2 * (A * C) + 2 * K, by positivity, ?_⟩
  filter_upwards [hbox, eventually_contour_sizes a ha, eventually_edges_le a ha,
    eventually_polyHeight_le a ha m B (A * C) hAC,
    eventually_polyHeight_le a ha 2 B K hK.le] with N hbox hs he hpoly htrunc q hq χ hχ
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  letI : NeZero q := ⟨by omega⟩
  have hχne : χ ≠ 1 := primitive_ne_one χ ((mem_primitiveSet χ).1 hχ) (by omega)
  let M : ℝ := C * logScale (N + 1) ^ m
  have hM : 0 ≤ M := by
    dsimp [M]
    have := logScale_ge_one (N + 1)
    positivity
  have hz : ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
      DirichletCharacter.LFunction χ s ≠ 0 := fun s hs => (hbox q hq χ hχ s hs).1
  have hm : ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
      ‖negLogDeriv χ s‖ ≤ M := fun s hs => (hbox q hq χ hχ s hs).2
  have hrect := hcharacter q χ hχne N (contourLeft a N) (contourHeight a N) M
    hs.1 (by linarith [hs.2.2.1]) hs.2.2.2.2.2.2.1
    (by linarith [hs.2.2.2.2.2.2.2.1]) hM hz hm
  have hedge := he M hM
  have hedge' :
      (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft a N / contourLeft a N) *
          (2 * contourHeight a N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight a N) *
          (contourRight N - contourLeft a N)) ≤
      (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N := by
    calc
      _ ≤ A * M * ((N + 1 : ℕ) : ℝ) / contourHeight a N := hedge
      _ = _ := by dsimp [M]; ring
  calc
    _ ≤ (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft a N / contourLeft a N) *
          (2 * contourHeight a N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight a N) *
          (contourRight N - contourLeft a N)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight a N := hrect
    _ ≤ (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight a N :=
      add_le_add_left hedge' _
    _ ≤ (2 * (A * C)) * (N : ℝ) / logScale N ^ B +
        (2 * K) * (N : ℝ) / logScale N ^ B := add_le_add hpoly htrunc
    _ = _ := by ring

/-- The principal rectangle input implies the quantitative PNT component,
with an arbitrary fixed logarithmic saving. -/
theorem quantitativePNT_of_contourControl (hcontrol : ZetaContourControl) : QuantitativePNT := by
  intro B
  obtain ⟨a, C, m, ha, hC, hbox⟩ := hcontrol
  obtain ⟨K, hK, hpsi⟩ := exists_psi_bound_of_rectangle
  let A : ℝ := 4 + 4 * Real.exp 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  let P : ℝ := 2 * Real.exp 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨2 * (A * C) + 2 * K + 2 * P + 1, by positivity, ?_⟩
  filter_upwards [hbox, eventually_contour_sizes a ha, eventually_edges_le a ha,
    eventually_polyHeight_le a ha m B (A * C) hAC,
    eventually_polyHeight_le a ha 2 B K hK.le,
    eventually_polyHeight_le a ha 0 B P hP,
    eventually_poleTail_le a ha, eventually_one_le_normalized B] with
      N hbox hs he hpoly htrunc hpdiv hpole hone
  let M : ℝ := C * logScale (N + 1) ^ m
  have hM : 0 ≤ M := by
    dsimp [M]
    have := logScale_ge_one (N + 1)
    positivity
  have hz : ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
      zetaRegularized s ≠ 0 := fun s hs => (hbox s hs).1
  have hm : ∀ s ∈ contourRectangle (contourLeft a N) (contourRight N) (contourHeight a N),
      ‖zetaRegularizedLogDeriv s‖ ≤ M := fun s hs => (hbox s hs).2
  have hrect := hpsi N (contourLeft a N) (contourHeight a N) M
    hs.1 (by linarith [hs.2.2.1]) hs.2.2.2.2.2.2.1
    (by linarith [hs.2.2.2.2.2.2.2.1]) hM hz hm
  have hedge := he M hM
  have hedge' :
      (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft a N / contourLeft a N) *
          (2 * contourHeight a N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight a N) *
          (contourRight N - contourLeft a N)) ≤
      (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N := by
    calc
      _ ≤ A * M * ((N + 1 : ℕ) : ℝ) / contourHeight a N := hedge
      _ = _ := by dsimp [M]; ring
  simp only [pow_zero, mul_one] at hpdiv
  have hpole' : 2 * (GPY.PerronHalf.halfCutoff N) ^ contourRight N /
      (Real.pi * contourHeight a N * Real.log (GPY.PerronHalf.halfCutoff N)) ≤
      P * ((N + 1 : ℕ) : ℝ) / contourHeight a N := hpole
  have hbound : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
      (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N +
      K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight a N +
      1 + P * ((N + 1 : ℕ) : ℝ) / contourHeight a N := by
    change |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
      (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft a N / contourLeft a N) *
          (2 * contourHeight a N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight a N) *
          (contourRight N - contourLeft a N)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight a N +
        (1 / 2 + 2 * (GPY.PerronHalf.halfCutoff N) ^ contourRight N /
          (Real.pi * contourHeight a N * Real.log (GPY.PerronHalf.halfCutoff N))) at hrect
    linarith
  calc
    _ ≤ (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight a N +
        1 + P * ((N + 1 : ℕ) : ℝ) / contourHeight a N := hbound
    _ ≤ (2 * (A * C)) * (N : ℝ) / logScale N ^ B +
        (2 * K) * (N : ℝ) / logScale N ^ B +
        (N : ℝ) / logScale N ^ B + (2 * P) * (N : ℝ) / logScale N ^ B :=
      add_le_add (add_le_add (add_le_add hpoly htrunc) hone) hpdiv
    _ = _ := by ring

/-- Both contour inputs together supply the small-conductor SW proposition. -/
theorem smallConductorSW_of_contourControls
    (hzeta : ZetaContourControl) (hcharacters : NonprincipalContourControl) :
    SmallConductorSiegelWalfisz :=
  maximalSW_iff_components.mpr
    ⟨quantitativePNT_of_contourControl hzeta, nonprincipalSW_of_contourControl hcharacters⟩

/-- In particular, those explicit analytic inputs imply the actual `C=0`
cofinal gap statement; no local GPY estimate remains as a hypothesis. -/
theorem small_gap_of_contourControls
    (hzeta : ZetaContourControl) (hcharacters : NonprincipalContourControl) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_small_conductor_SW (smallConductorSW_of_contourControls hzeta hcharacters)

#print axioms nonprincipalSW_of_contourControl
#print axioms quantitativePNT_of_contourControl
#print axioms smallConductorSW_of_contourControls
#print axioms small_gap_of_contourControls
end GPY.ContourToSW
