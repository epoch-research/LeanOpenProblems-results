import Submission.GPY.NonrealContourControl

/-!
# Nonreal Siegel--Walfisz and the remaining real-character input

The verified nonreal contour bounds imply Siegel--Walfisz estimates for all
primitive characters `χ` with `χ² ≠ 1`.  Combined with the unconditional
quantitative PNT, this reduces the exact GPY small-gap conclusion to the
explicit remaining Siegel--Walfisz estimate for primitive real characters
(`χ² = 1`).  That estimate is a theorem hypothesis here and is proved later
in `GPY.UnconditionalDistribution`; it is not an axiom.
-/

open Complex Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.NonrealSiegelWalfisz
open GPY.NonrealContourControl GPY.ContourScale GPY.ContourShift GPY.CharacterContour
open GPY.PrimitiveCharacter GPY.PrimePowersCharacters GPY.ScaleBounds GPY.SWComponents
open GPY.ZetaContourControl GPY.CombinedSmallGaps

/-- The endpoint Siegel--Walfisz estimate restricted to characters whose
square is nonprincipal. -/
def NonrealCharacterSW : Prop :=
  ∀ D B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ q ∈ Finset.Icc 2 ⌊logScale T ^ D⌋₊,
      ∀ χ ∈ primitiveSet q, χ ^ 2 ≠ 1 →
        ‖psiCharacterSum q T χ‖ ≤ C * (T : ℝ) / logScale T ^ B

/-- The endpoint estimate for primitive characters satisfying `χ² = 1`.
This isolates the real-character/possible exceptional-zero case; it is
proved later in `GPY.UnconditionalDistribution`. -/
def RealCharacterSW : Prop :=
  ∀ D B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ q ∈ Finset.Icc 2 ⌊logScale T ^ D⌋₊,
      ∀ χ ∈ primitiveSet q, χ ^ 2 = 1 →
        ‖psiCharacterSum q T χ‖ ≤ C * (T : ℝ) / logScale T ^ B

/-- The nonreal primitive-character endpoint estimates are unconditional. -/
theorem nonrealCharacterSW : NonrealCharacterSW := by
  intro D B
  obtain ⟨C, hC, hbox⟩ := nonreal_contour_control D
  obtain ⟨K, hK, hcharacter⟩ := exists_character_sum_bound_of_rectangle
  let A : ℝ := 4 + 4 * Real.exp 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  refine ⟨2 * (A * C) + 2 * K, by positivity, ?_⟩
  filter_upwards [hbox, eventually_contour_sizes 1 (by norm_num), eventually_edges_le 1 (by norm_num),
    eventually_polyHeight_le 1 (by norm_num) 9 B (A * C) hAC,
    eventually_polyHeight_le 1 (by norm_num) 2 B K hK.le] with N hbox hs he hpoly htrunc q hq χ hχ hsq
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  letI : NeZero q := ⟨by omega⟩
  have hχne : χ ≠ 1 := by intro heq; apply hsq; simp [heq]
  let M : ℝ := C * logScale (N + 1) ^ 9
  have hM : 0 ≤ M := by
    dsimp [M]
    have := logScale_ge_one (N + 1)
    positivity
  have hz : ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
      DirichletCharacter.LFunction χ s ≠ 0 := fun s hs => (hbox q hq χ hsq s hs).1
  have hm : ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
      ‖negLogDeriv χ s‖ ≤ M := fun s hs => (hbox q hq χ hsq s hs).2
  have hrect := hcharacter q χ hχne N (contourLeft 1 N) (contourHeight 1 N) M
    hs.1 (by linarith [hs.2.2.1]) hs.2.2.2.2.2.2.1
    (by linarith [hs.2.2.2.2.2.2.2.1]) hM hz hm
  have hedge := he M hM
  have hedge' :
      (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft 1 N / contourLeft 1 N) *
          (2 * contourHeight 1 N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight 1 N) *
          (contourRight N - contourLeft 1 N)) ≤
      (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 9 / contourHeight 1 N := by
    calc
      _ ≤ A * M * ((N + 1 : ℕ) : ℝ) / contourHeight 1 N := hedge
      _ = _ := by dsimp [M]; ring
  calc
    _ ≤ (M * (GPY.PerronHalf.halfCutoff N) ^ contourLeft 1 N / contourLeft 1 N) *
          (2 * contourHeight 1 N) +
        2 * ((M * (GPY.PerronHalf.halfCutoff N) ^ contourRight N / contourHeight 1 N) *
          (contourRight N - contourLeft 1 N)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight 1 N := hrect
    _ ≤ (A * C) * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 9 / contourHeight 1 N +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / contourHeight 1 N :=
      add_le_add_left hedge' _
    _ ≤ (2 * (A * C)) * (N : ℝ) / logScale N ^ B +
        (2 * K) * (N : ℝ) / logScale N ^ B := add_le_add hpoly htrunc
    _ = _ := by ring

/-- Splitting the nonprincipal estimate by `χ² = 1` is exact. -/
theorem nonprincipalSW_iff_real_and_nonreal :
    NonprincipalSiegelWalfisz ↔ RealCharacterSW ∧ NonrealCharacterSW := by
  constructor
  · intro h
    constructor
    · intro D B
      obtain ⟨C, hC, he⟩ := h D B
      refine ⟨C, hC, ?_⟩
      filter_upwards [he] with T hT q hq χ hχ hsq
      exact hT q hq χ hχ
    · intro D B
      obtain ⟨C, hC, he⟩ := h D B
      refine ⟨C, hC, ?_⟩
      filter_upwards [he] with T hT q hq χ hχ hsq
      exact hT q hq χ hχ
  · rintro ⟨hr, hn⟩ D B
    obtain ⟨Cr, hCr, her⟩ := hr D B
    obtain ⟨Cn, hCn, hen⟩ := hn D B
    refine ⟨Cr + Cn, by linarith, ?_⟩
    filter_upwards [her, hen] with T hR hN q hq χ hχ
    have hscale : 0 ≤ (T : ℝ) / logScale T ^ B := by
      have := logScale_ge_one T
      positivity
    by_cases hsq : χ ^ 2 = 1
    · have h := hR q hq χ hχ hsq
      have hplus := mul_nonneg hCn hscale
      calc
        _ ≤ Cr * (T : ℝ) / logScale T ^ B := h
        _ = Cr * ((T : ℝ) / logScale T ^ B) := by ring
        _ ≤ (Cr + Cn) * ((T : ℝ) / logScale T ^ B) := by nlinarith
        _ = _ := by ring
    · have h := hN q hq χ hχ hsq
      have hplus := mul_nonneg hCr hscale
      calc
        _ ≤ Cn * (T : ℝ) / logScale T ^ B := h
        _ = Cn * ((T : ℝ) / logScale T ^ B) := by ring
        _ ≤ (Cr + Cn) * ((T : ℝ) / logScale T ^ B) := by nlinarith
        _ = _ := by ring

/-- Since the nonreal estimates are proved, nonprincipal Siegel--Walfisz
is exactly the remaining real-character input. -/
theorem nonprincipalSW_iff_real : NonprincipalSiegelWalfisz ↔ RealCharacterSW := by
  rw [nonprincipalSW_iff_real_and_nonreal]
  exact ⟨And.left, fun h => ⟨h, nonrealCharacterSW⟩⟩

/-- The exact cofinal `C = 0` prime-gap conclusion, conditional only on the
explicit real-character Siegel--Walfisz estimate. -/
theorem small_gap_of_real_character_SW (hSW : RealCharacterSW) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_nonprincipal_SW (nonprincipalSW_iff_real.mpr hSW)

/-- The same single input yields a strictly increasing subsequence whose
normalized gaps converge to zero, not merely to an unspecified limit. -/
theorem zero_subsequence_of_real_character_SW (hSW : RealCharacterSW) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_nonprincipal_SW (nonprincipalSW_iff_real.mpr hSW)

#print axioms nonrealCharacterSW
#print axioms nonprincipalSW_iff_real_and_nonreal
#print axioms nonprincipalSW_iff_real
#print axioms small_gap_of_real_character_SW
#print axioms zero_subsequence_of_real_character_SW
end GPY.NonrealSiegelWalfisz
