import Submission.Radial29.Radial1Sections
import Submission.Radial29.Radial1Mean
import Submission.Radial29.Radial1VdC
import Submission.Radial29.Transfer30

/-! # Square-root polynomial cancellation for a radial Gram kernel

The sections and the scalar tests use the same integral extension.  No continuity
or measurability of the Gram family, its radial profile, or the action is assumed.
-/

namespace Radial1

open AffineInt12 Polynomial Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Split the localized square-radius profile into two translation coefficients.
Real-axis cancellation forces the continuous coefficient to vanish on `[0, ∞)`;
the other coefficient vanishes against tests along every nonconstant polynomial. -/
theorem gated_hankel_split (e : CovExt) (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖)
    (hF : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      e.toFun (fun t => φ t * F |t|) = 0) {N : ℝ} (hN : 0 ≤ N) :
    ∃ k d : ℝ → ℝ,
      (∀ s, Hankel30.bump N s * F (Real.sqrt s) = k s + d s) ∧
      (∀ s ≥ 0, k s = 0) ∧
      ∀ P : Polynomial ℝ, 0 < P.natDegree → ∀ φ : ℝ → ℝ, Continuous φ →
        HasCompactSupport φ → e.toFun (fun t => φ t * d (P.eval t)) = 0 := by
  let M := e.toMean.toSections
  let T := Radial6.rep M H
  have hW : Radial6.Nice (Hankel30.left N V) := Hankel30.left_nice hN V F hG
  have hU : Radial6.Nice (Hankel30.right N V) := Hankel30.right_nice hN V F hG
  let W := Radial6.lift M _ hW
  let U := Radial6.lift M _ hU
  obtain ⟨c, v, hsplit, hc, hv⟩ := Motion8.rep_decompose T W
  let k (s : ℝ) := inner ℝ (T.op s c) U
  let d (s : ℝ) := inner ℝ (T.op s v) U
  have identity (s : ℝ) : Hankel30.bump N s * F (Real.sqrt s) = k s + d s := calc
    _ = inner ℝ (T.op s W) U :=
      ((Radial6.coeff M hW hU s).trans (Hankel30.shift_mean e hN V F hG s)).symm
    _ = _ := by rw [hsplit, map_add, inner_add_left]
  have bounded (z : Radial6.Space M H) : ∃ B : ℝ, ∀ s, |inner ℝ (T.op s z) U| ≤ B :=
    ⟨‖z‖ * ‖U‖, fun s => by simpa only [LinearIsometry.norm_map] using
      abs_real_inner_le_norm (T.op s z) U⟩
  have tests (P : Polynomial ℝ) (hP : 0 < P.natDegree) (φ : ℝ → ℝ)
      (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
      e.toFun (fun t => φ t * d (P.eval t)) = 0 :=
    poly_cancel e.toMean e.linearCancellation T v U hv P hP φ hφ hcs
  refine ⟨k, d, identity, ?_, tests⟩
  intro s hs
  apply Transfer30.continuous_part_vanish e identity (bounded c) (bounded v)
    (hc.inner continuous_const) (Hankel30.bump_cont hN) hF _ hs
  intro φ hφ hcs
  have hX : 0 < (X ^ 2 : Polynomial ℝ).natDegree := by rw [natDegree_X_pow]; decide
  have testSq := tests (X ^ 2) hX φ hφ hcs
  simpa only [eval_pow, eval_X] using testSq

/-- For a compact test supported where `P > 0`, take a gate large enough to be
positive on the entire image under `P`, then divide it out of the test. -/
theorem sqrt_poly_cancel_of_axis_tests (e : CovExt) (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖)
    (hF : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      e.toFun (fun t => φ t * F |t|) = 0)
    (P : Polynomial ℝ) (hP : 0 < P.natDegree) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (hpos : ∀ t ∈ tsupport φ, 0 < P.eval t) :
    e.toFun (fun t => φ t * F (Real.sqrt (P.eval t))) = 0 := by
  obtain ⟨B, hB⟩ := hcs.isCompact.bddAbove_image P.continuous.continuousOn
  let N := max B 0 + 1
  have hN : 0 ≤ N := by dsimp [N]; linarith [le_max_right B 0]
  obtain ⟨k, d, identity, hk, hd⟩ := gated_hankel_split e V F hG hF hN
  refine Transfer30.transfer_test e identity hk (Hankel30.bump_cont hN) P.continuous hφ hcs
    (fun t ht => ⟨(hpos t ht).le, ?_⟩) (hd P hP)
  have hle : P.eval t ≤ B := hB (Set.mem_image_of_mem _ ht)
  exact (Hankel30.bump_pos (hpos t ht) (by dsimp [N]; linarith [le_max_left B 0])).ne'

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A singular real-axis coefficient supplies all the positive-window tests of the
star argument. The real-line action and the Gram family may live in different spaces. -/
theorem sqrt_poly_cancel (e : CovExt) (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖)
    (ρ : Rep ℝ K) (v w : K) (hAxis : ∀ t : ℝ, F |t| = inner ℝ (ρ.op t v) w)
    (hv : ∀ y : K, Continuous (fun t : ℝ => ρ.op t y) → inner ℝ v y = 0)
    (P : Polynomial ℝ) (hP : 0 < P.natDegree) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (hpos : ∀ t ∈ tsupport φ, 0 < P.eval t) :
    e.toFun (fun t => φ t * F (Real.sqrt (P.eval t))) = 0 := by
  refine sqrt_poly_cancel_of_axis_tests e V F hG ?_ P hP φ hφ hcs hpos
  intro ψ hψ hψcs
  simp_rw [hAxis]
  simpa only [AffineInt12.CovExt.toMean_app, one_mul, add_zero] using
    e.linearCancellation K ρ v w hv 1 0 one_ne_zero ψ hψ hψcs

end Radial1
