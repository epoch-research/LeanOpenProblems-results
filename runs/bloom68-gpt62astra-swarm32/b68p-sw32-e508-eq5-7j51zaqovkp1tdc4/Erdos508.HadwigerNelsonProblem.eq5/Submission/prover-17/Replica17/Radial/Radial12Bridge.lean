import Submission.Replica17.Radial.Radial1VdC
import Submission.Replica17.Radial.Radial1Mean
import Submission.Replica17.Radial.Radial1Sections
import Submission.Replica17.Radial.Transfer30
import Submission.Replica17.Radial.RadialStar23
import Submission.Replica17.Radial.OfPlaneSplit6

/-! # From the scalar extension and the Hankel lift to radial coefficients away from zero -/

namespace Radial12

open Set Polynomial
open scoped Polynomial

private theorem squareTest (e : AffineInt12.CovExt) (d : ℝ → ℝ)
    (ht : ∀ Q : ℝ[X], 0 < Q.natDegree → ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      e.toFun (fun t => ψ t * d (Q.eval t)) = 0)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hcs : HasCompactSupport ψ) :
    e.toFun (fun t => ψ t * d (t ^ 2)) = 0 := by
  calc
    _ = e.toFun (fun t => ψ t * d ((X^2 : ℝ[X]).eval t)) :=
      congrArg e.toFun (funext fun t => congrArg (fun a => ψ t * d a) (Polynomial.eval_X_pow (x := t) 2).symm)
    _ = _ := ht (X^2) (by rw [Polynomial.natDegree_X_pow]; decide) ψ hψ hcs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 900000 in
/-- Positive polynomial tests for a radial Gram kernel with vanishing linear axis tests. -/
theorem sqrtTests (e : AffineInt12.CovExt) (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    (hAxis : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      e.toFun (fun t => φ t * F |t|) = 0)
    (P : ℝ[X]) (hP : 0 < P.natDegree) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (hw : ∀ t ∈ tsupport φ, 0 < P.eval t) :
    e.toFun (fun t => φ t * F (Real.sqrt (P.eval t))) = 0 := by
  obtain ⟨B,hB⟩ := bddAbove_def.mp ((show IsCompact (tsupport φ) from hs).bddAbove_image P.continuous.continuousOn)
  let N : ℝ := max B 0 + 1
  have hN : 0 ≤ N := by dsimp [N]; linarith [le_max_right B 0]
  let M := e.toMean.toSections
  let π := Radial6.rep M H
  have hl : Radial6.Nice (Hankel30.left N V) := Hankel30.left_nice hN V F hG
  have hr : Radial6.Nice (Hankel30.right N V) := Hankel30.right_nice hN V F hG
  let l := Radial6.lift M _ hl
  let r := Radial6.lift M _ hr
  obtain ⟨c,s,hdec,hcont,horth⟩ := Motion8.rep_decompose π l
  let k := fun t => inner ℝ (π.op t c) r
  let d := fun t => inner ℝ (π.op t s) r
  have hid (t : ℝ) : Hankel30.bump N t * F (Real.sqrt t) = k t + d t := calc
    _ = e.toFun (fun x => inner ℝ (Hankel30.left N V (x+t)) (Hankel30.right N V x)) :=
      (Hankel30.shift_mean e hN V F hG t).symm
    _ = inner ℝ (π.op t l) r := (Radial6.coeff M hl hr t).symm
    _ = _ := by rw [hdec, map_add, inner_add_left]
  have bd (v : Radial6.Space M H) (t : ℝ) : |inner ℝ (π.op t v) r| ≤ ‖v‖ * ‖r‖ := by
    simpa only [LinearIsometry.norm_map] using abs_real_inner_le_norm (π.op t v) r
  have ht (Q : ℝ[X]) (hQ : 0 < Q.natDegree) (ψ : ℝ → ℝ) (hc : Continuous ψ) (hcpt : HasCompactSupport ψ) :
      e.toFun (fun t => ψ t * d (Q.eval t)) = 0 :=
    Radial1.poly_cancel e.toMean e.linearCancellation π s r horth Q hQ ψ hc hcpt
  have hk (t : ℝ) (hnt : 0 ≤ t) : k t = 0 :=
    Transfer30.continuous_part_vanish e hid ⟨_,bd c⟩ ⟨_,bd s⟩ (hcont.inner continuous_const)
      (Hankel30.bump_cont hN) hAxis (squareTest e d ht) hnt
  apply Transfer30.transfer_test e hid hk (Hankel30.bump_cont hN) P.continuous hφ hs _ (ht P hP)
  intro t hφt
  have hb := hB _ (Set.mem_image_of_mem (fun x => P.eval x) hφt)
  refine ⟨(hw t hφt).le,(Hankel30.bump_pos (hw t hφt) ?_).ne'⟩
  dsimp only [N]; linarith [le_max_left B 0, le_max_right B 0]

/-- A singular line coefficient that is radial Gram on the plane is zero at every positive radius. -/
theorem nugget {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (V : ℂ → H) (F : ℝ → ℝ) (hG : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    (ρ : Radial1.Rep ℝ H') (v w : H') (hAxis : ∀ t : ℝ, F |t| = inner ℝ (ρ.op t v) w)
    (hSing : ∀ y : H', Continuous (fun t : ℝ => ρ.op t y) → inner ℝ v y = 0)
    (r : ℝ) (hr : 0 < r) : F r = 0 := by
  obtain ⟨e⟩ := AffineInt12.exists_covExt
  apply Radial23.radial_nugget_of_tests e.toMean V F hG _ r hr
  apply sqrtTests e V F hG
  intro φ hc hs
  simp_rw [hAxis]
  simpa only [one_mul, add_zero] using Smooth30.affine_zero e ρ v w hSing hc hs one_ne_zero (0 : ℝ)

/-- Every rotation-fixed coefficient admits a continuous radial representative off zero. -/
theorem plane_regular [CompleteSpace H] (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a z w, R a (π.op z w) = π.op ((a : ℂ)*z) (R a w))
    (v : H) (hvR : ∀ a, R a v = v) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (π.op z v) v = F ‖z‖ :=
  Radial6.ofPlaneSplit π R hRT (Radial6.hnOfRadialNugget π R hRT
    (fun V F hG ρ s => nugget V F hG ρ s s)) v hvR

end Radial12
