import Submission.BezoutCut

/-!
# Finite zero samples on an affine curve (including after scalar extension)
-/

set_option synthInstance.maxHeartbeats 100000

namespace Erdos1083.BezoutCut
open Module MvPolynomial
variable {k σ A : Type*} [Field k] [Fintype σ] [CommRing A] [Algebra k A]
local notation "Pols" => MvPolynomial σ k

omit [Fintype σ] in
/-- Every algebra map gives exactly the quotient-by-kernel filtered Hilbert function. -/
theorem hilb_ker_eq (φ : Pols →ₐ[k] A) (d : ℕ) :
    hilb (RingHom.ker φ) d = finrank k ((restrictTotalDegree σ k d).map φ.toLinearMap) := by
  let I := RingHom.ker φ
  let F : Pols ⧸ I →ₐ[k] A := Ideal.Quotient.liftₐ I φ (fun _ h => h)
  have hi : Function.Injective F := φ.toRingHom.kerLift_injective
  have h := ((slice I d).equivMapOfInjective F.toLinearMap hi).finrank_eq
  rw [slice, ← Submodule.map_comp] at h
  exact h

/-- If the coordinate ring on a curve has filtered Hilbert function bounded by
`curveDegree * (n+1)`, every nonidentically zero polynomial has at most Bezout-many
zeros among a finite subset of the curve. The coordinate target may be any domain. -/
theorem card_curve_zeros [IsDomain A] (φ : Pols →ₐ[k] A) (W : Finset (σ → k))
    (hW : ∀ w ∈ W, RingHom.ker φ ≤ RingHom.ker (aeval w))
    {curveDegree : ℕ} (hcurve : ∀ n, finrank k ((restrictTotalDegree σ k n).map φ.toLinearMap) ≤
      curveDegree * (n+1)) (F : Pols) (hF : φ F ≠ 0) (hzero : ∀ w ∈ W, aeval w F = 0) :
    W.card ≤ F.totalDegree * curveDegree := by
  classical
  let J (w : W) : Ideal Pols := RingHom.ker (aeval w.val)
  have hp (w : W) : (J w).IsPrime := RingHom.ker_isPrime (aeval w.val)
  have hI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hinc (i j : W) (hne : i ≠ j) : ¬ J i ≤ J j := by
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hne'
    intro h
    have hc : X s - C (i.val s) ∈ J i := by change aeval _ _ = _; simp
    have hc' := h hc
    change aeval j.val (X s - C (i.val s)) = 0 at hc'
    simp at hc'
    exact hs (sub_eq_zero.mp hc').symm
  have hchild (w : W) (n : ℕ) : 1 ≤ hilb (J w) n := by
    have ho : (1 : Pols ⧸ J w) ∈ slice (J w) n :=
      ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one (Ideal.Quotient.mkₐ k _)⟩
    have hfree : Module.Free k (slice (J w) n) := by infer_instance
    apply (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := slice (J w) n)).mpr
    exact ⟨⟨1,ho⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have h := degree_section_le (RingHom.ker φ) J (fun i => hW i.val i.property) hinc F hF
    (fun i => hzero i.val i.property) (r := 0) (e := F.totalDegree) le_rfl
    (fun _ => 1) (fun _ => 0) (fun n => by simpa [hilb_ker_eq] using hcurve n)
    (fun w n => by simpa using hchild w n)
  simpa using h

end Erdos1083.BezoutCut

#print axioms Erdos1083.BezoutCut.card_curve_zeros
