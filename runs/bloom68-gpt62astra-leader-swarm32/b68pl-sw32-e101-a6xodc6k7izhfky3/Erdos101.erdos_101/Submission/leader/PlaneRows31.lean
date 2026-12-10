import Submission.Trajectory31

/-! # Denominator-last plane register using the conventions of the moving-pencil modules -/
namespace Erdos101.Trajectory31
open Polynomial TauCeti
open scoped Polynomial.Bivariate
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- One degree and one exact implicit form per row (no finiteness of row IDs required). -/
theorem plane_rows {I : Type*} (hF : IsFunctionField k F) (hconst : IsIntegrallyClosedIn k F)
    (V : Submodule k F) (hV : V.FG) (q : I → Fin 3 → F)
    (hm : ∀ i j, q i j ∈ V) (hi : ∀ i, LinearIndependent k (q i)) :
    ∃ (d : ℕ) (f : I → k[X][Y]), ∀ i,
      Implicit (q i 0/q i 2) (q i 1/q i 2) d (f i) ∧ NoLine k (q i 0/q i 2) (q i 1/q i 2) := by
  classical
  let e := (finRotate 3).symm
  have he0 : e 0 = 2 := by decide
  have he1 : e 1 = 0 := by decide
  have he2 : e 2 = 1 := by decide
  have hr i := (linearIndependent_equiv e).mpr (hi i)
  obtain ⟨d,H⟩ := uniform_implicit hF hconst V hV
  choose f hf using fun i => H (q i ∘ e) (fun j => hm i (e j)) (hr i)
  refine ⟨d, f, fun i => ?_⟩
  simpa only [Function.comp_apply,he0,he1,he2] using
    (And.intro (hf i) (noLine_of_independent (hr i)))
/-- Principal generator in the shear coordinates of `MotionRows.xcoord/ycoord`, valid also for a
shared named curve in place of the originally selected implicit generator. -/
theorem sheared_generator {q : Fin 3 → F} (hi : LinearIndependent k q)
    (hconst : IsIntegrallyClosedIn k F) {f : k[X][Y]} (hfi : Irreducible f)
    (he : aevalAeval (q 0/q 2) (q 1/q 2) f = 0) {s : k} (hs : Shear31.GoodSlope s f)
    (G : k[X][Y]) : aevalAeval ((q 0 - algebraMap k F s*q 1)/q 2) (q 1/q 2) G = 0 ↔
      Shear31.monicShear s f ∣ G := by
  let e := (finRotate 3).symm
  have hr := (linearIndependent_equiv e).mpr hi
  have hN : NoLine k (q 0/q 2) (q 1/q 2) := by
    simpa only [Function.comp_apply, show e 0 = 2 by decide, show e 1 = 0 by decide,
      show e 2 = 1 by decide] using noLine_of_independent hr
  rw [sub_div, mul_div_assoc]
  exact relation_ideal ((hN.shear s).trans_x hconst) (hs.irreducible_iff.mpr hfi)
    ((Shear31.aevalAeval_monicShear_sub_eq_zero_iff _ _ hs.eval_ne_zero).mpr he) G

end Erdos101.Trajectory31
#print axioms Erdos101.Trajectory31.plane_rows
#print axioms Erdos101.Trajectory31.sheared_generator
