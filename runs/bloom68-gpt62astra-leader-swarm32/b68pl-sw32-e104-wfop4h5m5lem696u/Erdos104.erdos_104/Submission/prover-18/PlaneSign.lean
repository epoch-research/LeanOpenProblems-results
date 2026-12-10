import Submission.PlanePeak
import Submission.TiltCuts

/-! Finite planar polynomial sign budgets, counting zero as a third sign. -/
namespace Erdos104.PlaneSign
open PlanePeak MvPolynomial

theorem planeTilt : PlaneTilt := by
  intro p _ η hη
  obtain ⟨u,hu,v,hv,a,b,hab⟩ := TiltCuts.full p hη
  exact ⟨u,v,hu.1,hu.2,hv.1,hv.2,a,b,hab⟩

theorem curveTilt : CurveTilt := by
  intro p f hf hp η hη
  obtain ⟨u,hu,v,hv,_,hr,hdeg⟩ := TiltCuts.curve p f hf hp hη
  exact ⟨u,v,hu.1,hu.2,hv.1,hv.2,_,hf.isRelPrime_iff_not_dvd.mp hr,hdeg,fun _ _ _ h => h⟩

variable {I J : Type*} [Fintype I] [Fintype J]

theorem plane (x : I → Pt) (q : J → Poly)
    (hi : Function.Injective (fun i j => SignType.sign (eval (x i) (q j)))) :
    Fintype.card I ≤ (2+2*∑ j,(q j).totalDegree)^2 :=
  plane_of_tilt planeTilt x q hi

theorem curve (x : I → Pt) (q : J → Poly) (f : Poly) (hf : Irreducible f)
    (hz : ∀ i, eval (x i) f = 0)
    (hi : Function.Injective (fun i j => SignType.sign (eval (x i) (q j)))) :
    Fintype.card I ≤ f.totalDegree*(2+2*∑ j,(q j).totalDegree+f.totalDegree) :=
  curve_of_tilt curveTilt x q f hf hz hi

theorem plane_roster (q : J → Poly) (S : Set Pt) :
    (roster S q).card ≤ (2+2*∑ j,(q j).totalDegree)^2 :=
  plane_roster_of_tilt planeTilt q S

theorem curve_roster (q : J → Poly) (S : Set Pt) (f : Poly)
    (hf : Irreducible f) (hS : ∀ z∈S, eval z f = 0) :
    (roster S q).card ≤ f.totalDegree*(2+2*∑ j,(q j).totalDegree+f.totalDegree) :=
  curve_roster_of_tilt curveTilt q S f hf hS

end Erdos104.PlaneSign
