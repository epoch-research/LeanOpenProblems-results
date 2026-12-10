import Submission.E101.Additive.PivotTangent
import Submission.E101.Additive.PivotLocal
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual nonlinear chart. The origin represents `(p,q,k)` on each
physical wire, and the two residuals on each marked cell are its A,B,C and
A,B,D triple determinants. There is no equation for an unmarked incidence. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix LinearMap Module Filter Set Topology

def slope (r) (j : Slot r) := endL r j 1 - endL r j 0

/-- Affine chart normalized by the first normal coefficient, except for B
where the second is normalized. This is a chart on rays, not a choice of a
common homogeneous scale for the redraw. -/
def wire (p : Point ℝ) (v : State) (r) (j : Slot r) : Vec :=
  if r=B then ![-slope r j v,1,p.eval (level r j)+endL r j 0 v]
  else ![1,p.eval (qWire r)-slope r j v,p.eval (level r j)+endL r j 0 v]

def incidences (p : Point ℝ) (v : State) : Equations := fun b i =>
  Matrix.det (Matrix.of ![wire p v A (slot A i),wire p v B (slot B i),wire p v (out b) (slot (out b) i)])

theorem wire_origin (p : Point ℝ) (r) (j : Slot r) : wire p 0 r j = ![p.eval (pWire r),p.eval (qWire r),p.eval (level r j)] := by
  cases r <;> simp +decide [wire,pWire,qWire]

private theorem det_formula (p : Point ℝ) (v : State) (b : Bool) (i : Cell) :
    let a := slot A i; let d := slot B i; let o := slot (out b) i
    let X := p.eval (x i)+endL A a 0 v; let Y := p.eval (y i)+endL B d 0 v
    incidences p v b i = (1-slope A a v*slope B d v)*(p.eval (level (out b) o)+endL (out b) o 0 v) -
      (X+slope A a v*Y) - (p.eval (rho b)-slope (out b) o v)*(Y+slope B d v*X) := by
  dsimp only; rw [incidences,Matrix.det_fin_three]; cases b <;> simp +decide [wire,out,qWire,rho,x,y] <;> ring

@[simp] theorem incidences_origin (p : Point ℝ) : incidences p 0 = 0 := by
  funext b i; rw [det_formula]; simp [level_law]

theorem incidence_derivative (p : Point ℝ) : HasStrictFDerivAt (incidences p) (jac p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro b; apply hasStrictFDerivAt_pi''; intro i
  let a := slot A i; let d := slot B i; let o := slot (out b) i
  let c (n : ℝ) := hasStrictFDerivAt_const (𝕜 := ℝ) n (0:State)
  let sl (r) (j : Slot r) := (slope r j).toContinuousLinearMap.hasStrictFDerivAt (x := (0:State))
  let off (r) (j : Slot r) := (c (p.eval (level r j))).add ((endL r j 0).toContinuousLinearMap.hasStrictFDerivAt)
  have H := (((c 1).sub ((sl A a).mul (sl B d))).mul (off (out b) o)).sub
    ((off A a).add ((sl A a).mul (off B d)))
  have T := H.sub (((c (p.eval (rho b))).sub (sl (out b) o)).mul ((off B d).add ((sl B d).mul (off A a))))
  convert! T using 1
  · funext v; exact det_formula p v b i
  · ext v
    have ob : out b ≠ B := by cases b <;> decide
    simp +decide [jac,site,along,ob,slope,a,d,o,x,y]; ring

theorem physical_tangent_image {p : Point ℝ} (h : Regular p) :
    (fderiv ℝ (incidences p) 0).ker = (profiles p).range := by
  rw [(incidence_derivative p).hasFDerivAt.fderiv]; exact (image_eq_tangent h).symm

theorem jac_rank {p : Point ℝ} (h : Regular p) : finrank ℝ (jac p).range = 373 := by
  have e := (jac p).finrank_range_add_finrank_ker
  have dim : finrank ℝ State = 396 := by
    rw [finrank_pi_fintype]; simp only [finrank_fin_fun]; decide +kernel
  rw [dim,dim_motion h] at e; omega

/-- Promotion criterion on this actual tile: it suffices to cover the displayed
23-dimensional parameter image. In particular no right inverse, maximal
Jacobian minor or complementary chart is required from the caller. -/
theorem local_inner {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : Point ℝ} (h : Regular p) {model : P → State} {a : P} (base : model a = 0)
    {M : P →L[ℝ] State} (hm : HasStrictFDerivAt model M a)
    (cover : (profiles p).range ≤ M.range) (sol : ∀ᶠ q in 𝓝 a, incidences p (model q) = 0) :
    ∀ᶠ x in 𝓝 (0 : State), incidences p x = 0 → x ∈ range model := by
  simpa only [base,incidences_origin] using local_of_tangent (p := a) (f := incidences p) (model := model) (J := (jac p).toContinuousLinearMap)
    (by rw [base]; exact incidence_derivative p) hm ((image_eq_tangent h).symm.le.trans cover)
    (by simpa only [base,incidences_origin] using sol)

end E101.Terminal.Pivot
