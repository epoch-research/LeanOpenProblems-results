import Submission.Proof.CarrierLiftDescent
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The literal last two roots over the marked compositum -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Factor off exactly the two marked rational intersections. The remaining
monic factor is the minimal polynomial of the original third abscissa. -/
theorem residual_factor [CharZero L] (H : IntermediateField k L) {P : H[X]} (hn : P ≠ 0) (hd : P.natDegree ≤ 4)
    {x y : H} (xy : x ≠ y) (hx : P.eval x=0) (hy : P.eval y=0) {w : L} (hw : aeval w P=0) (out : w ∉ H) :
    ∃ s b c : H, s ≠ 0 ∧ P = (X-C x)*(X-C y)*(X^2+C b*X+C c)*C s ∧
      minpoly H w = X^2+C b*X+C c ∧ Irreducible (minpoly H w) ∧ ¬ IsSquare (b^2-4*c) := by
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hx
  obtain ⟨d,ed⟩ := dvd_iff_isRoot.mpr (show q.eval y=0 by simpa [eq,sub_ne_zero.mpr xy.symm] using hy)
  have dn : d ≠ 0 := fun e ↦ hn (by simp [eq,ed,e])
  have d₂ : d.natDegree ≤ 2 := by
    rw [eq,ed,natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) dn),natDegree_mul (X_sub_C_ne_zero _) dn] at hd; simp only [natDegree_X_sub_C] at hd; omega
  have ne (z : H) : w-(z:L) ≠ 0 := sub_ne_zero.mpr (fun e ↦ out (e ▸ z.2))
  have root : aeval w d = 0 := by simpa [eq,ed,ne] using hw
  have int := (show IsAlgebraic H w from ⟨d,dn,root⟩).isIntegral
  have low := (minpoly.two_le_natDegree_iff int).mpr (show w ∉ Set.range (algebraMap H L) from fun ⟨a,e⟩ ↦ out (e ▸ a.2))
  have dv := minpoly.dvd H w root
  have deg := low.antisymm' ((natDegree_le_of_dvd dv dn).trans d₂)
  have ff := monic_quadratic_form (minpoly.monic int) deg
  let b := (minpoly H w).coeff 1; let c := (minpoly H w).coeff 0
  change minpoly H w = X^2+C b*X+C c at ff
  refine ⟨d.leadingCoeff,b,c,leadingCoeff_ne_zero.mpr dn,?_,ff,minpoly.irreducible int,?_⟩
  · have dd := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) dv (d₂.trans low)
    rw [eq,ed]; conv_lhs => rw [dd,ff]
    simp only [mul_assoc]
  · rintro ⟨v,hv⟩
    obtain ⟨a,e⟩ := exists_quadratic_eq_zero (one_ne_zero : (1:H)≠0) (show ∃ s, discrim (1:H) b c = s*s from ⟨v,by simpa only [discrim,pow_two,mul_one] using hv⟩)
    have er : (minpoly H w).IsRoot a := by simpa [IsRoot,ff,pow_two] using e
    have := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root (minpoly.irreducible int) er); change (minpoly H w).natDegree=1 at this; omega

abbrev MarkedBase (k : Type*) [Field k] [Algebra k L] (x y : L) := Pure k x ⊔ Pure k y

def markLeft (k : Type*) [Field k] [Algebra k L] (x y : L) : MarkedBase k x y := ⟨x,le_sup_left (α := IntermediateField k L) (pureClock k x).2⟩
def markRight (k : Type*) [Field k] [Algebra k L] (x y : L) : MarkedBase k x y := ⟨y,le_sup_right (α := IntermediateField k L) (pureClock k y).2⟩

set_option maxHeartbeats 1200000 in
/-- Field-valued certificate on an irreducible quartic secant. `m,n` are
ordinary marked-base elements, as given by the two endpoint readings. -/
theorem quartic_factor [IsAlgClosed k] [CharZero k] [IsAlgClosed L] (F : Bivar k) (M : Model F) (deg : F.totalDegree=4)
    {x y w : L} [Algebra.IsAlgebraic (adjoin k {x,y}) L] (T : IndependentMarks k x y w) (m n : MarkedBase k x y)
    (hx : val₂ F x ((m:L)*x+n)=0) (hy : val₂ F y ((m:L)*y+n)=0) (hw : val₂ F w ((m:L)*w+n)=0) :
    ∃ s b c : MarkedBase k x y, s ≠ 0 ∧ cut F m n = (X-C (markLeft k x y))*(X-C (markRight k x y))*(X^2+C b*X+C c)*C s ∧
      minpoly (MarkedBase k x y) w = X^2+C b*X+C c ∧ Irreducible (minpoly (MarkedBase k x y) w) ∧ ¬ IsSquare (b^2-4*c) := by
  have : CharZero L := charZero_of_injective_ringHom ((algebraMap k L).injective)
  let H := MarkedBase k x y
  have root (z : H) (h : val₂ F (z:L) ((m:L)*(z:L)+n)=0) : (cut F m n).eval z=0 := by
    rw [eval_cut]; apply H.val.injective; change H.val (val₂ F _ _) = H.val 0; rw [val₂_map]; exact h
  have ne : x ≠ y := fun e ↦ T.yx (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k x))
  apply residual_factor H (x := markLeft k x y) (y := markRight k x y) (w := w) (M.finite_cut m n) ((cut_bound ..).trans deg.le) (fun e ↦ ne (congrArg Subtype.val e)) (root _ hx) (root _ hy) _
    (residual_outside F F M M (.quartic rfl deg) T hx hy hw)
  rw [← eval_map_algebraMap]; change ((cut F m n).map H.val.toRingHom).eval w = 0
  rw [map_cut,eval_cut]; exact hw
end
end Audit104.CarrierLift
