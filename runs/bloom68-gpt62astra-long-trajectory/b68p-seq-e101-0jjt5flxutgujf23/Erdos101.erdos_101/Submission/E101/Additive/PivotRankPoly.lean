import Submission.E101.Additive.PivotChecker
import Submission.E101.Additive.PivotPhysical
import Mathlib.Algebra.MvPolynomial.Eval

/-! Transfer a checked one-variable minor to a proper polynomial exception
in **seven free scalar variables**. Distinctness tests are separate factors:
the rank witness need not itself have distinct physical levels. -/
noncomputable section
namespace E101.Terminal.Pivot
open MvPolynomial Check
abbrev Free := MvPolynomial (Fin 7) ℝ

def coords {R} (z : R) (v : Fin 7 → R) : Point R := ⟨z,fun i => v (i.castAdd 2),v 5,v 6⟩
def symbolic (z : ℝ) : Point Free := coords (C z) X

theorem eval_recipe (z : ℝ) (v : Fin 7 → ℝ) (e : Expr) :
    eval v ((symbolic z).eval e) = (coords z v).eval e := by
  induction e <;> simp_all [Point.eval,symbolic,coords]

def minorPoly {m n d} (z : ℝ) (a : Fin m → Fin n → Expr) (c : Cert m n d) : Free :=
  ((matrix (symbolic z) a).submatrix c.rows c.cols).det

theorem eval_minor {m n d} (z : ℝ) (v : Fin 7 → ℝ) (a : Fin m → Fin n → Expr) (c : Cert m n d) :
    eval v (minorPoly z a c) = ((matrix (coords z v) a).submatrix c.rows c.cols).det := by
  rw [minorPoly,RingHom.map_det]; congr 1; ext i j; exact eval_recipe ..

theorem proper_minor {m n d} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {a : Fin m → Fin n → Expr}
    {c : Cert m n d} (h : Valid a c) : minorPoly z a c ≠ 0 := by
  let v : Fin 7 → ℝ := ![1,-1,1,-1,1,0,0]
  have e : coords z v = witness z := by unfold coords witness; congr 1; funext i; fin_cases i <;> rfl
  intro eqn; have H := eval_minor z v a c; rw [eqn,map_zero,e] at H; exact h.det_ne hz h1 H.symm

theorem rank_at_minor {m n d} {z : ℝ} {v : Fin 7 → ℝ} {a : Fin m → Fin n → Expr} {c : Cert m n d}
    (h : eval v (minorPoly z a c) ≠ 0) : d ≤ (matrix (coords z v) a).rank := by
  rw [eval_minor] at h
  simpa [Matrix.rank_of_det_ne_zero h] using (matrix (coords z v) a).rank_submatrix_le c.rows c.cols

def sep (z : ℝ) (r) (i j : Slot r) : Free :=
  if i=j then 1 else (symbolic z).eval (level r i - level r j)

private theorem coordinate_level (z : ℝ) (r) (j : Slot r) (f : Factor) :
    let v : Fin 7 → ℝ := Pi.single (f.castAdd 2) 1
    (coords z v).eval (level r j) = (coords z v).eval (phi r j f) := by
  intro v; have hs : (coords z v).eval (start r) = 0 := by
    cases r <;> fin_cases f <;> simp [start,v,coords,Pi.single_apply,Point.eval]
  simp only [level,levelAt,Point.ev_add,hs,zero_add,sum5,Point.ev_mul]
  fin_cases f <;> simp [v,coords,Point.eval,Pi.single_apply]

theorem proper_sep {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (r) (i j : Slot r) : sep z r i j ≠ 0 := by
  classical
  by_cases h : i=j
  · simp [sep,h]
  have hf : ∃ f, key r i f ≠ key r j f := by by_contra! he; exact h (key_inj r he)
  obtain ⟨f,hf⟩ := hf
  let v : Fin 7 → ℝ := Pi.single (f.castAdd 2) 1
  have hn := tag_separates (coords z v) hz h1 r f _ _ hf
  intro eqn
  have e := congrArg (eval v) eqn
  rw [sep,if_neg h,eval_recipe,Point.ev_sub,map_zero] at e
  exact hn ((coordinate_level z r i f).symm.trans ((sub_eq_zero.mp e).trans (coordinate_level z r j f)))

end E101.Terminal.Pivot
