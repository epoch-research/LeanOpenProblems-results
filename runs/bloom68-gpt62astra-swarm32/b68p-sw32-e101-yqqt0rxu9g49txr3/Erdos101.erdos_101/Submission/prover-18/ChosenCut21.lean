import Submission.RawLiftDust21

/-! Standard section of the projective class, not a global linear cocycle. -/
noncomputable section
namespace E101ChosenCut21
open E101QuotChart24
open scoped MatrixGroups
variable {K : Type*} [Field K] {d r : ℕ}

/-- Actual representative as a forward column map, not a supposed GL cocycle. -/
def linearRep (p : PGL(d,K)) := linIso (E101ArithmeticWork21.rep p)

theorem scalar_of_mul (F G H : PGL(d,K)) (h : H = F*G) :
    ∃ u : Kˣ, ∀ v, linearRep F (linearRep G v) = (u : K) • linearRep H v := by
  subst H
  let R := @E101ArithmeticWork21.rep K (Fin d) _ _ _
  have hm : Matrix.ProjGenLinGroup.mk (R (F*G)) = Matrix.ProjGenLinGroup.mk (R F * R G) := by
    simp only [R,map_mul,E101ArithmeticWork21.mk_rep]
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hm
  refine ⟨u,fun v => ?_⟩
  change R F • (R G • v) = _
  rw [← mul_smul, ← hu, mul_smul, show Matrix.GeneralLinearGroup.scalar (Fin d) u • v = (u : K) • v from by simp [Units.smul_def]]
  exact (linIso (R (F*G))).map_smul (u : K) v

end E101ChosenCut21
