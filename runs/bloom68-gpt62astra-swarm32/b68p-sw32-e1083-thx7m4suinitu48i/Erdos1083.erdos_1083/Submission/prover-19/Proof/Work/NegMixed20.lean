import Submission.Proof.Work.F311Grade20
import Submission.Proof.Plan20.WittChart
import Submission.Proof.Work.MixedPacket20
import Submission.Proof.Work.MarkerCut10

/-! .                                                                          -/
noncomputable section
namespace Erdos1083.NegMixed20
open PolarClaims5 PolarForest32 MixedPacket20 MixedSchedule WittChart20 QuadraticMap
open scoped Classical

abbrev Fam (A B : ℕ) : Family A B := termFamily RealCanon .neg A B 0 0
abbrev Input (A B : ℕ) := TermInput RealCanon .neg A B 0 0
variable {A B : ℕ}

/-- .                                                                                 
                                                                                     -/
structure Data (i : Input A B) where
  G : QuadricCore.Good (associated i.A.Q)
  frame : Chart G (A+B-1)
  x : Space (Dual i.A.V) → i.A.V
  y : Space i.A.V → i.A.V
  grade : NegGradeOne i.A.Q G (fun U : i.X => x U) (fun S : i.Y => y S)

namespace Data
variable {i : Input A B} (Z : Data i)

theorem symm : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨associated_isSymm ℝ i.A.Q⟩

def ofGrade (i : Input A B) (G : QuadricCore.Good (associated i.A.Q))
    (x : i.X → i.A.V) (y : i.Y → i.A.V) (hg : NegGradeOne i.A.Q G x y)
    (hAB : 1 ≤ A+B) : Data i := by
  let xx (U : Space (Dual i.A.V)) := if hU : U ∈ i.X then x ⟨U,hU⟩ else 0
  let yy (S : Space i.A.V) := if hS : S ∈ i.Y then y ⟨S,hS⟩ else 0
  exact ⟨G, chart G ⟨associated_isSymm ℝ _⟩ (by have := i.hdim; omega), xx,yy, by
    simpa only [xx, yy, dite_true, Subtype.coe_eta, dite_cond_eq_true, eq_true (Subtype.property _)] using hg⟩

theorem exists_data (i : Input A B) (hA : 1 ≤ A) (hAB : A ≤ B) : Nonempty (Data i) := by
  obtain ⟨G,x,y,hg⟩ := exists_neg_grade_one i.hdim hA hAB i.hX i.hY i.hadm
  exact ⟨ofGrade i G x y hg (by omega)⟩

def loc (S : Space i.A.V) : Pt (A+B-1) := Z.frame.read (symm (i:=i)) (Z.y S)
def test (U : Space (Dual i.A.V)) : WittChart20.Poly (A+B-1) := Z.frame.pull (associated i.A.Q (Z.x U))

theorem test_ne {U : Space (Dual i.A.V)} (hU : U ∈ i.X) : Z.test U ≠ 0 := by
  apply Z.frame.pull_ne_zero
  rw [(symm (i:=i)).eq, Z.grade.red_grade ⟨U,hU⟩]
  exact one_ne_zero

theorem test_degree (U : Space (Dual i.A.V)) : (Z.test U).totalDegree ≤ 2 := Z.frame.degree_pull _

theorem mark_loc {S : Space i.A.V} (hS : S ∈ i.Y) : Z.frame.mark (Z.loc S) = Z.y S := by
  apply Z.frame.mark_read (symm (i:=i)) (Z.grade.blue_grade ⟨S,hS⟩)
  simpa only [associated_eq_self_apply] using Z.grade.blue_null ⟨S,hS⟩

theorem annihilates_iff {U : Space (Dual i.A.V)} (hU : U ∈ i.X) {S : Space i.A.V} (hS : S ∈ i.Y) :
    Annihilates U S ↔ MvPolynomial.eval (Z.loc S) (Z.test U) = 0 := by
  rw [test, Z.frame.eval_pull, Z.mark_loc hS]
  exact Z.grade.annihilates_iff ⟨U,hU⟩ ⟨S,hS⟩

theorem loc_injOn : Set.InjOn Z.loc (↑i.Y : Set (Space i.A.V)) := by
  intro S hS T hT h
  apply congrArg Subtype.val (Z.grade.blue_injective (a₁:=⟨S,hS⟩) (a₂:=⟨T,hT⟩) ?_)
  exact (Z.mark_loc hS).symm.trans ((congrArg Z.frame.mark h).trans (Z.mark_loc hT))

/-- .                                                                                      
                                                                                          
                                                                                 -/
theorem blueWall {n : ℕ} (e : i.A.V →ₗ[ℝ] Pt n) (P : WittChart20.Poly (A+B-1)) {S : Space i.A.V}
    (hS : S ∈ i.Y) (hP : MvPolynomial.eval (Z.loc S) P = 0) :
    e (Z.y S) ∈ (fun w k => MvPolynomial.eval w (Z.frame.pull ((LinearMap.proj k).comp e))) ''
      {w | MvPolynomial.eval w P = 0} := by
  refine ⟨Z.loc S,hP,?_⟩; ext k; simp [Z.mark_loc hS]

end Data

/-- .                                                                                    
                                                                                        
                                                                                -/
theorem menu (hA : 2 ≤ A) (hAB : A ≤ B) (c0 cBin : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (C d : ℕ) (s : ScheduleData A B), 1 ≤ C ∧ 1 ≤ d ∧
      ∀ (i : Input A B), s.Rmin ≤ i.R → ∀ Z : Data i, ∀ E : Finset ((Fam A B).Pair i),
      E ⊆ (Fam A B).flags i → ∀ b : Bins (Fam A B) s c0 cBin i E,
      Nonempty (Pass b C d ε η Z.loc) := by
  obtain ⟨C,d,hC,hd,cut⟩ := MarkerCut10.exists_cut.{0} (A+B-1) (by omega)
  obtain ⟨s,run⟩ := exists_pass (Fam A B) hA hAB c0 cBin hC cut hε hη
  refine ⟨C,d,s,hC,hd, fun i hi Z E hE b => run i hi E hE Z.loc Z.test
    (fun U hU => ⟨Z.test_ne hU,Z.test_degree U⟩) ?_ b⟩
  intro z hz
  obtain ⟨hu,hs,ha⟩ := mem_flags.mp (hE hz)
  exact (Z.annihilates_iff hu hs).mp ha

end Erdos1083.NegMixed20
