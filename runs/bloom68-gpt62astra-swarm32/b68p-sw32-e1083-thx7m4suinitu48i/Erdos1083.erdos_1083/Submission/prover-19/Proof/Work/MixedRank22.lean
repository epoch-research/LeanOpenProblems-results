import Submission.Proof.Plan20.WittChart
import Submission.Proof.Work.ThinImage22

/-! .                                                                   

                                                                               
                                                                            
                                                                                  
                                                                                 
-/

noncomputable section
namespace Erdos1083.MixedRank22
open WittChart20 MvPolynomial RealRank
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {G : QuadricCore.Good B} {h n : ℕ} (c : Chart G h) (hs : B.IsSymm) (e : V →ₗ[ℝ] Pt n)
















/-- .                                                                   -/
def gradePull (l : Module.Dual ℝ V) : WittChart20.Poly (h+1) :=
  C (l G.f) + (∑ i : Fin h, X i.succ * C (l (c.basis i))) + X 0 * C (l G.e)

@[simp] theorem gradePull_eval (l : Module.Dual ℝ V) (u : Pt (h+1)) :
    eval u (gradePull c l) = l (c.gradeLift u) := by
  simp [gradePull,WittChart20.Chart.gradeLift,c.lift_sum]

theorem gradePull_degree (l : Module.Dual ℝ V) : (gradePull c l).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_add ..).trans
    apply max_le (by simp)
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp)
  · exact (totalDegree_mul ..).trans (by simp)

include hs in
/-- .                                                                          
                                                        -/
theorem gradePull_ne_zero {l : Module.Dual ℝ V} (hl : l ≠ 0) : gradePull c l ≠ 0 := by
  intro hz
  have onGrade (v : V) (hg : B G.e v = 1) : l v = 0 := by
    rw [← c.gradeLift_gradeRead hs hg, ← gradePull_eval, hz, map_zero]
  have hf : l G.f = 0 := onGrade _ G.ef
  apply hl
  ext v
  have h1 : B G.e (v + (1 - B G.e v) • G.f) = 1 := by simp [G.ef]
  simpa [hf] using onGrade _ h1



















































end Erdos1083.MixedRank22
