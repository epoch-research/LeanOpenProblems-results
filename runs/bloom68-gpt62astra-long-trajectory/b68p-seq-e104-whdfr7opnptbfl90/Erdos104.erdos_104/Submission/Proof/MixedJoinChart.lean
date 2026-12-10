import Submission.Proof.VerticalCutPair
import Submission.Proof.PlaceOrder

/-! The polynomial chart input for antipodal ties is not, by its type, the
rational chart input for transverse and equal ties. Here the *same* static
`WindowSweep 2` supplies both. A translated reciprocal is only read off its
pole, as follows from the actual bar equation. -/
namespace MixedJoin
noncomputable section
open Research104 Research104.VerticalCut Polynomial PlaceOrder
open scoped Classical

def profileGraph (p : Profile ℂ) : G :=
  if p.round then ⟨C p.b * (Polynomial.X-C p.a) + 1, Polynomial.X-C p.a⟩ else ⟨C p.a*Polynomial.X+C p.b,1⟩

theorem profile_degree (p : Profile ℂ) : bounded (profileGraph p) 2 := by
  have lin : (Polynomial.X-C p.a).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  unfold profileGraph; split
  · exact ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (lin.trans (by decide)))
      (by simp),lin.trans (by decide)⟩
  · exact ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp),by simp⟩

theorem profile_read {p : Profile ℂ} {z : ℂ × ℂ} (on : p.On z) :
    (profileGraph p).den.eval z.1 ≠ 0 ∧ (profileGraph p).val z.1 = z.2 := by
  unfold Profile.On at on
  unfold profileGraph; split <;> rename_i h
  · rw [if_pos h] at on
    have hn := on.xn
    change z.1-p.a ≠ 0 at hn
    simp only [eval_sub,eval_X,eval_C,FiberSweep.Graph.val,eval_add,eval_mul,eval_one]
    refine ⟨hn,(div_eq_iff hn).2 ?_⟩
    change (z.1-p.a)*(z.2-p.b)=1 at on
    linear_combination -on
  · rw [if_neg h] at on
    simpa [FiberSweep.Graph.val] using on.symm

theorem of_charted {T : MesoPack.Table} (h : Charted T) : Nonempty (Research104.VerticalCut.Chart T 2) := by
  obtain ⟨A,B,V,z,read,inj⟩ := h
  let g (j : Fin 2) (p : ℂ) := profileGraph (![A,B] j p)
  have atSite (h : ℂ) (hh : h ∈ T.sites) (j : Fin 2) :
      (g j (T.w h j.castSucc)).den.eval (V (T.w h 2)) ≠ 0 ∧
      (g j (T.w h j.castSucc)).val (V (T.w h 2)) = (z h).2 := by
    obtain ⟨left,right,vertical⟩ := read h hh
    rw [← vertical]; fin_cases j
    · exact profile_read left
    · exact profile_read right
  refine ⟨⟨g,V,fun h ↦ (z h).2,fun _ _ ↦ profile_degree _,fun h hh j ↦ (atSite h hh j).1,
    fun h hh j ↦ (atSite h hh j).2,?_⟩⟩
  intro h hh h' hh' eq
  have ey := congrArg (Prod.snd (α := ℂ) (β := ℂ)) eq
  exact inj hh hh' (Prod.ext (((read h hh).2.2.trans (congrArg Prod.fst eq)).trans
    (read h' hh').2.2.symm) ey)

theorem dedicatedInput_of_windows (sweep : WindowSweep 2) : DedicatedInput := by
  intro ε he; obtain ⟨N,cap⟩ := chart_little_of_windows sweep ε he
  exact ⟨N,fun n hn T sz _ chart ↦ cap n hn (of_charted chart).some sz⟩

end
end MixedJoin
