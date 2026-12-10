import Submission.Proof.VerticalCut
import Submission.Proof.PlaceAntiPair

/-! Adapter to the actual quadratic-chart contract. In particular the two
polynomials need not have different coefficients at a physical mark. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack Polynomial
open scoped Classical

def quadPoly (v : PlaceAnti.Quad ℂ) : Polynomial ℂ := C v.I+C v.L*X+C v.Q*X^2

theorem quad_degree (v : PlaceAnti.Quad ℂ) : (quadPoly v).natDegree≤2 :=
  natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))) ((natDegree_C_mul_le ..).trans (by simp))

theorem of_numerical {T : Table} (h : PlaceAnti.Numerical T) : Nonempty (Chart T 2) := by
  obtain ⟨a,b,v,z,read,inj⟩ := h
  let g (j : Fin 2) (u : ℂ) : G := ⟨quadPoly (![a,b] j u),1⟩
  refine ⟨⟨g,v,fun h ↦ (z h).2,fun j u ↦ ⟨quad_degree _,by simp [g]⟩,fun _ _ _ ↦ by simp [g],?_,?_⟩⟩
  · intro u hu j; obtain ⟨l,r,x⟩ := read u hu; rw [←x]; fin_cases j
    · simpa [g,quadPoly,FiberSweep.Graph.val,PlaceAnti.Quad.eval] using l.symm
    · simpa [g,quadPoly,FiberSweep.Graph.val,PlaceAnti.Quad.eval] using r.symm
  · intro u hu w hw e; apply inj hu hw; apply Prod.ext
    · exact (read _ hu).2.2.trans ((congrArg Prod.fst e).trans (read _ hw).2.2.symm)
    · have vEq := congrArg (Prod.snd (α := ℂ) (β := ℂ)) e; exact vEq

/-- The hypothesis expected by the downstream PlaceAnti client. -/
theorem pairInput (sweep : SweepBudget 2) : PlaceAnti.PairInput := by
  intro ε he; obtain ⟨N,cap⟩ := chart_little sweep ε he
  refine ⟨N,?_⟩; intro n hn T sz _ _ reads; obtain ⟨C⟩ := of_numerical reads; exact cap n hn C sz

theorem pairInput_of_windows (sweep : WindowSweep 2) : PlaceAnti.PairInput := pairInput sweep.budget

end
end Research104.VerticalCut
