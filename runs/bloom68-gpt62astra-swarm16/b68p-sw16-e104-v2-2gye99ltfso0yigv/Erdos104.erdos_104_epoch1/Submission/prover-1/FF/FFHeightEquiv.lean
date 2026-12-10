import Submission.FF.FFHeight
import Submission.FunctionFieldHeightTau

/-! # Equivalence invariance for the concrete unweighted `Erdos104.FFHeight.height` -/

namespace Erdos104.FFHeight

open TauCeti

variable {C K C' K' : Type*} [Field C] [Field K] [Algebra C K]
  [Field C'] [Field K'] [Algebra C' K']

/-- The actual unweighted height is preserved, by reindexing places. In particular neither
algebraic closedness of the constants nor a finite-support hypothesis is needed for invariance. -/
theorem height_map (e : C ≃+* C') (E : K ≃+* K')
    (comm : ∀ c, E (algebraMap C K c) = algebraMap C' K' (e c)) (s : K) :
    height C' (E s) = height C s :=
  FunctionFieldHeight.finsum_poleOrder_map e E comm s

/-- On a function field over algebraically closed constants the unweighted pole sum is exactly
`if IsAlgebraic C s then 0 else Module.finrank C⟮s⟯ K`. This includes `s = 0`. -/
theorem height_eq_functionFieldHeight [IsAlgClosed C] (hK : IsFunctionField C K) (s : K) :
    height C s = FunctionFieldHeight.height C s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [FunctionFieldHeight.height, isAlgebraic_zero]
  let z := Units.mk0 s hs
  let D := Divisor.poles hK z
  apply Int.ofNat_inj.mp
  calc
    (height C s : ℤ) = ∑ P ∈ D.support, max 0 (-P.ord s) :=
      int_height_eq_sum_neg s fun _ hp ↦ (Divisor.mem_support_poles_iff hK (z := z)).mpr hp
    _ = Divisor.degree D := by
      rw [Divisor.degree_apply_of_isAlgClosed hK]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      change max 0 (-P.ord s) = (Divisor.poles hK z).coeff P
      rw [Divisor.coeff_poles]
      exact max_comm _ _
    _ = (FunctionFieldHeight.height C s : ℤ) := FunctionFieldHeight.degree_poles_eq_height hK z

end Erdos104.FFHeight
