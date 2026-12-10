import Submission.DenseSetup

/-! Final numerical and logical assembly of the robust cluster decomposition. -/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q k : ℕ} {f : V → Fin k} {A H U : Finset V}

/-- Final packaging of a robust reservoir away from many eligible ports. -/
theorem denseSetup_of_pruned_ports (hfk : k ≤ q ^ 5) (hHA : H ⊆ A)
    (hH : Fintype.card V ≤ 11 * H.card) (hU : 132 * U.card ≤ Fintype.card V)
    (hr : HasReservoir G f (H \ U) U (q ^ 69) (q ^ 135) (q ^ 27)) :
    Nonempty (DenseSetup G A q) := by
  classical
  refine ⟨fun x => Fin.castLE hfk (f x), H \ U, U, sdiff_subset.trans hHA, ?_, sdiff_disjoint, ?_⟩
  · have h := card_le_card (show H ⊆ H \ U ∪ U by grind)
    have hc := card_union_le (H \ U) U
    omega
  · intro x y hx hy hxy
    exact hr hx hy (Fin.ext (congrArg (fun x : Fin (q^5) => x.val) hxy))

end Erdos184Aux
