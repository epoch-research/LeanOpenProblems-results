import Submission.GlobalInduction
import Submission.Reservoir

/-!
# Linear packings from degree-potential induction

`global_of_retire` uses dense retirement on every induced local instance.
`sparse_pack` uses the same induction without assuming dense retirement: the
large local instance that would require it is forbidden in a `K_{9800,9800}`-free
ambient graph.
-/

namespace EG
universe u

/-- A uniform dense retirement rule implies a uniform linear piece bound. -/
theorem global_of_retire {C : ℕ} (h : DenseRetire.{u} C) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V) (E : ES V),
      On W E → Pack E (K * W.card) := by
  obtain ⟨K,hK⟩ := Global.hereditary_pack.{u} C 0
  refine ⟨K, ?_⟩
  intro V _ _ W E hOn
  exact hK E (fun U F X _ _ => h U F X) W E hOn Finset.Subset.rfl

/-- A biclique-free ambient edge set admits the linear packing unconditionally. -/
theorem sparse_pack :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V) (E : ES V),
      On W E → KttFree 9800 E → Pack E (K * W.card) := by
  obtain ⟨N,hobs⟩ := Reservoir.local_obstruction_9800.{u}
  obtain ⟨K,hK⟩ := Global.hereditary_pack.{u} 0 N
  refine ⟨K, ?_⟩
  intro V _ _ W E hOn hfree
  apply hK E _ W E hOn Finset.Subset.rfl
  intro U F X hF hsize _ _ hfrac hd
  exact (not_lt_of_ge hfrac (hobs E F U X hsize hfree hF hd)).elim

end EG
