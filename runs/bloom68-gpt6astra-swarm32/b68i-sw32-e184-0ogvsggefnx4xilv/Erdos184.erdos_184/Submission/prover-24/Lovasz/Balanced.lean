import Submission.Lovasz.AllOdd
import Submission.Lovasz.BalancedAux.Family

/-!
# A balanced path decomposition of every finite graph

Attach a pendant leaf at each even-degree vertex, including isolated vertices.
The enlarged graph has all degrees odd and at most twice the original order.
Apply the all-odd path decomposition, contract the pendant edges in each path,
and discard the empty results. Every original vertex has at most two endpoint
occurrences, and the number of paths is at most the original order.
-/

open SimpleGraph

namespace Lovasz

private noncomputable local instance (priority := 2000) balancedAdjDecidable
    {W : Type*} (G : SimpleGraph W) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

open scoped Classical in
/-- The balanced decomposition has exactly one endpoint at every odd-degree
vertex and at most two at every even-degree vertex. -/
theorem balanced_path_decomposition_parity {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ k ≤ Fintype.card V, ∃ P : Fin k → PathPiece V,
      Covers P G.edgeFinset ∧
      (∀ v, endpointCount P v ≤ 1 + (if Even (G.degree v) then 1 else 0)) ∧
      ∀ v, Odd (G.degree v) → endpointCount P v = 1 := by
  classical
  let S : V → Prop := fun v => Even (G.degree v)
  let H := BalancedAux.pendantGraph G S
  have hodd : ∀ w, Odd (H.degree w) := BalancedAux.pendant_all_odd G
  obtain ⟨k₀, P, hP, hend⟩ := all_odd_path_decomposition H hodd
  have hk₀ : k₀ ≤ Fintype.card V := by
    have ht := twice_card_eq_of_endpoint_once P hend
    have hs := Fintype.card_subtype_le S
    rw [Fintype.card_sum] at ht
    omega
  obtain ⟨k, hk, Q, hQ, hbound, hexact⟩ := BalancedAux.contract_family G S P hP
  refine ⟨k, hk.trans hk₀, Q, hQ, ?_, ?_⟩
  · intro v
    have hb := hbound v
    rw [BalancedAux.projected_ends_sum] at hb
    simpa only [hend, S, dite_eq_ite] using hb
  · intro v hv
    have hn : ¬S v := Nat.not_even_iff_odd.mpr hv
    rw [hexact v hn, hend]

open scoped Classical in
/-- A parity-sensitive endpoint bound for the balanced decomposition. -/
theorem balanced_path_decomposition_parity_bound {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ k ≤ Fintype.card V, ∃ P : Fin k → PathPiece V,
      Covers P G.edgeFinset ∧
      ∀ v, endpointCount P v ≤ 1 + (if Even (G.degree v) then 1 else 0) := by
  obtain ⟨k, hk, P, hP, hend, _⟩ := balanced_path_decomposition_parity G
  exact ⟨k, hk, P, hP, hend⟩

open scoped Classical in
/-- Every finite simple graph admits an edge partition into at most its order
many nonempty simple paths, with each vertex an endpoint at most twice. -/
theorem balanced_path_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ k ≤ Fintype.card V, ∃ P : Fin k → PathPiece V,
      Covers P G.edgeFinset ∧ ∀ v, endpointCount P v ≤ 2 := by
  classical
  obtain ⟨k, hk, P, hP, hend⟩ := balanced_path_decomposition_parity_bound G
  refine ⟨k, hk, P, hP, fun v => ?_⟩
  have hv := hend v
  split_ifs at hv <;> omega

end Lovasz
