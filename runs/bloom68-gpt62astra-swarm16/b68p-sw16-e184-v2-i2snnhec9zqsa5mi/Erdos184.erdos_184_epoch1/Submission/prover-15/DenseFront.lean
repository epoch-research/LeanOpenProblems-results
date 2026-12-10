import Submission.LocalOracle
import Submission.PickLive
import Submission.DenseScale

/-! # The routed target set of a one-sided dense patch -/

namespace Erdos184
open SimpleGraph DenseScale
variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Select a positive fraction of the high-degree terminals, together with a robust
routing relation. Edges across distinct classes of this relation have low degree at targets. -/
theorem denseFront (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (hr : 1000000 ≤ r) (lo : r^1000 ≤ Fintype.card V) (hi : Fintype.card V ≤ r^1001)
    (hsize : Fintype.card V ≤ 8*S.card)
    (hd : ∀ x ∈ S, (Fintype.card V)^999 ≤ (G.degree x)^1000) :
    ∃ U ⊆ S, ∃ A ⊆ U, ∃ part : V → Fin (r^4), S.card ≤ 2^17*A.card ∧
      (∀ x ∈ A, (Bridge.weak G U part (r^1070)).degree x < r^800) ∧
      RouteOracle G A (fun x y => (Bridge.strong G U part (r^1070)).Reachable (part x) (part y))
        ((4*r^4+3)*r^4) (Fintype.card V*r^10) (r^65) (r^960) := by
  classical
  let _ := lowerOfLe lo
  let _ := upperOfLe hi
  have hr0 : 0 < r := by omega
  have hS : S.Nonempty := Finset.card_pos.mp (by have hp := Nat.pow_pos (n := 1000) hr0; omega)
  let N := fun x => G.neighborFinset x
  let J := Router.codegreeGraph N (r^989)
  have dN (x) (hx : x ∈ S) : r^999 ≤ (N x).card := degree_lower lo (hd x hx)
  have dJ : Router.IndepBound J S (r^4) := Router.indepBound_codegree S N (r^999) (r^989) (r^4) dN (by scale_bound r)
  let R := Router.buildLayout J S (r^300) hS dJ (by positivity)
  have hsmall : 16*(4*r^300*(r^4)^2+(r^4)^2*r^1070/r^800) ≤ Fintype.card V := by scale_bound r
  have hcut : 2*((S\R.live).card + (Fintype.card (Fin (r^4)))^2*r^1070/r^800) ≤ S.card := by
    rw [Fintype.card_fin]
    have := R.loss
    omega
  obtain ⟨A,hA,hfrac,hdeg,hquota,hbridge⟩ := Bridge.choose_patch_target G S R.live R.label
    (r^1070) (r^800) (r^5) R.live_sub hcut (by positivity) (by rw [Fintype.card_fin]; scale_exp r)
  refine ⟨R.live,R.live_sub,A,hA,R.label,hfrac,hdeg,?_⟩
  apply R.oracle hA (by scale_bound r) hquota _ (by scale_bound r) (by scale_bound r) le_rfl
  intro i j
  exact hbridge i j

end Erdos184
