import Submission.LowerPolynomial
import Submission.LowerFuncGraph
import Submission.LowerHostCoords
import Submission.LinearDimension
/-! Counting coordinates in a subgraph of the polynomial function graph. -/
open Fintype SimpleGraph
namespace Erdos571.Lower

theorem card_le_of_polyFunc_copy {F K E B Z W V S : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype E] [Fintype B] [Fintype Z] [Fintype W] [Fintype V] [Fintype S]
    (eqv : (Z ⊕ W) ≃ B) (c : W × Mon E (B ⊕ Z) → K) {H : SimpleGraph V}
    (h : H.Copy (funcGraph (polyFunc c))) (es : E ↪ H.edgeSet)
    (vS : S → V) (jS : S → Option B)
    (hind : AlgebraicIndependent F (Sum.elim c (fun s => hostAug eqv (h (vS s)) (jS s)))) :
    card S + card W * card E ≤ card V * card B := by
  classical
  let pts : E ↪ ((B → K) × (Z → K)) :=
    (es.trans h.mapEdgeSet).trans (funcGraphEdgeEquiv (polyFunc c)).symm.toEmbedding
  let inpt (i : E) : B ⊕ Z → K := Sum.elim (pts i).1 (pts i).2
  let bank (p : V × B) : K := hostCoord eqv (h p.1) p.2
  let M : IntermediateField F K := IntermediateField.adjoin F (Set.range bank)
  have in_bank (v : V) (b : B) : hostCoord eqv (h v) b ∈ M :=
    IntermediateField.subset_adjoin _ _ ⟨(v,b),rfl⟩
  have hleft (i : E) : ∃ v, h v = Sum.inl (pts i).1 := by
    obtain ⟨v, _, hv⟩ := (funcGraph_copy_endpoints h (es i)).1
    exact ⟨v,hv⟩
  have hright (i : E) : ∃ v, h v = Sum.inr ((pts i).2, polyFunc c (pts i).1 (pts i).2) := by
    obtain ⟨v, _, hv⟩ := (funcGraph_copy_endpoints h (es i)).2
    exact ⟨v,hv⟩
  have hIn (i : E) (j : B ⊕ Z) : inpt i j ∈ M := by
    rcases j with b|z
    · obtain ⟨v,hv⟩ := hleft i
      simpa [hv,inpt] using in_bank v b
    · obtain ⟨v,hv⟩ := hright i
      simpa [hv,inpt] using in_bank v (eqv (.inl z))
  have hOut (i : E) (w : W) : polyFunc c (pts i).1 (pts i).2 w ∈ M := by
    obtain ⟨v,hv⟩ := hright i
    simpa [hv] using in_bank v (eqv (.inr w))
  let p (i : E) (j : B ⊕ Z) : M := ⟨inpt i j, hIn i j⟩
  have hp : Function.Injective p := by
    intro i k hik
    apply pts.injective
    apply Prod.ext <;> funext d
    · exact congrArg Subtype.val (congrFun hik (.inl d))
    · exact congrArg Subtype.val (congrFun hik (.inr d))
  let rows (i : E) (u : Mon E (B ⊕ Z)) : M := feature (p i) u
  have hm : LinearIndependent M rows := feature_row_independent p hp
  have hcoef (i : E) (j : Mon E (B ⊕ Z)) : (rows i j : K) = feature (inpt i) j := by
    exact map_feature (algebraMap M K) _ _
  have heq (i : E) (a : W) : (∑ j, (rows i j : K) * c (a,j)) ∈ M := by
    simpa only [hcoef, polyFunc, evalPoly, mul_comm, inpt] using hOut i a
  have hfresh (s : S) : hostAug eqv (h (vS s)) (jS s) ∈ M :=
    hostAug_mem eqv M (in_bank (vS s)) _
  simpa only [card_prod] using indep_count_le_of_linear_constraints bank c _ hind hfresh rows hm heq
end Erdos571.Lower
