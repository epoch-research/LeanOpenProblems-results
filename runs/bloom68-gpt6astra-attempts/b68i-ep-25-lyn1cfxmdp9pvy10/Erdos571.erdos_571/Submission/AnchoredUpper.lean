import Submission.AnchoredUpper.AlmostRegular
import Submission.AnchoredUpper.Regularization

/-!
# Full upper transfer for anchored subdivisions

The proof combines recursive heavy-path scarcity, cleaning of length-`k+2`
paths, role-color averaging, globally private path packing, an auxiliary graph
on at most twice the maximum degree, and connected bipartition orientation.
Uniform regularization and a finite-order bound give the global extremal
contract, not just an eventual or almost-regular-host estimate.
-/

namespace Erdos571Proof

open SimpleGraph

/-- The anchored upper transfer, including `k = 1` and every graph order. -/
theorem anchored_upper {V : Type*} [Finite V] (J : SimpleGraph V)
    (fc : J.Coloring Bool) (hconn : J.Connected) (_hEdge : J ≠ ⊥)
    {γ : ℝ} (hγ : 1 ≤ γ) (hγ2 : γ < 2) {k : ℕ} (hk : 1 ≤ k)
    (hupper : HasExtremalUpper J γ) :
    HasExtremalUpper (AnchoredGraph.Q J fc k) (1 + 1 / ((k : ℝ) + 2 - γ)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC, hupper⟩ := hupper
  apply AnchoredUpper.upper_of_regular_bound
  · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro K hK
    obtain ⟨δ₀, B, _, hB, hbound⟩ := AnchoredUpper.almost_regular_bound.{0} J fc hconn hk
      (by linarith : 0 ≤ γ) hC hupper (K : ℝ) (by exact_mod_cast (show 1 ≤ K by omega))
    refine ⟨δ₀, B, hB, ?_⟩
    intro W instW instN G instG hδ hreg hfree
    exact hbound G G.maxDegree G.minDegree hδ G.minDegree_le_degree G.degree_le_maxDegree
      (by exact_mod_cast hreg) hfree

end Erdos571Proof
