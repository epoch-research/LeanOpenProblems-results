import Submission.DenseClusterOracle
import Submission.ProxyQuota
import Submission.PathFamilyLift
import Submission.SmallPath
import Submission.CloseDensePaths
import Submission.RouteCover

/-! # Semidense retirement

Routing the internal paths out through the reservoir gives one bounded-cost graph
containing every edge induced by a positive proportion of the eligible set.
-/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem dense_retirement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (hn : denseThreshold ≤ Fintype.card V)
    (hm : ∀ v, (Fintype.card V : ℝ) ^ ((99 : ℝ)/100) ≤ (G.degree v : ℝ))
    (hA : Fintype.card V ≤ 10 * A.card) :
    ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128 * X.card ∧ J ≤ G ∧
      (∀ v ∈ X, ∀ w ∈ X, G.Adj v w → J.Adj v w) ∧ cost J ≤ 8 * Fintype.card V := by
  classical
  obtain ⟨q, hs⟩ := exists_denseScale _ hn
  obtain ⟨D⟩ := exists_dense_setup G A q hs (fun v => hs.degree (hm v)) hA
  obtain ⟨X,J,hX,hsize,hJ,hL,hcap⟩ := D.chooseProxy hs
  obtain ⟨k,a,b,p,hk,hp,he,hpd,hpx,hun⟩ := exists_long_paths_in G X (fun K => exists_small_path_family K)
  obtain ⟨r,hr,hrX,hrE⟩ := close_dense_paths G hs D X hX J hJ hL hcap a b p hk
    (fun i => (hp i).2.2) he hpd
  obtain ⟨C,hC,hcov,hcost⟩ := cover_XX_from_routes G X a b p r hk hp hpd hun hr hrX hrE
  exact ⟨X, C, hX.trans D.eligible, hsize, hC, hcov, by omega⟩

end Erdos184Aux
