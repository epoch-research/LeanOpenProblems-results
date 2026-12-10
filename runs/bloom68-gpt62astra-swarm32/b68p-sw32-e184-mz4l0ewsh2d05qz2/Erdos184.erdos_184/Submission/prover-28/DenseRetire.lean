import Submission.RouteCover
import Submission.CloseDensePaths
import Submission.ProxyQuota
import Submission.PathFamilyLift
import Submission.SmallPath
import Submission.DenseClusterOracle
import Submission.DenseNumbers

/-! # Retiring a constant fraction of an eligible set in a semidense graph

Choose disjoint reservoirs and eligible vertices, cover their internal edges by
bounded-endpoint paths, and return through a simple itinerary of robust blocks.
-/
namespace Erdos184Aux
open scoped Classical

theorem dense_retirement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (hn : denseThreshold ≤ Fintype.card V)
    (hm : ∀ v, (Fintype.card V : ℝ) ^ ((99 : ℝ) / 100) ≤ (G.degree v : ℝ))
    (hA : Fintype.card V ≤ 10*A.card) :
    ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128 * X.card ∧
      J ≤ G ∧ (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → J.Adj x y) ∧ cost J ≤ 8 * Fintype.card V := by
  classical
  obtain ⟨q, hs⟩ := exists_denseScale _ hn
  obtain ⟨D⟩ := exists_dense_setup G A q hs (fun v => hs.degree (hm v)) hA
  obtain ⟨X,J,hX,hsize,hJ,hL,hcap⟩ := D.chooseProxy hs
  obtain ⟨k,a,b,p,hk,hp,he,hpd,_,hun⟩ := exists_long_paths_in G X (fun K => exists_small_path_family K)
  obtain ⟨r,hrd,hrv,hre⟩ := close_dense_paths G hs D X hX J hJ hL hcap a b p hk
    (fun i => (hp i).2.2) he hpd
  obtain ⟨J',hle,hXX,hcost⟩ := cover_XX_from_routes G X a b p r hk hp hpd hun hrd hrv hre
  exact ⟨X, J', fun _ h => D.eligible (hX h), hsize, hle, hXX, by omega⟩

end Erdos184Aux
