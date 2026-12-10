import Submission.DenseClusterOracle
import Submission.ProxyQuota
import Submission.CloseDensePaths
import Submission.RouteCover
import Submission.PathFamilyLift
import Submission.SmallPath

/-! # Covering the edges on a large fraction of eligible vertices -/

namespace Erdos184Aux
open scoped Classical

/-- In a graph of high minimum degree, one can cover all edges with endpoints
in a large subset of any given eligible set at total cost linear in the order. -/
theorem dense_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (hn : denseThreshold ≤ Fintype.card V)
    (hd : ∀ v, (Fintype.card V : ℝ)^((99:ℝ)/100) ≤ (G.degree v : ℝ))
    (hA : Fintype.card V ≤ 10*A.card) :
    ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128*X.card ∧ J ≤ G ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → J.Adj x y) ∧ cost J ≤ 6 * Fintype.card V := by
  classical
  obtain ⟨q,hs⟩ := exists_denseScale (Fintype.card V) hn
  obtain ⟨D⟩ := exists_dense_setup G A q hs (fun v ↦ hs.degree (hd v)) hA
  obtain ⟨X,P,hX,hsz,hP,hL,hcap⟩ := D.chooseProxy hs
  obtain ⟨k,a,b,p,hk,hp,he,hpd,_hpx,hun⟩ := exists_long_paths_in G X (fun K ↦ exists_small_path_family K)
  obtain ⟨r,hrd,hrv,hre⟩ := close_dense_paths G hs D X hX P hP hL hcap a b p hk (fun i ↦ (hp i).2.2) he hpd
  obtain ⟨J,hJG,hXX,hcost⟩ := cover_XX_from_routes G X a b p r hk hp hpd hun hrd hrv hre
  exact ⟨X,J,hX.trans D.eligible,hsz,hJG,hXX,hcost⟩

end Erdos184Aux
