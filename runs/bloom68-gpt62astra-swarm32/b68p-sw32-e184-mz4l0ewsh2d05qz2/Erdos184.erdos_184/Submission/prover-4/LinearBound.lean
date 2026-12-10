import Submission.Outer4
import Submission.DenseClusterOracle
import Submission.ProxyQuota
import Submission.SmallPath
import Submission.PathFamilyLift
import Submission.CloseDensePaths
import Submission.RouteCover

/-! # Dense retirement and uniform linear decomposition cost -/

open Erdos184Aux SimpleGraph Finset
open scoped Classical
universe u

theorem Erdos184Aux.dense_retirement {V : Type u} [Fintype V] [dec : DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (hn : denseThreshold ≤ Fintype.card V)
    (hm : ∀ v, (Fintype.card V : ℝ) ^ ((99 : ℝ) / 100) ≤ (G.degree v : ℝ))
    (hA : Fintype.card V ≤ 10 * A.card) :
    ∃ (X : Finset V) (J : SimpleGraph V), X ⊆ A ∧ Fintype.card V ≤ 128 * X.card ∧
      J ≤ G ∧ (∀ v ∈ X, ∀ w ∈ X, G.Adj v w → J.Adj v w) ∧ cost J ≤ 8 * Fintype.card V := by
  classical
  have hdec : dec = Classical.decEq V := Subsingleton.elim _ _
  subst dec
  obtain ⟨q, hs⟩ := exists_denseScale _ hn
  obtain ⟨D⟩ := exists_dense_setup G A q hs (fun v ↦ hs.degree (hm v)) hA
  obtain ⟨X, J, hX, hsize, hJ, hL, hcap⟩ := D.chooseProxy hs
  obtain ⟨k, a, b, p, hk, hp, he, hd, _, hun⟩ :=
    exists_long_paths_in G X (fun K ↦ exists_small_path_family K)
  obtain ⟨r, hr, hrX, hrE⟩ := close_dense_paths G hs D X hX J hJ hL hcap a b p hk
    (fun i ↦ (hp i).2.2) he hd
  obtain ⟨H, hHG, hXX, hc⟩ := cover_XX_from_routes G X a b p r hk hp hd hun hr hrX hrE
  exact ⟨X, H, hX.trans D.eligible, hsize, hHG, hXX, hc.trans (Nat.mul_le_mul_right _ (by decide))⟩

theorem Erdos184Aux.linear_cycle_cost :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      cost G ≤ K * Fintype.card V :=
  Erdos184Aux.linear_bound_from_dense4.{u} (@Erdos184Aux.dense_retirement.{u})

