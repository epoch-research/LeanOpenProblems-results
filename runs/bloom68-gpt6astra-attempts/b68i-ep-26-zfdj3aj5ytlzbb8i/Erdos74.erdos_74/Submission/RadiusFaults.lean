import Submission.Radius
import Submission.RadiusBFS
import Submission.RadiusPaths

/-!
# Radius compression with edge faults

A connected finite graph of root height at most `R` that remains non-bipartite
after fewer than `t` edge deletions has a fault-avoiding odd closed walk of
length at most `t * (2 * R + 1)` for every such deletion set.

The BFS tree is chosen in the original graph. Its surviving forest is extended
inside the faulted graph, which need not be connected. The extra-edge count and
the path-run bound control the fundamental odd closed walk.
-/

namespace Erdos74Radius

open Finset SimpleGraph

/-- Edge faults increase the odd-walk bound by at most a factor `D.card + 1`.
No connectedness assumption is made on the graph after deletion. -/
theorem exists_short_odd_closedWalk_deleteEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (r : V) (R : ℕ)
    (hR : ∀ v, G.dist r v ≤ R) (D : Finset (Sym2 V))
    (hnb : ¬ (G.deleteEdges D).Colorable 2) :
    ∃ v, ∃ p : (G.deleteEdges D).Walk v v,
      Odd p.length ∧ p.length ≤ (D.card + 1) * (2 * R + 1) := by
  classical
  obtain ⟨T, hTG, hT, hTR⟩ := exists_spanningTree_height_le hG r R hR
  have hB : (T.deleteEdges D).IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (T.deleteEdges_le D) hT.isAcyclic
  obtain ⟨F, hBF, hFH, hF, hreach⟩ :=
    (G.deleteEdges D).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (SimpleGraph.deleteEdges_mono hTG) hB
  apply exists_short_odd_closedWalk_of_bipartite_spanning hFH hF.colorable_two ?_ hnb
  intro u v huv
  have hr : F.Reachable u v := by
    rw [hreach]
    exact huv.reachable
  obtain ⟨p, hp⟩ := hr.exists_isPath
  exact ⟨p, forest_path_length_le_faults hG (hFH.trans (G.deleteEdges_le D))
    hF hT r R hTR D hBF p hp⟩

/-- Full radius compression from a root-distance bound. The implication also
holds at `t = 0`, when both robustness conditions are vacuous. -/
theorem EdgeRobust.shortOddRobust_of_root_dist_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (h : EdgeRobust G t)
    (hG : G.Connected) (r : V) (R : ℕ) (hR : ∀ v, G.dist r v ≤ R) :
    ShortOddRobust G (t * (2 * R + 1)) t := by
  apply shortOddRobust_iff_deleted_walks.mpr
  intro D hD
  obtain ⟨v, p, ho, hl⟩ := exists_short_odd_closedWalk_deleteEdges hG r R hR D (h D hD)
  refine ⟨v, p, ho, hl.trans ?_⟩
  exact Nat.mul_le_mul_right (2 * R + 1) (by omega)

/-- A center realizing the extended-natural radius gives a natural root-distance
bound in a connected graph. -/
lemma exists_root_dist_le_of_radius_le {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (R : ℕ) (hR : G.radius ≤ (R : ℕ∞)) :
    ∃ r : V, ∀ v, G.dist r v ≤ R := by
  have : Nonempty V := hG.nonempty
  obtain ⟨r, hr⟩ := G.exists_eccent_eq_radius
  refine ⟨r, fun v => ?_⟩
  have hd : G.edist r v ≤ (R : ℕ∞) :=
    SimpleGraph.edist_le_eccent.trans (hr.trans_le hR)
  rw [← (hG r v).coe_dist_eq_edist] at hd
  exact_mod_cast hd

/-- Full edge-fault radius compression using Mathlib's radius. -/
theorem EdgeRobust.shortOddRobust_of_radius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (h : EdgeRobust G t)
    (hG : G.Connected) (R : ℕ) (hR : G.radius ≤ (R : ℕ∞)) :
    ShortOddRobust G (t * (2 * R + 1)) t := by
  obtain ⟨r, hr⟩ := exists_root_dist_le_of_radius_le hG R hR
  exact h.shortOddRobust_of_root_dist_le hG r R hr

/-- A non-bipartite connected graph cannot have root height zero. -/
lemma root_radius_pos_of_not_colorable {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r : V) (R : ℕ) (hR : ∀ v, G.dist r v ≤ R)
    (hnb : ¬ G.Colorable 2) : 0 < R := by
  by_contra hn
  have hzero : R = 0 := by omega
  have heq (v : V) : r = v := by
    apply hG.dist_eq_zero_iff.mp
    have := hR v
    omega
  apply hnb
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro u v huv
  exact (huv.ne ((heq u).symm.trans (heq v))).elim

/-- Composed compression and exact trimming: the witness is an actual subgraph
on a subset of the original vertices, not a minor or quotient. -/
theorem EdgeRobust.exact_witness_of_root_dist_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (h : EdgeRobust G t) (ht : 0 < t)
    (hG : G.Connected) (r : V) (R : ℕ) (hR : ∀ v, G.dist r v ≤ R) :
    ∃ S : Finset V, S.card < 2 * (t * (2 * R + 1)) ^ t ∧
      ∃ H : SimpleGraph ↥(S : Set V), H ≤ G.induce (S : Set V) ∧
        ExactEdgeBipartization H t := by
  have hnb : ¬ G.Colorable 2 := by
    simpa using h ∅ (by simpa using ht)
  have hpos := root_radius_pos_of_not_colorable hG r R hR hnb
  have hL : 2 ≤ t * (2 * R + 1) := by
    calc
      2 ≤ 2 * R + 1 := by omega
      _ ≤ t * (2 * R + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (2 * R + 1) (show 1 ≤ t from ht)
  exact shortOddRobust_exact_witness hL ht (h.shortOddRobust_of_root_dist_le hG r R hR)

/-- Radius-at-most version of the actual exact edge-bipartization witness. -/
theorem EdgeRobust.exact_witness_of_radius_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ} (h : EdgeRobust G t) (ht : 0 < t)
    (hG : G.Connected) (R : ℕ) (hR : G.radius ≤ (R : ℕ∞)) :
    ∃ S : Finset V, S.card < 2 * (t * (2 * R + 1)) ^ t ∧
      ∃ H : SimpleGraph ↥(S : Set V), H ≤ G.induce (S : Set V) ∧
        ExactEdgeBipartization H t := by
  obtain ⟨r, hr⟩ := exists_root_dist_le_of_radius_le hG R hR
  exact h.exact_witness_of_root_dist_le ht hG r R hr

end Erdos74Radius
