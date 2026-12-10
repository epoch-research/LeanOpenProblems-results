import Submission.HeavyRect
import Submission.HeavyRich
import Submission.HeavyPadding
import Submission.SubpathCount

/-! # Completing a pinned family of short rich paths. -/

namespace Erdos571

open Finset SimpleGraph
open scoped Classical

/-- Avoidance budget for rich `j`-paths. Given an endpoint-pair count pinning
one anchor, this budget suffices to realize arbitrary rich `k`-paths (`j≤k`)
with budget `B`, and both anchors, after thinning. -/
def pinnedBudget (C t k B : ℕ) : ℕ := (B + k + 2*t + 3) * (2*C*(4*C)^t+1)

/-- Conversion from many rich short paths observed from a fixed anchor to two
anchored branch sets supporting *all* cross paths of the desired length. -/
theorem anchored_fat_of_pinned {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V) (R : V → V → Prop) (j k t C D B : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k)
    (ht : 0 < t) (hD : 0 < D) (hsize : 4*C*t ≤ D) (hmax : ∀ v, G.degree v ≤ D)
    (hp : D^j ≤ C * E571.pairCount R (G.neighborFinset w) (PathCount.reach G w (j-1)))
    (hbase : ∀ x ∈ G.neighborFinset w, ∀ y ∈ PathCount.reach G w (j-1), R x y →
      RichPath G j x y (pinnedBudget C t k B)) :
    ∃ X : Finset V, X.card = t ∧ (∀ x ∈ X, G.Adj w x) ∧
      ∃ b : V, ∃ U : Finset V, b ≠ w ∧ b ∉ X ∧ U.card = t ∧
        w ∉ U ∧ b ∉ U ∧ Disjoint X U ∧ (∀ u ∈ U, G.Adj b u) ∧
        ∀ x ∈ X, ∀ u ∈ U, RichPath G k x u B := by
  classical
  let m := B + k + 2*t + 3
  have hb : m ≤ pinnedBudget C t k B := Nat.le_mul_of_pos_right _ (by omega : 0 < 2*C*(4*C)^t+1)
  let pool := fun v : V ↦ PathCount.reach G v (j-1)
  have hpool (v : V) : (pool v).card ≤ D^(j-1) := PathCount.card_reach_le G hmax v
  have hN : D*(D^(j-1)) = D^j := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1≤j)]
  have hpen (x) (hx : x ∈ G.neighborFinset w) (y) (hy : y ∈ pool w) (hr : R x y) :
      m*(2*C*(4*C)^t+1)+1 ≤ ((pool x).filter fun z ↦ G.Adj y z).card := by
    apply (hbase x hx y hy hr).lt_card_good_penult hj
    intro p hp hwalk
    exact PathCount.mem_reach.mpr ⟨p, hwalk, hp, rfl⟩
  obtain ⟨X, hX, hc, Z, Y, hY, hZn, hYn, hR, hZY, hYZ⟩ :=
    E571.rich_rect_core (m:=m) R (fun z y ↦ G.Adj y z) (G.neighborFinset w) (pool w) pool
      hD (pow_pos hD _) ht (by simpa using hmax w) (hpool w) (hN ▸ hp) hsize
      (fun v _ ↦ hpool v) hpen
  have hZY' (z) (hz : z ∈ Z) : m ≤ (Y.filter (G.Adj z)).card := by
    simpa only [← G.adj_comm z] using hZY z hz
  have hbase' (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : RichPath G j x y m :=
    (hbase x (hX hx) y (hY hy) (hR x hx y hy)).mono hb
  refine ⟨X, hc, fun x hx ↦ (G.mem_neighborFinset w x).mp (hX hx), ?_⟩
  rw [← hc]
  exact anchored_fat_of_core (w:=w) hjk (by rw [hc]) hYn hZn hYZ hZY' hbase'

end Erdos571
