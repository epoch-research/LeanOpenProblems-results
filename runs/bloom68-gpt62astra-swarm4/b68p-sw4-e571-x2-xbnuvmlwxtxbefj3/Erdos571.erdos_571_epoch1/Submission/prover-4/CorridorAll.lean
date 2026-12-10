import Submission.HeavyControl
import Submission.CorridorDegree
import Submission.Regularization

/-!
# Extremal exponent of the two-guarded corridor of a bipartite graph

Subdivide the edges of a fixed connected bipartite graph into paths of length `k`.
On each old color class attach a separate guard to that class by single edges.
The upper-exponent map on average degrees is `x ↦ 1 / (k + 1 - x)`.
-/

namespace Erdos571.Corridor

open SimpleGraph SimpleGraph.Regularization Erdos571.Densification

/-- Quantitative upper transfer for one fixed graph (not a family of graphs). -/
theorem guardGraph_bound_all {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) {k : ℕ} (hk : 1 ≤ k) (hconn : (relGraph R).Connected)
    {x C : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hC : 0 ≤ C)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n:ℝ)^(1+x)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, (extremalNumber n (guardGraph k R) : ℝ) ≤
      C' * (n:ℝ)^(1+1/((k:ℝ)+1-x)) := by
  let δ : ℝ := 1 / ((k:ℝ) + 1 - x)
  have hδ : 0 < δ := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [δ]
    exact one_div_pos.mpr (by linarith)
  let K := factor δ
  have hK : 1 ≤ K := by dsimp [K, factor, scale]; omega
  let L := max 1 (countBadThreshold k K)
  obtain ⟨M, d₀, hctrl⟩ := exists_heavy_control.{0} R hk hK (show 1 ≤ L from le_max_left ..)
  let dmin := max 1 (max d₀ (countDegreeThreshold k K))
  let Creg : ℝ := max (dmin : ℝ) (degreeFactor k K M C x)
  have hCreg : 0 ≤ Creg := (Nat.cast_nonneg _).trans (le_max_left ..)
  refine ⟨4 * Creg, by positivity, ?_⟩
  apply extremalNumber_le_of_minDegree (guardGraph k R) δ hδ Creg hCreg
  intro m G _ hm _ hfree hreg
  have hm0 : 0 < Fintype.card (Fin m) := by simpa using hm
  have hm_pow : (0:ℝ) ≤ (m:ℝ)^δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hd : dmin ≤ G.minDegree
  · obtain ⟨bad, hb, hp⟩ := hctrl G (((le_max_left ..).trans (le_max_right ..)).trans hd)
      (fun v => (G.degree_le_maxDegree v).trans hreg) hfree
    have h := corridor_degree_le G bad hk hm0 ((le_max_left ..).trans hd) G.minDegree_le_degree
      (fun v => (G.degree_le_maxDegree v).trans hreg)
      (((le_max_right ..).trans (le_max_right ..)).trans hd) (le_max_right 1 _) hb hp hconn hfree hx0 hx1 hC hex
    simp only [Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hm_pow)
  · have hsmall : (G.minDegree : ℝ) ≤ dmin := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hd))
    exact (hsmall.trans (le_max_left ..)).trans
      (le_mul_of_one_le_right hCreg (Real.one_le_rpow (by exact_mod_cast hm) hδ.le))

end Erdos571.Corridor
