import Submission.Proof.PreclusterStar
import Submission.Proof.RetuneBridge

/-! Precluster consequences: external reservoirs cost ten per used label,
local B-degree nine, and the full physical B-codegree bill. No clustering. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace StarRetune134
open Finset SimpleGraph MaskCleanup
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

theorem reservoir_ball_cap {H B : SimpleGraph V} (hc : BallCap H B)
    (x z : V) (U : Finset V) (hU : U ⊆ H.neighborFinset x) :
    (U ∩ closedHBall B 2 z).card ≤ 10 :=
  (card_le_card (inter_subset_inter hU (Subset.refl _))).trans (hc x z)

/-- The used label z need not be in the neighborhood or reservoir. -/
theorem external_used_ball_cost {H B : SimpleGraph V} (hc : BallCap H B)
    (x : V) (U F : Finset V) (hU : U ⊆ H.neighborFinset x) :
    (U ∩ F.biUnion (closedHBall B 2)).card ≤ 10*F.card := by
  have he : U ∩ F.biUnion (closedHBall B 2) = F.biUnion (fun z => U ∩ closedHBall B 2 z) := by
    ext y
    simp only [mem_inter,mem_biUnion]
    aesop
  rw [he]
  calc
    _ ≤ ∑ z ∈ F, (U ∩ closedHBall B 2 z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ F, 10 := sum_le_sum (fun z _ => reservoir_ball_cap hc x z U hU)
    _ = _ := by simp [mul_comm]

theorem fresh_reservoir_size {H B : SimpleGraph V} (hc : BallCap H B)
    (x : V) (U F : Finset V) (hU : U ⊆ H.neighborFinset x) :
    U.card - 10*F.card ≤ (U \ F.biUnion (closedHBall B 2)).card := by
  have hb := external_used_ball_cost hc x U F hU
  have hs := card_sdiff_add_card_inter U (F.biUnion (closedHBall B 2))
  omega

/-- Ten colors are chosen separately at EACH physical anchor. No global
coloring, clustering, or width-versus-global-degree premise is present. -/
theorem per_anchor_ten_coloring {H B : SimpleGraph V} (hc : LocalDegreeCap H B) (x : V) :
    Nonempty ((B.induce (H.neighborSet x)).Coloring (Fin 10)) := by
  apply Cleanup.coloring_of_degree_le _ 9
  intro y
  have hm := congrArg Finset.card (B.map_neighborFinset_induce (s := H.neighborSet x) y)
  have hd : (B.induce (H.neighborSet x)).degree y =
      (H.neighborFinset x ∩ B.neighborFinset y).card := by
    simpa only [card_map,card_neighborFinset_eq_degree,← neighborFinset_def,inter_comm] using hm
  rw [hd]
  exact hc x y y.property

/-- Induced physical-neighborhood B-edge count, without a parts partition. -/
def localBEdges (H B : SimpleGraph V) (x : V) : ℕ :=
  (B.induce (H.neighborSet x)).edgeFinset.card

def orderedBCharge (H B : SimpleGraph V) : ℕ :=
  ∑ x : V, ∑ y : V, if B.Adj x y then WeakSector.codeg H x y else 0

def physicalBCharge (H B : SimpleGraph V) : ℝ :=
  ∑ p ∈ B.edgeFinset, (WeakSector.pairCodeg H p:ℝ)

theorem twice_localBEdges (H B : SimpleGraph V) (x : V) :
    2*localBEdges H B x = ∑ y ∈ H.neighborFinset x, ∑ z ∈ H.neighborFinset x,
      if B.Adj y z then 1 else 0 := by
  have hs (f : V → ℕ) : (∑ y : H.neighborSet x, f y.val) = ∑ y ∈ H.neighborFinset x, f y :=
    (sum_subtype (H.neighborFinset x) (fun y => mem_neighborFinset H x y) f).symm
  unfold localBEdges
  rw [SimpleGraph.two_mul_card_edgeFinset,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  change (∑ y : H.neighborSet x, ∑ z : H.neighborSet x, if B.Adj y.val z.val then 1 else 0) = _
  rw [hs (fun y => ∑ z : H.neighborSet x, if B.Adj y z.val then 1 else 0)]
  exact sum_congr rfl (fun y _ => hs (fun z => if B.Adj y z then 1 else 0))

theorem local_edges_bound {H B : SimpleGraph V} (hc : LocalDegreeCap H B) (x : V) :
    2*localBEdges H B x ≤ 9*H.degree x := by
  rw [twice_localBEdges]
  calc
    _ ≤ ∑ _y ∈ H.neighborFinset x, 9 := by
      apply sum_le_sum
      intro y hy
      have he : (∑ z ∈ H.neighborFinset x, if B.Adj y z then 1 else 0) =
          (H.neighborFinset x ∩ B.neighborFinset y).card := by
        have heq : H.neighborFinset x ∩ B.neighborFinset y =
            (H.neighborFinset x).filter (B.Adj y) := by ext z; simp
        rw [heq,card_eq_sum_ones,sum_filter]
      rw [he]
      exact hc x y ((H.mem_neighborFinset x y).mp hy)
    _ = _ := by simp [mul_comm]

theorem ordered_charge_double_count (H B : SimpleGraph V) :
    orderedBCharge H B = ∑ x, 2*localBEdges H B x := by
  have hc (y z : V) : WeakSector.codeg H y z =
      ∑ x : V, if H.Adj y x ∧ H.Adj z x then 1 else 0 := by
    unfold WeakSector.codeg
    rw [sum_boole]
    congr 1
    ext x
    simp
  have he (y z : V) : (if B.Adj y z then WeakSector.codeg H y z else 0) =
      ∑ x : V, if B.Adj y z ∧ H.Adj y x ∧ H.Adj z x then 1 else 0 := by
    rw [hc]
    by_cases hh : B.Adj y z <;> simp [hh]
  unfold orderedBCharge
  simp_rw [he]
  calc
    _ = ∑ y : V, ∑ x : V, ∑ z : V,
        if B.Adj y z ∧ H.Adj y x ∧ H.Adj z x then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
    _ = ∑ x : V, ∑ y : V, ∑ z : V,
        if B.Adj y z ∧ H.Adj y x ∧ H.Adj z x then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [twice_localBEdges]
      simp only [neighborFinset_eq_filter,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hy : H.Adj x y
      · simp only [hy,H.adj_comm y x,true_and,if_true]
        apply sum_congr rfl
        intro z _
        by_cases hz : H.Adj x z <;> simp [hz,H.adj_comm z x]
      · simp [hy,H.adj_comm y x]

theorem ordered_charge_eq_twice (H B : SimpleGraph V) :
    (orderedBCharge H B:ℝ) = 2*physicalBCharge H B := by
  have hs := Sector713.sum_unoriented B (fun p => (WeakSector.pairCodeg H p:ℝ))
  simpa only [orderedBCharge,physicalBCharge,neighborFinset_eq_filter,sum_filter,
    WeakSector.pairCodeg,Sym2.lift_mk,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using hs

theorem physical_charge_double_count (H B : SimpleGraph V) :
    physicalBCharge H B = ∑ x, (localBEdges H B x:ℝ) := by
  have h1 := ordered_charge_eq_twice H B
  have h2 : (orderedBCharge H B:ℝ) = ∑ x, 2*(localBEdges H B x:ℝ) := by
    exact_mod_cast ordered_charge_double_count H B
  rw [← mul_sum] at h2
  linarith

theorem physical_charge_bound {H B : SimpleGraph V} (hc : LocalDegreeCap H B) :
    physicalBCharge H B ≤ 9*(H.edgeFinset.card:ℝ) := by
  have ho : orderedBCharge H B ≤ 2*9*H.edgeFinset.card := by
    rw [ordered_charge_double_count]
    calc
      _ ≤ ∑ x, 9*H.degree x := sum_le_sum (fun x _ => local_edges_bound hc x)
      _ = _ := by rw [← mul_sum,H.sum_degrees_eq_twice_card_edges]; ring
  have hr : (orderedBCharge H B:ℝ) ≤ 2*9*(H.edgeFinset.card:ℝ) := by exact_mod_cast ho
  rw [ordered_charge_eq_twice] at hr
  linarith

end
end StarRetune134
