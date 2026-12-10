import Submission.Protection
import Submission.Child
import Submission.Parent

/-! # The dense reduction

The hierarchy supplies a parent region with sufficiently many vertices in its
stronger children. Partition the available edge set for routing into two colors:
the child buckets lift a decomposition of the smaller graph using blue edges;
the unpaid parent still has the red cut certificate and all its exterior lists.
The price of both the discarded parallel edges and the parent is proportional
to the number of vertices saved, not to the original order.
-/
namespace EG
noncomputable section
open Finset Hierarchy

/-- Change in the edge-partition budget per saved vertex of a dense reduction. -/
def denseRate : ℝ := 102 / eta

def denseThreshold : ℕ := max Hierarchy.threshold Protection.threshold

theorem denseStep {V : Type*} [Fintype V] [DecidableEq V] (E : Edges V) (S : Finset V)
    (hn : denseThreshold ≤ S.card) (hon : On E S)
    (hdense : (S.card : ℝ)^2 / (logOrder S.card)^6 < (E.card : ℝ)) : DenseSplit E S denseRate := by
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  obtain ⟨w⟩ := cluster_at_threshold E S hn₁ hon hdense
  obtain ⟨_, blue, _, hb, _, _, hk, survives⟩ := exists_protected w hn₂
  obtain ⟨c⟩ := exists_compressed w hn₂ hon hb hk
  let S' := S.image (Lift.collapse c.buckets)
  have hsav : (S'.card : ℝ) ≤ S.card - eta * w.C.card / 2 := c.saving
  have hη : 0 < eta := by norm_num [eta]
  have hlarge := (Filter.eventually_atTop.mp eventually_log_room).choose_spec S.card hn₂
  have hL : 0 < logOrder S.card := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) hlarge.2.1
  have hnpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hlarge.1)
  have hC : (0 : ℝ) < w.C.card :=
    lt_of_lt_of_le (div_pos hnpos (pow_pos hL 12)) w.parent_large
  have hlt : S'.card < S.card := by exact_mod_cast (by linarith [mul_pos hη hC] : (S'.card : ℝ) < S.card)
  refine ⟨_, S', c.reduction.onGraph, hlt, fun k pq => ?_⟩
  have hp : Parts E (k + (c.cost : ℝ) + 50 * (w.C.card : ℝ)) := by
    apply c.reduction.convert pq
    intro U hu _
    apply parent_parts w hn₂ (Lift.unpaid_on hon) (survives U hu)
    intro y hy x hx
    obtain ⟨hxC,he⟩ := mem_filter.mp (w.neighbors y hy hx)
    exact mem_filter.mpr ⟨hxC,hu.unpaid_crossing c.sub hxC hy (mem_sdiff.mp (w.listed_sub hy)).2 he⟩
  have hc : (c.cost : ℝ) ≤ w.C.card := Nat.cast_le.mpr c.cheap
  have hh : 51 * (w.C.card : ℝ) ≤ denseRate * ((S.card : ℝ) - S'.card) := by
    unfold denseRate
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith only [hsav]
  exact hp.mono (by linarith)

end
end EG
