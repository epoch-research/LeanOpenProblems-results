import Submission.Proof.UnbalancedCycle.AsymmetricGrowth
import Submission.Proof.UnbalancedCycle.WeightedPeeling

/-! Integer thresholds and the paid dense-graph reduction. No balancing,
regularity, or minimum-degree premise survives in the edge bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u} [Fintype V]
noncomputable section
open scoped Classical

lemma shore_cards_pos {G : SimpleGraph V} {U W : Finset V}
    (hparts : G.IsBipartiteWith U W) (he : 0 < G.edgeFinset.card) :
    0 < U.card ∧ 0 < W.card := by
  have hne : G ≠ ⊥ := SimpleGraph.edgeFinset_nonempty.mp (Finset.card_pos.mp he)
  obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  rcases hparts.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨card_pos.mpr ⟨x, hx⟩, card_pos.mpr ⟨y, hy⟩⟩
  · exact ⟨card_pos.mpr ⟨y, hy⟩, card_pos.mpr ⟨x, hx⟩⟩

lemma exists_shore_root {G : SimpleGraph V} {U W : Finset V}
    (hparts : G.IsBipartiteWith U W) (he : 0 < G.edgeFinset.card) :
    ∃ r ∈ U, 0 < G.degree r := by
  have hne : G ≠ ⊥ := SimpleGraph.edgeFinset_nonempty.mp (Finset.card_pos.mp he)
  obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  rcases hparts.mem_of_adj hxy with ⟨hx, _⟩ | ⟨_, hy⟩
  · exact ⟨x, hx, (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩⟩
  · exact ⟨y, hy, (G.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩⟩

/-- The floor is positive only after paying the linear-size alternative.
Its threshold costs at most e/4 per shore, and loses at most a factor two. -/
lemma shore_threshold {e m : ℕ} (hm : 0 < m) (he : 256 * m < e) :
    1 ≤ e / (128 * m) ∧
      128 * (e / (128 * m)) * m ≤ e ∧
      e ≤ 256 * (e / (128 * m)) * m := by
  let a := e / (128 * m)
  have ha : 1 ≤ a := (Nat.one_le_div_iff (by omega : 0 < 128 * m)).mpr (by omega)
  have hcost : 128 * a * m ≤ e := by
    simpa only [a, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.div_mul_le_self e (128 * m)
  have hrem : e < 128 * m * (a + 1) := Nat.lt_mul_div_succ e (by omega)
  have ham : m ≤ a * m := Nat.le_mul_of_pos_left _ ha
  refine ⟨ha, hcost, ?_⟩
  change e ≤ 256 * a * m
  nlinarith

/-- A dense bipartite graph retains a positive spanning support core after
asymmetric peeling. Both costs come from the same original vertex budget. -/
theorem exists_dense_shore_core (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W)
    (hlarge : 256 * (U.card + W.card) < G.edgeFinset.card) :
    ∃ (H : SimpleGraph V) (a b : ℕ) (r : V),
      H ≤ G ∧ 1 ≤ a ∧ 1 ≤ b ∧
      (∀ v ∈ U, 0 < H.degree v → 32 * a ≤ H.degree v) ∧
      (∀ v ∈ W, 0 < H.degree v → 32 * b ≤ H.degree v) ∧
      r ∈ U ∧ 0 < H.degree r ∧
      G.edgeFinset.card ≤ 256 * a * U.card ∧
      G.edgeFinset.card ≤ 256 * b * W.card := by
  have hepos : 0 < G.edgeFinset.card := by omega
  obtain ⟨hm, hN⟩ := shore_cards_pos hparts hepos
  let a := G.edgeFinset.card / (128 * U.card)
  let b := G.edgeFinset.card / (128 * W.card)
  have ha := shore_threshold hm (show 256 * U.card < G.edgeFinset.card by omega)
  have hb := shore_threshold hN (show 256 * W.card < G.edgeFinset.card by omega)
  change 1 ≤ a ∧ 128 * a * U.card ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 256 * a * U.card at ha
  change 1 ≤ b ∧ 128 * b * W.card ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 256 * b * W.card at hb
  obtain ⟨H, hHG, hU, hW, hpaid⟩ := exists_shore_core G U W a b
  have hHpos : 0 < H.edgeFinset.card := by
    nlinarith [ha.2.1, hb.2.1]
  have hHparts : H.IsBipartiteWith U W :=
    ⟨hparts.disjoint, fun _ _ h => hparts.mem_of_adj (hHG h)⟩
  obtain ⟨r, hrU, hr⟩ := exists_shore_root hHparts hHpos
  exact ⟨H, a, b, r, hHG, ha.1, hb.1, hU, hW, hrU, hr, ha.2.2, hb.2.2⟩

/-- The dense C6 inequality, with the original two shore cardinalities. -/
theorem c6free_dense_edges_cubic (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) (hfree : (cycleGraph 6).Free G)
    (hlarge : 256 * (U.card + W.card) < G.edgeFinset.card) :
    G.edgeFinset.card ^ 3 ≤ 256 ^ 3 * U.card ^ 2 * W.card ^ 2 := by
  obtain ⟨H, a, b, r, hHG, ha, hb, hU, hW, hrU, hr, heA, heB⟩ :=
    exists_dense_shore_core G U W hparts hlarge
  have hHparts : H.IsBipartiteWith U W :=
    ⟨hparts.disjoint, fun _ _ h => hparts.mem_of_adj (hHG h)⟩
  have hfreeH : (cycleGraph 6).Free H := fun h => hfree (h.mono_right hHG)
  have hshore := c6_core_shore_lower_bound H U W hHparts ha hb hU hW r hrU hr hfreeH
  calc
    G.edgeFinset.card ^ 3 = G.edgeFinset.card ^ 2 * G.edgeFinset.card := by ring
    _ ≤ (256 * a * U.card) ^ 2 * (256 * b * W.card) :=
      Nat.mul_le_mul (pow_le_pow_left' heA 2) heB
    _ = (256 ^ 3 * U.card ^ 2 * W.card) * (a ^ 2 * b) := by ring
    _ ≤ (256 ^ 3 * U.card ^ 2 * W.card) * W.card := Nat.mul_le_mul_left _ hshore
    _ = 256 ^ 3 * U.card ^ 2 * W.card ^ 2 := by ring

/-- The dense C8 inequality is oriented: root in U. It holds without assuming
U is smaller; choosing the smaller shore later yields the requested min/max. -/
theorem c8free_dense_edges_fourth (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) (hfree : (cycleGraph 8).Free G)
    (hlarge : 256 * (U.card + W.card) < G.edgeFinset.card) :
    G.edgeFinset.card ^ 4 ≤ 256 ^ 4 * U.card ^ 3 * W.card ^ 2 := by
  obtain ⟨H, a, b, r, hHG, ha, hb, hU, hW, hrU, hr, heA, heB⟩ :=
    exists_dense_shore_core G U W hparts hlarge
  have hHparts : H.IsBipartiteWith U W :=
    ⟨hparts.disjoint, fun _ _ h => hparts.mem_of_adj (hHG h)⟩
  have hfreeH : (cycleGraph 8).Free H := fun h => hfree (h.mono_right hHG)
  have hshore := c8_core_shore_lower_bound H U W hHparts ha hb hU hW r hrU hr hfreeH
  calc
    G.edgeFinset.card ^ 4 = G.edgeFinset.card ^ 2 * G.edgeFinset.card ^ 2 := by ring
    _ ≤ (256 * a * U.card) ^ 2 * (256 * b * W.card) ^ 2 :=
      Nat.mul_le_mul (pow_le_pow_left' heA 2) (pow_le_pow_left' heB 2)
    _ = (256 ^ 4 * U.card ^ 2 * W.card ^ 2) * (a ^ 2 * b ^ 2) := by ring
    _ ≤ (256 ^ 4 * U.card ^ 2 * W.card ^ 2) * U.card := Nat.mul_le_mul_left _ hshore
    _ = 256 ^ 4 * U.card ^ 3 * W.card ^ 2 := by ring

end
end UnbalancedCycle
