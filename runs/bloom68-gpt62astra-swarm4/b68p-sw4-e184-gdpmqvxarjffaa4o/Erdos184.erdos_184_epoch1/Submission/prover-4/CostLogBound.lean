import Submission.BipBound
import Submission.CostBasic
import Submission.CostBridge

/-! # A logarithmic cycle-or-edge partition bound

Give each vertex a binary label. Process its coordinates in order, removing exactly the
remaining edges on which the next bit differs. Each removed graph is bipartite and costs
at most twice the number of vertices; no edge survives every bit of a proper labeling.
-/

namespace EG184

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- A proper labeling by `k` bits costs at most `2n` per bit. Each edge is assigned to
its first differing coordinate, so the bipartite graphs being charged are edge-disjoint. -/
theorem cost_le_of_separating_bits {k : ℕ} (G : SimpleGraph V) (c : V → Fin k → Bool)
    (sep : ∀ {x y}, G.Adj x y → c x ≠ c y) : cost G ≤ 2 * Fintype.card V * k := by
  classical
  induction k generalizing G with
  | zero =>
    have h : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun _ _ hxy =>
      sep hxy (funext (fun i => Fin.elim0 i))
    simp [h]
  | succ k ih =>
    let H := G ⊓ (⊤ : SimpleGraph Bool).comap (fun v => c v 0)
    have hbip : ∃ b : V → Bool, ∀ {x y}, H.Adj x y → b x ≠ b y :=
      ⟨fun v => c v 0, fun h => h.2⟩
    obtain ⟨D, hD, hcard⟩ := (exists_parts_card_le_iff H _).mpr (exists_bip_decomposition H hbip)
    have hH : cost H ≤ 2 * Fintype.card V := (cost_le hD).trans hcard
    have hrest : cost (G \ H) ≤ 2 * Fintype.card V * k := by
      apply ih (G \ H) (fun v i => c v i.succ)
      intro x y hxy heq
      apply sep hxy.1
      apply funext
      refine Fin.cases ?_ (fun i => congrFun heq i)
      exact not_ne_iff.mp (fun h => hxy.2 ⟨hxy.1, h⟩)
    simpa only [Nat.mul_succ, Nat.add_comm] using
      (cost_le_add_cost_sdiff (G := G) (H := H) inf_le_left).trans (Nat.add_le_add hH hrest)

/-- A label space of `2^k` vertices suffices for the bit-split bound. -/
theorem cost_le_of_card_le_two_pow (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k) :
    cost G ≤ 2 * Fintype.card V * k := by
  classical
  obtain ⟨c : V ↪ (Fin k → Bool)⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin k → Bool)
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hk)
  exact cost_le_of_separating_bits G c (fun h => c.injective.ne h.ne)

/-- Every graph on `n` vertices has cycle-or-edge partition cost at most
`2 * n * (Nat.log2 n + 1)`, including when the vertex type is empty. -/
theorem cost_le_log_bound (G : SimpleGraph V) :
    cost G ≤ 2 * Fintype.card V * (Nat.log2 (Fintype.card V) + 1) :=
  cost_le_of_card_le_two_pow G Nat.lt_log2_self.le

end EG184
