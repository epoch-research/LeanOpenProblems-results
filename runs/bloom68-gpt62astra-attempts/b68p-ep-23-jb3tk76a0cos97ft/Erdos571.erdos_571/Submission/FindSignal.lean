import Submission.FindSignalObstruction
import Submission.FindSignalPath

/-! # Finding a path or saturated tile signal

`findSignal` gives one positive density denominator before the avoidance
budget is specified. Only the largeness threshold, not this denominator,
pays for the pinning budget. All power comparisons are over the naturals.
-/
namespace E571
open Filter Finset SimpleGraph Chain Abundance

namespace FindSignal

/-- A fixed denominator for the word, independent even of its orientation. -/
noncomputable def scale (W : Word) (K : ℕ) := densityScale K W.measure (positions W).card

lemma scale_pos (W : Word) (K : ℕ) : 0 < scale W K := densityScale_pos ..

/-- The weak exponent inequality is enough: the arbitrarily large coefficient
in `eventually_big` supplies strict slack even when `B*q = P*e`. -/
lemma eventually_scale {P B K e q : ℕ} (he : 0 < e) (slack : B*q ≤ P*e) (C : ℕ) :
    ∀ᶠ w : World K in World.large P B K, C * w.n^q < w.d^e := by
  filter_upwards [World.eventually_big P B K (C^B)] with w hw
  apply lt_of_pow_lt_pow_left' B
  calc
    (C * w.n^q)^B = C^B * w.n^(B*q) := by rw [mul_pow, ← pow_mul, Nat.mul_comm q B]
    _ ≤ (C^B)^e * (w.n^P)^e := Nat.mul_le_mul (Nat.le_self_pow he.ne' _)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right w.hn slack)
    _ = (C^B * w.n^P)^e := (mul_pow ..).symm
    _ < (w.d^B)^e := Nat.pow_lt_pow_left hw he.ne'
    _ = (w.d^e)^B := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Apply finite abundance with the native list, then read the dense
position in its native coordinates. -/
theorem eventually_signal {P B : ℕ} {W : Word} (el : W.Eligible P B) (b : Bool) (K M : ℕ) :
    ∀ᶠ w : World K in World.large P B K,
      (∃ j, 2 ≤ j ∧ j ≤ W.k ∧ PathSignal w.H w.d j M (scale W K)) ∨
      (∃ l h, W.Valid l h ∧ TileSignal W b l h w.H w.d M (scale W K)) := by
  classical
  let C := 2 * greedyCost K W.measure * pinBudget W.roots (M+1)
  have he : 0 < W.measure := by have := W.nonempty; unfold Word.measure Chain.edges; omega
  filter_upwards [World.eventually_degree P B K (2*W.measure+1),
    eventually_scale (K := K) he (el.slack _ _ W.valid_full) C] with w hd hC
  have slack : 2 * greedyCost K W.graph.edgeFinset.card * (pinBudget W.roots (M+1) * w.n^W.roots.card) <
      w.n * w.d^W.graph.edgeFinset.card := by
    rw [W.edge_count, W.root_count, pow_succ]
    calc
      _ = w.n * (C * w.n^W.longCount) := by dsimp [C]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hC w.hn
  let col (v : W.Vertex) := side W.k b v.val
  have proper : Proper W.graph col := fun {_ _} ha => Piece.side_adj b ha
  obtain ⟨p,hp,dense⟩ := exists_dense_ample W.isTree proper w.reg (by omega) (obstructs W)
    (Nat.succ_pos M) (by rw [W.edge_count]; omega) slack
  rw [W.edge_count] at dense
  change w.n * w.d^p.edges < scale W K * (p.observations w.H col (M+1)).card at dense
  rcases mem_positions.mp hp with ⟨j,hj,hk,g,rfl⟩ | ⟨l,h,ok,rfl⟩
  · rw [path_edges] at dense
    exact Or.inl ⟨j,hj,hk,pathSignal_of_ampleCopies dense.le⟩
  · have tile : TileSignal W b l h w.H w.d (M+1) (scale W K) := dense.le
    exact Or.inr ⟨l,h,ok,tile.weaken (Nat.le_succ M)⟩

end FindSignal

/-- Every eligible word in either absolute orientation has, on all sufficiently
large worlds, a dense path or saturated interval at each prescribed budget.
The full interval is allowed. -/
theorem findSignal {P B : ℕ} {W : Word} (el : W.Eligible P B) (b : Bool) (K : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∀ᶠ w : World K in World.large P B K,
      (∃ j, 2 ≤ j ∧ j ≤ W.k ∧ PathSignal w.H w.d j M L) ∨
      (∃ l h, W.Valid l h ∧ TileSignal W b l h w.H w.d M L) :=
  ⟨FindSignal.scale W K, FindSignal.scale_pos W K, FindSignal.eventually_signal el b K⟩

end E571
