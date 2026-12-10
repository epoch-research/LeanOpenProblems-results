import Submission.SepChunk
import Submission.SepIter
import Submission.SepCost
import Submission.SparseBudget

/-! # Sparse case of the induction on graph order -/

namespace EG184

universe u

open Classical in
/-- Peel long cycles, then apply the induction hypothesis on a cover of the
remaining edges by bags of strictly smaller order. -/
theorem sparse_case {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : ℝ) (hC : 1 ≤ C) (hn : orderScale (Fintype.card V) ^ 8 ≤ Fintype.card V)
    (hm : G.edgeFinset.card * orderScale (Fintype.card V) ^ 8 ≤ (Fintype.card V) ^ 2)
    (ih : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (cost H : ℝ) ≤ C * Fintype.card W * orderPhi (Fintype.card W)) :
    (cost G : ℝ) ≤ C * Fintype.card V * orderPhi (Fintype.card V) := by
  let n := Fintype.card V
  let L := n / orderScale n ^ 4
  let r := n / 8
  have hn8 : 8 ≤ n := calc
    8 ≤ 1024 := by decide
    _ ≤ orderScale n := Nat.le_add_right ..
    _ ≤ orderScale n ^ 8 := Nat.le_pow (by decide)
    _ ≤ n := hn
  have hr : 0 < r := Nat.div_pos hn8 (by decide)
  obtain ⟨H, hHG, hshort, hpeel⟩ := Sep.peel_long G L
  obtain ⟨B, hsize, hsum, hcover⟩ :=
    Sep.exists_bag_cover H (Sep.chunk_of_short H L hshort) Finset.univ r hr
  let f (a : ℕ) : ℝ := C * a * orderPhi a
  have hcostH : (cost H : ℝ) ≤ (B.map fun b => f b.card).sum := by
    apply Sep.bag_cost_le H B f
    · exact fun x y => hcover x (Finset.mem_univ x) y (Finset.mem_univ y)
    · intro b hb J
      have hlt : b.card < n := lt_of_le_of_lt (hsize b hb).2 (bag_lt_order n hn)
      have hord : Fintype.card (↥b) < Fintype.card V := by simpa only [Fintype.card_coe] using hlt
      simpa only [Fintype.card_coe, f] using ih J hord
  have hq : cost (G \ H) * (L + 1) ≤ G.edgeFinset.card := (Nat.le_add_right ..).trans hpeel
  have hb : ∀ a ∈ B.map Finset.card, a ≤ 2 * r + L + 2 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (hsize b hb).2
  have hs : (B.map Finset.card).sum ≤ n + (L + 2) * (n / r) := by
    simpa only [Finset.card_univ] using hsum
  have hbudget := sparse_budget n G.edgeFinset.card C hC hn hm (cost (G \ H)) hq
    (B.map Finset.card) hb hs
  calc
    (cost G : ℝ) ≤ (cost H : ℝ) + cost (G \ H) := by exact_mod_cast Sep.cost_split hHG
    _ = (cost (G \ H) : ℝ) + cost H := add_comm ..
    _ ≤ (cost (G \ H) : ℝ) + (B.map fun b => f b.card).sum := add_le_add le_rfl hcostH
    _ ≤ _ := by simpa only [List.map_map, Function.comp_def, f] using hbudget

end EG184
