import Submission.Trident.TriForward
import Submission.Trident.TriConverse

/-!
# The trident cap certificate, at k = 25

`tri_cap_forward` extracts an ordinary F₂ configuration from a copy in a
25-lift with base codegrees ≤ 1. `tri_cap_converse` extends an ordinary F₂
with large point neighborhoods, with no codegree assumption. This entry
point also checks the inventory independently by counting the flags on lines.
-/

namespace Trident
set_option maxRecDepth 4096
open SimpleGraph Finset

theorem tri_card_low : Fintype.card tri.Low = 2443 := by
  simp only [Fan.Low, Fintype.card_sigma, Fintype.card_fin]
  decide +kernel

theorem tri_card_line : Fintype.card tri.Line = 2470 := by
  change Fintype.card (Fin 27 ⊕ tri.Low) = _
  rw [Fintype.card_sum,Fintype.card_fin,tri_card_low]

theorem tri_card_vertex : Fintype.card tri.Vertex = 2561 := by
  change Fintype.card ((Fin 29 ⊕ Fin 62) ⊕ tri.Line) = _
  rw [Fintype.card_sum,tri_card_line,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

section Inventory

variable {r b n : ℕ} (T : Fan r b n)

private def ends : T.Line → Finset T.Point
  | .inl z => {.inl (T.owner z), .inr (T.leaf (z,0)), .inr (T.leaf (z,1))}
  | .inr c => {.inl c.1, .inr c.2.1}

private theorem mem_ends (p : T.Point) (l : T.Line) : p ∈ ends T l ↔ T.Inc p l := by
  cases l <;> cases p <;> simp [ends, Fan.Inc]

private def flagEdge : (Σ _ : T.Line, T.Point) ↪ Sym2 T.Vertex where
  toFun := fun ⟨l,p⟩ => s(.inl p, .inr l)
  inj' := by
    rintro ⟨j,p⟩ ⟨k,q⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hp,hj⟩|⟨hp,_⟩
    · cases Sum.inl.inj hp; cases Sum.inr.inj hj; rfl
    · cases hp

private theorem mk_flag (p : T.Point) (l : T.Line) (h : T.Inc p l) :
    s(.inl p, .inr l) ∈ (univ.sigma (ends T)).map (flagEdge T) :=
  mem_map.mpr ⟨⟨l,p⟩, mem_sigma.mpr ⟨mem_univ _,(mem_ends T p l).mpr h⟩,rfl⟩

open Classical in
private theorem edge_inventory : T.graph.edgeFinset = (univ.sigma (ends T)).map (flagEdge T) := by
  ext e
  constructor
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have ha := T.graph.mem_edgeSet.mp (mem_edgeFinset.mp h)
      rcases x with p|l <;> rcases y with q|j
      · exact False.elim ha
      · exact mk_flag T p j ha
      · rw [Sym2.eq_swap]; exact mk_flag T q l ha
      · exact False.elim ha
  · intro h
    obtain ⟨⟨j,p⟩, hm, rfl⟩ := mem_map.mp h
    exact mem_edgeFinset.mpr (T.graph.mem_edgeSet.mpr ((mem_ends T p j).mp (mem_sigma.mp hm).2))

open Classical in
private theorem edge_count : T.graph.edgeFinset.card = n * 3 + Fintype.card T.Low * 2 := by
  have high (z : Fin n) : (ends T (.inl z)).card = 3 := by
    have hn : T.leaf (z,0) ≠ T.leaf (z,1) := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj (T.leaf.injective h)).2
    simp [ends,hn]
  have low (c : T.Low) : (ends T (.inr c)).card = 2 := by simp [ends]
  rw [edge_inventory,card_map,card_sigma,Fintype.sum_sum_type]
  simp only [high,low,Finset.sum_const,card_univ, Fintype.card_fin,nsmul_eq_mul]
  simp

end Inventory

open Classical in
theorem tri_card_edges : tri.graph.edgeFinset.card = 4967 := by
  rw [edge_count,tri_card_low]

end Trident
