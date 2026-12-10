import Submission.Rigidity713.ChartDefs

/-! # Basic graph properties of the split-Fano obstruction and linearity -/

open SimpleGraph Finset
open scoped Classical

namespace Rigidity713

private def bColor : BNode → Fin 2
  | .a | .b | .c | .p | .q | .r | .s => 0
  | _ => 1

theorem B_isBipartite : B.IsBipartite := by
  refine ⟨⟨bColor, ?_⟩⟩
  intro u v h
  cases u <;> cases v <;> simp [B, BNode.flag] at h <;> decide

theorem two_le_B_edgeFinset_card : 2 ≤ B.edgeFinset.card := by
  have h : ({.a, .b} : Finset BNode) ⊆ B.neighborFinset .o := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl <;> exact Or.inr trivial
  simpa using (card_le_card h).trans (B.degree_le_card_edgeFinset .o)

/-- A failure of uniqueness of a common neighbor is precisely a (not
necessarily induced) copy of `K₂,₂`, the four-cycle. -/
theorem linear_iff_C4free {V : Type*} (G : SimpleGraph V) :
    Linear G ↔ (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := by
  constructor
  · rintro hl ⟨f⟩
    apply f.injective.ne (show (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1 by decide)
    apply hl (u := f (.inl 0)) (v := f (.inl 1))
    · exact f.injective.ne (by decide)
    all_goals exact f.toHom.map_adj (by simp)
  · intro hf u v l k huv hul hvl huk hvk
    by_contra hlk
    apply hf
    refine completeBipartiteGraph_isContained_iff.mpr
      ⟨{u, v}, {l, k}, by simp [huv], by simp [hlk], ?_⟩
    intro x hx y hy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private def cycle4Iso : completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  __ := finSumFinEquiv.trans (Equiv.swap 1 2)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [completeBipartiteGraph] <;> decide

/-- The same criterion with the standard cyclic labeling of `C₄`. -/
theorem linear_iff_cycleGraph_four_free {V : Type*} (G : SimpleGraph V) :
    Linear G ↔ (cycleGraph 4).Free G :=
  (linear_iff_C4free G).trans (free_congr_left cycle4Iso)

end Rigidity713
