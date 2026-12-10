import Submission.Proof.CoreProduct

/-! A fixed proper TEN-coloring for EACH physical anchor separately. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Finite greedy coloring, phrased directly on a physical subset. -/
theorem finite_local_coloring (B : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (S : Finset V) (hdeg : ∀ x ∈ S, (S.filter (B.Adj x)).card < k) :
    ∃ color : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, B.Adj x y → color x ≠ color y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,by simp⟩
  | @insert x S hx ih =>
    have hS : ∀ y ∈ S, (S.filter (B.Adj y)).card < k := by
      intro y hy
      exact (card_le_card (filter_subset_filter _ (subset_insert x S))).trans_lt
        (hdeg y (mem_insert_of_mem hy))
    obtain ⟨color,hcolor⟩ := ih hS
    let used := (S.filter (B.Adj x)).image color
    have hused : used.card < (univ : Finset (Fin k)).card := by
      rw [card_univ,Fintype.card_fin]
      exact (card_image_le.trans (card_le_card (filter_subset_filter _ (subset_insert x S)))).trans_lt
        (hdeg x (mem_insert_self x S))
    obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card hused
    refine ⟨Function.update color x d,?_⟩
    intro u hu v hv huv
    rcases mem_insert.mp hu with hux | hu
    · subst u
      have hvx : v ≠ x := huv.ne.symm
      have hvS : v ∈ S := (mem_insert.mp hv).resolve_left hvx
      simp only [Function.update_self,Function.update_of_ne hvx]
      intro he
      apply hn
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hvS,huv⟩,he.symm⟩
    · rcases mem_insert.mp hv with hvx | hv
      · subst v
        have hux : u ≠ x := huv.ne
        simp only [Function.update_self,Function.update_of_ne hux]
        intro he
        apply hn
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,huv.symm⟩,he⟩
      · have hux : u ≠ x := fun h => hx (h ▸ hu)
        have hvx : v ≠ x := fun h => hx (h ▸ hv)
        simpa only [Function.update_of_ne hux,Function.update_of_ne hvx] using hcolor u hu v hv huv

/-- Different anchors are allowed different colorings; no global B-degree is used. -/
theorem exists_anchor_coloring (G B : SimpleGraph V) (h9 : LocalNine G B) :
    ∃ color : V → V → Fin 10, ∀ a x y, G.Adj a x → G.Adj a y → B.Adj x y → color a x ≠ color a y := by
  have h (a : V) : ∃ color : V → Fin 10, ∀ x ∈ G.neighborFinset a,
      ∀ y ∈ G.neighborFinset a, B.Adj x y → color x ≠ color y := by
    apply finite_local_coloring B 10 (by norm_num) (G.neighborFinset a)
    intro x hx
    have hh := h9 a x ((G.mem_neighborFinset a x).mp hx)
    omega
  choose color hc using h
  refine ⟨color,?_⟩
  intro a x y hx hy hxy
  exact hc a x ((G.mem_neighborFinset a x).mpr hx) y ((G.mem_neighborFinset a y).mpr hy) hxy

end
end SquareCore
