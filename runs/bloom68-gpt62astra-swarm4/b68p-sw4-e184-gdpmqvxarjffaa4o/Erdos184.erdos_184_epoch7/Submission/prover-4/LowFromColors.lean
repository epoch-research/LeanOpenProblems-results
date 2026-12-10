import Submission.LowPacking
import Submission.CoreColor

/-! # Low-edge packing from a sampled core certificate -/

namespace Erdos184.Core.Setup

open Finset EG EG.Low

/-- Pack all edges from `S` to `s.low` using the sample's star reservoir `Z`.
Every other edge spent by the packing joins `Z` to `S ∪ Z`. -/
theorem exists_low_packing {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F S Z : Finset V} {r : ℕ} {E : I → Finset (V × V)} {R : Bool → Finset V}
    (s : Setup G F r) (c : s.SampledCores E S Z R)
    (hmin : r ^ 1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r ^ 1001) (hr : 64 ≤ r) :
    ∃ P : Finset (Finset (Sym2 V)), IsPacking G P ∧ P.card ≤ 15 * Fintype.card V ∧
      lowEdges G S s.low ⊆ packed P ∧
      ∀ e ∈ packed P, e ∈ lowEdges G S s.low ∨ ∃ x ∈ Z, ∃ y ∈ S ∪ Z, e = s(x, y) := by
  classical
  have hcore (x : V) (hx : x ∈ S) := s.eligible_core (c.selected_subset hx)
  have hparts : S.image s.label ⊆ s.parts := by
    intro Q hQ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
    exact (hcore x hx).2
  apply exists_packing_low G S s.low Z s.label (s.eligible_disjoint_low.mono_left c.selected_subset)
    c.sel_star c.star.disjoint_low.symm hr hmin hmax ((card_le_card hparts).trans s.parts_card)
  · intro y hy
    rw [← degreeIn_eq_card_filter]
    exact (degreeIn_mono G c.selected_subset y).trans (s.degree_eligible hy)
  · intro x hx
    rw [← degreeIn_eq_card_filter]
    exact s.degree_low (c.selected_subset hx)
  · apply available_of_sampled_expanders G S Z s.label id hr hmax c.sel_star
    · exact fun x hx ↦ c.star.core _ (hcore x hx).2 x (hcore x hx).1
    · exact fun x hx ↦ s.expands _ (hcore x hx).2
    · exact fun x hx a ha z _ hz ↦ c.star.prior _ (hcore x hx).2 a (mem_inter.mp ha).1 z hz

end Erdos184.Core.Setup
