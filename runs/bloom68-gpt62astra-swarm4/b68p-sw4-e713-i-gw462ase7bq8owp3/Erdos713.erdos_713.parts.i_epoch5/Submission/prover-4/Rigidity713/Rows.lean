import Submission.Rigidity713.RowsRectangle

/-! # Near-Latin data from a linear, split-Fano-free chart -/

open SimpleGraph
open scoped Classical

namespace Rigidity713

/-- Label the three pencils as columns, rows and symbols. The real cells are
exactly the chart points; `B`-freeness forces the rectangle law on these cells,
regardless of how the permutations were completed outside them. -/
theorem chart_nearLatin {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (D : Chart G q) (hl : Linear G) (hf : B.Free G) :
    ∃ (f : Fin q → Equiv.Perm (Fin q)) (p : Fin q → Fin q → Prop),
      NearLatin f p ∧ holes p = q^2 - D.T.card := by
  obtain ⟨f, he⟩ := D.exists_completion hl
  refine ⟨f, D.present, ⟨fun _ _ _ => D.latin_of_completion hl he, ?_⟩, D.holes_present hl⟩
  intro i j z hi hj hw ht
  let w := (f i).symm (f j z)
  let t := (f j).symm (f i z)
  change w = t
  by_contra hwt
  have hij : i ≠ j := by
    rintro rfl
    exact hwt rfl
  have hrows : f i z ≠ f j z := fun h => hij (D.latin_of_completion hl he hi hj h)
  have fw : f i w = f j z := (f i).apply_symm_apply _
  have ft : f j t = f i z := (f j).apply_symm_apply _
  have hzw : z ≠ w := fun e => hrows ((congrArg (f i) e).trans fw)
  have hzt : z ≠ t := fun e => hrows (((congrArg (f j) e).trans ft).symm)
  obtain ⟨P, hp⟩ := D.cell_of_present he hi
  obtain ⟨S, hs⟩ := D.cell_of_present he hj
  obtain ⟨Q, hq⟩ := D.cell_of_present he (show D.present i w from hw)
  obtain ⟨R, hr⟩ := D.cell_of_present he (show D.present j t from ht)
  rw [fw] at hq
  rw [ft] at hr
  exact hf ⟨D.copyOfRectangle hl hp hq hr hs hij hrows hzw hzt hwt⟩

end Rigidity713
