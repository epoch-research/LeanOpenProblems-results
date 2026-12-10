import Submission.E713.PLBCharts
import Submission.E713.PLBUndo

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Near affine labels from three-letter reversal -/
namespace Erdos713Partial.Prism

/-- Almost-everywhere reversal on a covered table yields an injective
labeling on almost all vertices by a finite abelian group of asymptotically
the host order. Almost every table entry obeys the affine triple law. -/
theorem labels_of_reverses (hs : Hosts) (h : Covered hs) (hr : Reverses h) : Nonempty (Labels h) := by
  obtain ⟨b,c,ratio,kept,law⟩ := PLB.choose_charts h hr
  obtain ⟨g,affine⟩ := PLB.undo_isotope h b c law
  refine ⟨{ K := fun i ↦ (c i).K, groupK := fun i ↦ (c i).grp, finiteK := fun i ↦ (c i).fin,
            cardRatio := ratio, keep := fun i ↦ (c i).keep, f := fun i ↦ (c i).f,
            g := g, inj := fun i ↦ (c i).inj, almost := ?_ }⟩
  have x := kept.prod_fst (Y := PLB.V hs)
  have y := kept.prod_snd (Y := PLB.V hs)
  have z := y.comp_rows fun i a ↦ (h.t i).tr a
  exact h.cover.and (x.and (y.and (z.and affine)))

end Erdos713Partial.Prism
