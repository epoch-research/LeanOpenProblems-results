import Submission.MixedEmbedding
import Submission.StaticCost15

/-! Finite-height capture. -/

noncomputable section
set_option linter.style.openClassical false
open Filter Finset
open scoped Classical
namespace Erdos104.HeightPurify15
open MixedFromRedraw

theorem sparse_of_redraw {ι S : Type*} [Field S] (law : PinnedRedrawBound)
    (u : Ultrafilter ι) (φ : S →+* Germ (u : Filter ι) ℝ) (F : Subfield S) : Sparse F := by
  intro ε hε
  obtain ⟨m,hm⟩ := MixedEmbedding.of_redraw law hε
  refine ⟨m,fun n hn {v h} w x q hv hx hq hw hb hall => ?_⟩
  let d : Drawing S v h := Sum.elim x q
  let f := fun z : Fin v => (d (.inl z)).1 ∈ F ∧ (d (.inl z)).2 ∈ F
  have ha (e : Fin h) : FieldSpread.Mixed f (w e) := hall e
  have eq : (univ.filter fun e => FieldSpread.Mixed f (w e)) = univ := filter_eq_self.mpr (fun e _ => ha e)
  have cost := hm n hn u φ F w d hv ⟨hx,hq,hw,hb⟩
  change (univ.filter fun e => FieldSpread.Mixed f (w e)).card ≤ _ at cost
  simpa only [eq,card_univ,Fintype.card_fin] using cost

end Erdos104.HeightPurify15
