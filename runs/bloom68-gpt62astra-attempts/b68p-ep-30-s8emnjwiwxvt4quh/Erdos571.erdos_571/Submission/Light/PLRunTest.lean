import Submission.Light.PLRoute
import Submission.Light.PLPathTest

namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T U : Page} {P : Pin T} (L : Run P)

include L in
theorem Run.plan (h : T.lo<T.hi) (D : Tail T U) (len : D.l=T.k ∨ D.l=T.k+1) (K t : ℕ) :
    ∃ W : Foot T P, W.f+1≤W.dom.card ∧ TestPlan (h := h) D K t W := by
  have hl := L.long; have hs := L.size
  by_cases two : L.j=2
  · exact (L.tri two).test P (by omega) h D K t
  let O := L.ordered h (by omega)
  have pin : O.Pinned := by
    intro x; change x.val∈{L.pos 0,L.pos L.j} ↔ x∈{O.ord 0,O.ord (Fin.last L.j)}
    simp only [mem_insert,mem_singleton,Subtype.ext_iff]; rfl
  exact ⟨L.foot h,L.domSize.ge,O.test (by omega) pin D len K t⟩

end
end PP.PL
