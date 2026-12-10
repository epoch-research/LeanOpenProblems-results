import Submission.Wire713.LayoutF
import Submission.Wire713.LiftBook
import Submission.Wire713.LiftSk
import Submission.Wire713.PatternBook

/-! # Lifting either quotient seed to the expanded pattern -/

namespace Wire713

open SimpleGraph

/-- Either seed in the quotient gives a layout. The same dense-cell skeleton
and book lifts then complete a copy in the host. Isolated quotient vertices
need not satisfy the lower bound on degree. -/
theorem X_of_K22_or_F {I V : Type*} [Fintype I] [Fintype V]
    {J : SimpleGraph I} [J.LocallyFinite] {G : SimpleGraph V} {C : I → Finset V} {r : ℕ}
    (hr : 100 ≤ r) (h : WireCell.DenseCells J G C)
    (hroom : ∀ i, 99 * s r ≤ 100 * (C i).card)
    (hmin : ∀ i, 0 < J.degree i → 10 * budget r ≤ J.degree i)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hseed : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J ∨ Mid713.F ⊑ J) : X r ⊑ G := by
  have hl : Nonempty (Layout J) := by
    rcases hseed with hk | hf
    · refine layout_of_K22 (fun i hi ↦ ?_) hk
      have hb := hmin i hi
      unfold budget at hb
      omega
    · exact layout_of_F hf
  obtain ⟨lay⟩ := hl
  obtain ⟨loc⟩ := located_of_layout hr hd hroom h hmin lay
  exact X_of_located hr hd h hroom hmin loc

end Wire713
