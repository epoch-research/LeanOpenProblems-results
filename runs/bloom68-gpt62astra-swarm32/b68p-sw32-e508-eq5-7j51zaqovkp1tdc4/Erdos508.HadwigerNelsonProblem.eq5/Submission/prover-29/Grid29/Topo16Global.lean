import Submission.Grid29.Topo16Mesh
import Submission.Grid29.Topo16Cuts
import Submission.Grid29.Topo16Charge

/-! # A bounded planar chart forces a cycle of nontrivial edge components. -/
namespace Topo16
open Set

/-- Real edge supports, rather than all overlapping pairs of vertex supports, carry
macroscopic arms.  The only possible sites of nonzero discrete curl must be isolated
from the outer rim and finite on this window.  There is no bound on the number of
components of a colour in the original plane; `F` is any finite chart of small pieces. -/
theorem global {V : Type*} [Fintype V] {R : ℝ} (hR : 3 < R)
    (F : V → Set ℂ) (hF : ∀ v, IsClosed (F v)) (hcov : ∀ x ∈ sq R, ∃ v, x ∈ F v)
    (hd : ∀ v, ∀ x ∈ F v, ∀ y ∈ F v, dist x y < 2) (G : ℂ → SimpleGraph V)
    (he : ∀ v w, IsClosed {x | (G x).Adj v w})
    (hends : ∀ x ∈ sq R, ∀ v w, (G x).Adj v w → x ∈ F v ∧ x ∈ F w)
    (hr : ∀ x ∈ sq R, ∀ v w, x ∈ F v → x ∈ F w → (G x).Reachable v w)
    (hfin : (sq R ∩ {x | ¬ (G x).IsAcyclic}).Finite)
    (hinside : sq R ∩ {x | ¬ (G x).IsAcyclic} ⊆ sqo R) :
    ∃ p ∈ sq R, ¬ (armLink (sq R) G p).IsAcyclic := by
  obtain ⟨I, _, p, δ, W, M, hδ, hp, hWM, hsep, hm, hc, hreg⟩ :=
    exists_masks R G he hfin hinside
  obtain ⟨mesh⟩ := exists_mesh hR hδ F hF hcov hd G hends hr
  apply charge mesh p W M hp hWM hsep hm hc
  intro x hx hoff
  obtain ⟨y, hy, hGy, hle⟩ := hreg x hx hoff
  exact ⟨y, hy, hGy, fun z _ hz => hle z hz⟩

end Topo16

#print axioms Topo16.global
