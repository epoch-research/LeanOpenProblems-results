import Submission.CKAnchorPalette
import Submission.CKThin
import Submission.CKLightFootprint

/-! ## Packing complete anchored paths from a clean family -/

namespace Erdos571.CK
open Fintype Function Finset
open scoped Classical

variable {l L : ℕ} {V : Type*} [Fintype V]

theorem light_pack (S : Finset (Port.Word l V)) (hS : S.Nonempty)
    (hinj : ∀ w ∈ S, Injective w)
    (hwin : ∀ j, 0 < j → j ≤ l+1 → ∀ x y : V, (between (windows S j) x y).card ≤ L) :
    ∃ x y : V, ∃ φ : V → Fin (l+4), ∃ Q : Finset (Port.Word l V),
      Q ⊆ S ∧ x ≠ y ∧ (∀ w ∈ Q, w 0 = x ∧ w (Fin.last (l+3)) = y ∧ ∀ i, φ (w i) = i) ∧
      Set.InjOn Port.pair (Q : Set (Port.Word l V)) ∧
      (Q : Set (Port.Word l V)).PairwiseDisjoint Port.foot ∧
      ∃ p : ℕ, S.card ≤ card V ^ 2 * (l+4)^(l+4) * p ∧ p ≤ thinLoss l L * Q.card := by
  classical
  obtain ⟨x, y, φ, P, hPS, _, hxy, hP, hSP⟩ := extract_anchor_palette S hS hinj
  have hanchor (w) (hw : w ∈ P) := And.intro (hP w hw).1 (hP w hw).2.1
  obtain ⟨hpair,hfoot⟩ := Footprint.fixed_fibers hPS hanchor hwin
  obtain ⟨Q,hQP,he,hd,hPQ⟩ := thin_ports P hpair hfoot
  exact ⟨x, y, φ, Q, hQP.trans hPS, hxy, fun w hw => hP w (hQP hw), he, hd, P.card, hSP, hPQ⟩

end Erdos571.CK
