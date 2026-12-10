import Submission.ProjectionLayout
import Submission.RawWords

/-! # The exact realizable family of words on the radix grid -/

namespace Erdos138.ProjectionLayout
open Finset

/-- Only words that arise from actual, positive-gap progressions in the grid. -/
noncomputable def actualWords (p D k : ℕ) : Finset (Fin k → ZMod p) :=
  univ.image (lab p D k)

theorem mem_actualWords {p D k : ℕ} (a : ActualAP (p^D) k) : lab p D k a ∈ actualWords p D k :=
  mem_image_of_mem _ (mem_univ a)

theorem actualWords_subset {p D k : ℕ} {F : Finset (Fin k → ZMod p)}
    (hF : ∀ a d : ℕ, GridHash.word p D k a d ∈ F) : actualWords p D k ⊆ F := by
  intro f hf
  obtain ⟨a,_,rfl⟩ := mem_image.mp hf
  exact hF a.start a.gap

/-- Restrict the full-word cover to the actual interval; in particular this counts
both injective and collided words with their labels, order and translations intact. -/
theorem actualWords_card_le {p : ℕ} (hp : 0 < p) (D k : ℕ) :
    (actualWords p D k).card ≤ p^2*(k*(k+1)+1)^(3*D) := by
  obtain ⟨F,hcard,hmem⟩ := RawWords.exists_family hp D k
  exact (card_le_card (actualWords_subset hmem)).trans hcard

/-- A single baseline on the very same explicit family that can be supplied to
prime assignment. The bound and balance are inherited from `RawWords.pure_base`. -/
theorem actualWords_pure_base {b C n p : ℕ} (sc : PureRadix.Scales b C n p) :
    (actualWords p (n^6) (n^13)).card ≤ PureRadix.wordCap p (n^6) (n^13) ∧
      ∃ base : ZMod p → Bool, ∀ f ∈ actualWords p (n^6) (n^13), RawWords.Balanced f base (n^5:ℕ) := by
  obtain ⟨F,base,hcard,hmem,hbal⟩ := RawWords.pure_base sc
  have hs := actualWords_subset hmem
  exact ⟨(card_le_card hs).trans hcard,base,fun f hf => hbal f (hs hf)⟩

end Erdos138.ProjectionLayout
