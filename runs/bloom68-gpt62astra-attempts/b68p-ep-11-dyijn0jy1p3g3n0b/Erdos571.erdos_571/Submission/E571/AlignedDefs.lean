import Submission.E571.FlagDefs
noncomputable section
open Function Finset SimpleGraph
open scoped Classical
namespace Erdos571.Upper

/-- Aligned rows on an induced set. Pins are ambient role labels; membership of
roles outside `S` is immaterial. -/
structure Aligned {X V : Type*} (S pin : Set X) {m : ℕ} (f : Fin m → S → V) : Prop where
  fixed : ∀ i j (x : S), x.val ∈ pin → f i x = f j x
  apart : ∀ i j, i ≠ j → ∀ x y : S, x.val ∉ pin → y.val ∉ pin → f i x ≠ f j y

namespace Aligned
variable {X V : Type*} {S pin : Set X} {m : ℕ} {f : Fin m → S → V}

theorem fresh_row (h : Aligned S pin f) (ban : Finset V) (hban : ban.card < m) :
    ∃ i, ∀ x : S, x.val ∉ pin → f i x ∉ ban := by
  classical
  by_contra! bad
  choose x hx hb using bad
  let g (i : Fin m) : ban := ⟨f i (x i), hb i⟩
  have hi : Injective g := fun i j hij => by
    by_contra hn
    exact h.apart i j hn _ _ (hx i) (hx j) (congrArg Subtype.val hij)
  have := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_fin, Fintype.card_coe] at this
  omega

theorem pin_of_eq (h : Aligned S pin f) {i j : Fin m} (hij : i ≠ j) {x : S}
    (he : f i x = f j x) : x.val ∈ pin := by
  by_contra hn; exact h.apart i j hij x x hn hn he

end Aligned
end Erdos571.Upper
