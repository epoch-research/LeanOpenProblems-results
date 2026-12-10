import FormalConjecturesUtil

/-! A cardinal pigeonhole lemma for selecting injective families with a common color. -/

namespace Erdos595Twins

open Function

/-- A type large enough to contain `Copy` many points of one color in every `Color`-coloring. -/
abbrev Large (Color Copy : Type) := Set (Color × Copy × ℕ) × ℕ

instance (Color Copy : Type) : Nonempty (Large Color Copy) := ⟨(∅, 0)⟩
instance (Color Copy : Type) : Infinite (Large Color Copy) := Prod.infinite_of_right

theorem uniform (Color Copy : Type) [Nonempty Copy] (f : Large Color Copy → Color) :
    ∃ u : Copy → Large Color Copy, Function.Injective u ∧ ∀ i j, f (u i) = f (u j) := by
  classical
  let Fiber (c : Color) := {x : Large Color Copy // f x = c}
  by_cases h : ∃ c, Nonempty (Copy ↪ Fiber c)
  · obtain ⟨c, ⟨u⟩⟩ := h
    exact ⟨fun i ↦ (u i).val, Subtype.val_injective.comp u.injective,
      fun i j ↦ (u i).property.trans (u j).property.symm⟩
  · -- If no fiber contains a copy, each embeds in `Copy`. Pair the embedding with its color.
    let e (c : Color) : Fiber c ↪ Copy := Classical.choice
      ((Embedding.total Copy (Fiber c)).resolve_left (fun he ↦ h ⟨c, he⟩))
    let fibers : (Σ c, Fiber c) ↪ (Σ _ : Color, Copy) := Embedding.sigmaMap (.refl Color) e
    let E : Large Color Copy ↪ Color × Copy :=
      ((Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans fibers).trans
        (Equiv.sigmaEquivProd Color Copy).toEmbedding
    -- Even the slice at zero would now inject a powerset into its base type.
    let pack (s : Set (Color × Copy × ℕ)) : Color × Copy × ℕ := ((E (s, 0)).1, (E (s, 0)).2, 0)
    apply False.elim (cantor_injective pack ?_)
    intro s t heq
    have hp : E (s, 0) = E (t, 0) := congrArg (fun p : Color × Copy × ℕ ↦ (p.1, p.2.1)) heq
    exact congrArg Prod.fst (E.injective hp)

end Erdos595Twins
