import FormalConjecturesUtil

/-! Prefix-local well-founded choice. -/

namespace Erdos595.Static

theorem exists_stages.{u} {A V : Type u} [LinearOrder A] [WellFoundedLT A] [Nonempty V]
    (G : (A → V) → A → Prop)
    (locality : ∀ f g a, (∀ b, b ≤ a → f b = g b) → (G f a ↔ G g a))
    (step : ∀ f a, ∃ v : V, G (Function.update f a v) a) :
    ∃ f, ∀ a, G f a := by
  classical
  let ext (a : A) (prev : ∀ b, b < a → V) (b : A) : V :=
    if h : b < a then prev b h else Classical.choice ‹Nonempty V›
  let pick (a : A) (prev : ∀ b, b < a → V) := Classical.choose (step (ext a prev) a)
  let f := wellFounded_lt.fix (C := fun _ : A ↦ V) pick
  have eq (a : A) : f a = pick a (fun b _ ↦ f b) := WellFounded.fix_eq _ _ _
  refine ⟨f, fun a ↦ ?_⟩
  let e := ext a (fun b _ ↦ f b)
  have he := Classical.choose_spec (step e a)
  apply (locality _ _ a ?_).mp he
  intro b hb
  rcases hb.lt_or_eq with hl | rfl
  · simp [Function.update_of_ne hl.ne, e, ext, hl]
  · simpa only [Function.update_self] using (eq b).symm

end Erdos595.Static
