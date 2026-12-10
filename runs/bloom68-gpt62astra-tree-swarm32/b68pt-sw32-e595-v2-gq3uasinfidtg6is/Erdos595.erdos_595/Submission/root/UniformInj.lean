import FormalConjecturesUtil

/-! An elementary arbitrarily large pigeonhole principle for uniform markers. -/
namespace Erdos595.Sizes
universe u

theorem uniform_injection (X Y : Type u) :
    ∃ K : Type u, ∀ f : K → Y, ∃ e : X ↪ K, ∀ i j, f (e i) = f (e j) := by
  classical
  let K := Set (X × Y)
  refine ⟨K, fun f => ?_⟩
  by_contra hn
  have hf (y : Y) : Nonempty ({k : K // f k = y} ↪ X) := by
    apply (Function.Embedding.total X {k : K // f k = y}).resolve_left
    rintro ⟨e⟩
    exact hn ⟨e.trans (Function.Embedding.subtype _), fun i j => (e i).2.trans (e j).2.symm⟩
  let e y := Classical.choice (hf y)
  let g : K → X × Y := fun k => ⟨e (f k) ⟨k, rfl⟩, f k⟩
  apply Function.cantor_injective g
  intro k l h
  have hkl : f k = f l := congrArg Prod.snd h
  have h1 : e (f k) ⟨k, rfl⟩ = e (f l) ⟨l, rfl⟩ := congrArg Prod.fst h
  have tr (a b : Y) (ha : f l = a) (hab : a = b) :
      e a ⟨l, ha⟩ = e b ⟨l, ha.trans hab⟩ := by subst b; rfl
  have hs := tr _ _ hkl.symm hkl
  exact congrArg Subtype.val ((e (f k)).injective (h1.trans hs.symm))
end Erdos595.Sizes
