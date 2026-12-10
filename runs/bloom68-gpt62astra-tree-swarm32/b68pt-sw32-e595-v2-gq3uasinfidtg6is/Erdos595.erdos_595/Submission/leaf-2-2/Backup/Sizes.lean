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

namespace Erdos595.Sizes
universe u v

/-- Align full color profiles after a master timeslice is frozen. -/
theorem uniform_align (I F : Type u) :
    ∃ K : Type u, ∀ (M : Type v) (q : M → (I ↪ K)) (S : Set M) (profile : M → F),
      ∃ f : I ↪ K, ∀ m ∈ S, q m = f → ∀ i j : I,
        ∃ m' ∈ S, profile m' = profile m ∧ q m' i = q m j := by
  classical
  obtain ⟨K, hK⟩ := uniform_injection I (Set (F × I))
  refine ⟨K, fun M q S profile => ?_⟩
  let sig (k : K) : Set (F × I) := {p | ∃ m ∈ S, profile m = p.1 ∧ q m p.2 = k}
  obtain ⟨f, hf⟩ := hK sig
  refine ⟨f, ?_⟩
  intro m hm hq i j
  have hi : (profile m, i) ∈ sig (f i) := ⟨m, hm, rfl, by rw [hq]⟩
  rw [hf i j] at hi
  obtain ⟨m', hm', hp, he⟩ := hi
  exact ⟨m', hm', hp, he.trans (by rw [hq])⟩
end Erdos595.Sizes
