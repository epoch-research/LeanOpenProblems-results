import Mathlib

/-! # Large disjoint homogeneous clone families -/

namespace E595Host

universe u

private theorem roomyFiber (A D : Type u) (q : Set (A × D) → A) :
    ∃ a : A, Nonempty (D ↪ {s : Set (A × D) // q s = a}) := by
  classical
  by_contra h
  have hinj (a : A) : Nonempty ({s : Set (A × D) // q s = a} ↪ D) :=
    (Function.Embedding.total _ _).resolve_left (fun h' => h ⟨a, h'⟩)
  let g (a : A) := Classical.choice (hinj a)
  let f (s : Set (A × D)) : A × D := (q s, g (q s) ⟨s, rfl⟩)
  apply Function.cantor_injective f
  intro s t heq
  have h₁ : q s = q t := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  change g (q s) ⟨s, rfl⟩ = g (q t) ⟨t, rfl⟩ at h₂
  have aux (a : A) (e : q t = a) : g (q t) ⟨t, rfl⟩ = g a ⟨t, e⟩ := by subst a; rfl
  have h₃ := h₂.trans (aux (q s) h₁.symm)
  exact congrArg Subtype.val ((g (q s)).injective h₃)

theorem exists_clone (A K B : Type u) : ∃ R : Type u, Infinite R ∧
    (∀ p : K → R → A, ∃ f : K × B ↪ R,
      ∀ k b b', p k (f (k,b)) = p k (f (k,b'))) := by
  classical
  let R := ULift.{u} ℕ ⊕ (K × Set (A × B))
  refine ⟨R, inferInstanceAs (Infinite (ULift.{u} ℕ ⊕ (K × Set (A × B)))), ?_⟩
  intro p
  let q (k : K) (s : Set (A × B)) := p k (Sum.inr (k, s))
  choose a ha using fun k : K => roomyFiber A B (q k)
  let g (k : K) := Classical.choice (ha k)
  let f : K × B → R := fun v => Sum.inr (v.1, (g v.1 v.2).val)
  have hf : Function.Injective f := by
    rintro ⟨k,d⟩ ⟨k',d'⟩ h
    have h' : (k, (g k d).val) = (k', (g k' d').val) := Sum.inr.inj h
    have hk : k = k' := congrArg Prod.fst h'
    subst k'
    have hd := (g k).injective (Subtype.ext (congrArg Prod.snd h'))
    simp [hd]
  refine ⟨⟨f,hf⟩, ?_⟩
  intro k b b'
  exact (g k b).property.trans (g k b').property.symm

end E595Host
