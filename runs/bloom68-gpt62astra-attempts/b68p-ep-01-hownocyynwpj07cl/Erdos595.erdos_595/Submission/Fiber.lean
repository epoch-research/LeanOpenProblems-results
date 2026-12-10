import FormalConjecturesUtil

/-! # A large fiber obtained by Cantor's diagonal argument -/

namespace E595

universe u

/-- Some fiber of a coloring of the powerset of `C × P` contains a copy of `P`. -/
theorem large_fiber (C P : Type u) [Nonempty C] [Nonempty P] (f : Set (C × P) → C) :
    ∃ a : P ↪ Set (C × P), ∀ p q, f (a p) = f (a q) := by
  classical
  let F (c : C) := {s : Set (C × P) // f s = c}
  by_cases h : ∃ c, Nonempty (P ↪ F c)
  · obtain ⟨c, ⟨e⟩⟩ := h
    exact ⟨e.trans (Function.Embedding.subtype _), fun p q =>
      (e p).property.trans (e q).property.symm⟩
  · have small (c : C) : Nonempty (F c ↪ P) :=
      (Function.Embedding.total (F c) P).resolve_right fun hc => h ⟨c, hc⟩
    let e : (Σ c, F c) ↪ Σ _ : C, P :=
      (Function.Embedding.refl C).sigmaMap (fun c => (small c).some)
    let bad := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
      (e.trans (Equiv.sigmaEquivProd C P).toEmbedding)
    exact (Function.cantor_injective bad bad.injective).elim

end E595
