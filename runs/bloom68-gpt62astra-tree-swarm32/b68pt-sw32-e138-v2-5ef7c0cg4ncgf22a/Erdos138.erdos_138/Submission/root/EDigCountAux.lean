import FormalConjecturesUtil

/-! A cardinality bound for profiles determined by bounded labels and finitely many carry words. -/

namespace E138

theorem profile_count_aux {α : Type*} [Finite α] {k U m Q : ℕ}
    (w : α → Fin k → Fin U) (a b : α → Fin U) (C : Finset (Fin k → ℕ))
    (c : α → Fin m → Fin k → ℕ) (A : α → ℕ)
    (hA : ∀ e, A e ≤ Q) (hc : ∀ e i, c e i ∈ C)
    (det : ∀ e e', a e = a e' → b e = b e' → c e = c e' → w e = w e') :
    ∃ S : Finset ((Fin k → Fin U) × ℕ),
      S.card ≤ (U*U*C.card^m)*(Q+1) ∧ ∀ e, (w e,A e) ∈ S := by
  classical
  letI := Fintype.ofFinite α
  let S := Finset.univ.image (fun e : α => (w e,A e))
  have hm (p : ↥S) : ∃ e : α,(w e,A e) = p.val := by
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp p.property
    exact ⟨e,he⟩
  choose rep hrep using hm
  let Code := Fin U × Fin U × (Fin m → ↥C) × Fin (Q+1)
  let f (p : ↥S) : Code :=
    (a (rep p), b (rep p), fun i => ⟨c (rep p) i, hc _ _⟩, ⟨A (rep p), by have := hA (rep p); omega⟩)
  have inj : Function.Injective f := by
    intro p q h
    have ha : a (rep p) = a (rep q) := congrArg (fun x : Code => x.1) h
    have hb : b (rep p) = b (rep q) := congrArg (fun x : Code => x.2.1) h
    have hcc : c (rep p) = c (rep q) := funext fun i => congrArg (fun x : Code => (x.2.2.1 i).val) h
    have hAA : A (rep p) = A (rep q) := congrArg (fun x : Code => x.2.2.2.val) h
    apply Subtype.ext
    rw [← hrep p, ← hrep q]
    exact Prod.ext (det _ _ ha hb hcc) hAA
  refine ⟨S, ?_, fun e => Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
  simpa [Code, Fintype.card_prod, Fintype.card_fun, Nat.mul_assoc] using Fintype.card_le_of_injective f inj

end E138
