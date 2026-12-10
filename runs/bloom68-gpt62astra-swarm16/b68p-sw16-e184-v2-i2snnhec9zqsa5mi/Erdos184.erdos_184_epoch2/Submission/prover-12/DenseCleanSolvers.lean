import Submission.DenseClean
/-! # Supported solver adapters for the dense cleanup -/

namespace EGDenseClean
open SimpleGraph

universe u
open scoped Classical in
/-- Supply bipartite and weak bounds on arbitrary types, and an induced-subgraph
embedding lemma, to obtain the supported cleanup verbatim. -/
theorem cleanup_solvers
    (Cost : ∀ {W : Type u} [Fintype W], SimpleGraph W → ℕ → Prop)
    (bip : ∀ {W : Type u} [Fintype W] (J : SimpleGraph W) (χ : W → Bool),
      (∀ x y, J.Adj x y → χ x ≠ χ y) → Cost J (2*Fintype.card W))
    (weak : ∀ {W : Type u} [Fintype W] (J : SimpleGraph W),
      Cost J (2 * Fintype.card W * ((Fintype.card W).log2+1)))
    {V : Type u} [Fintype V]
    (lift : ∀ {J : SimpleGraph V} {b : ℕ} (s : Set V), J.support ⊆ s →
      Cost (J.induce s) b → Cost J b)
    (mono : ∀ {J : SimpleGraph V} {n m}, Cost J n → n ≤ m → Cost J m)
    (add : ∀ {A B : SimpleGraph V} {a b}, Disjoint A B → Cost A a → Cost B b → Cost (A ⊔ B) (a+b))
    (G H : SimpleGraph V) (C X Z U : Finset V) {k : ℕ} (hHG : H ≤ G) (hk : Cost H k)
    (hX : Disjoint C X) (hZ : Disjoint C Z) (hU : U ⊆ C)
    (cov : ∀ a b, G.Adj a b → ¬ cross C X a b → ¬ cross C Z a b →
      ¬ reservoir C U a b → H.Adj a b) :
    Cost G (k + 2*(C.card+X.card+Z.card) + 2*C.card + 2*U.card*(U.card.log2+1)) := by
  classical
  apply cleanup Cost @mono @add _ _ G H C X Z U hHG hk hX hZ hU cov
  · intro J s hs χ hχ
    apply lift s hs
    convert! bip (J.induce s) (fun v ↦ χ v) (fun a b h ↦ hχ a b h)
    all_goals simp
  · intro J s hs
    apply lift s hs
    convert! weak (J.induce s)
    all_goals simp

end EGDenseClean