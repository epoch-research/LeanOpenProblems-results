import Submission.Lower.Pattern
namespace Erdos571.Lower
open SimpleGraph

def powerColor {r a t : ℕ} (c : Fin r ⊕ Fin a → Bool) : Fin r ⊕ Fin t × Fin a → Bool :=
  Sum.elim (fun i=>c (.inl i)) (fun ji => c (.inr ji.2))

@[simp] theorem powerColor_node {r a t : ℕ} (c : Fin r ⊕ Fin a → Bool)
    (j : Fin t) (v : Fin r ⊕ Fin a) : powerColor c (node j v) = c v := by cases v <;> rfl

theorem Pattern.powerColor_proper {r a b t : ℕ} (P : Pattern r a b)
    {c : Fin r ⊕ Fin a → Bool} (hc : ∀ e, c (P.src e) ≠ c (P.dst e))
    {x y} (h : (P.power t).Adj x y) : powerColor c x ≠ powerColor c y := by
  rcases h with ⟨j,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simpa using hc e
  · simpa using (hc e).symm

theorem Pattern.power_bipartite {r a b t : ℕ} (P : Pattern r a b)
    {c : Fin r ⊕ Fin a → Bool} (hc : ∀ e, c (P.src e) ≠ c (P.dst e)) :
     (P.power t).IsBipartite := by
  let f : Bool ≃ Fin 2 := finTwoEquiv.symm
  refine ⟨⟨f ∘ powerColor c, ?_⟩⟩
  exact fun h => f.injective.ne (P.powerColor_proper hc h)

end Erdos571.Lower
