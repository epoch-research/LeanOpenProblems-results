import Submission.World

/-!
A tower of finite instances. `Guarded` is a finite counterpart of `Locked`:
there is a short list of predictions at either bank of one of the tiles
that forces some vertex of that tile. -/

namespace EP713
open Filter SimpleGraph
open scoped Classical

abbrev Guard (V : Type) := V → V → (Occ → V) → Finset V

def Guarded {V : Type} (G : SimpleGraph V) (k : ℕ) (p : Guard V) : Prop :=
  ∀ (L M : V), L ≠ M → ∀ (x : Joint → V) (y : Letter → Occ → V),
    Function.Injective x → Function.Injective (fun z : Letter × Occ => y z.1 z.2) →
    (∀ j s o, x j ≠ y s o) → (∀ j, x j ≠ L ∧ x j ≠ M) → (∀ j, G.Adj L (x j)) →
    (∀ s b, ∃ a : Tile V, a.Valid G L M k ∧ a.p 0 = (fun o => x (port s b o)) ∧
      a.p k = y s ∧ ∀ i, Disjoint (p L M (a.side k i)) (a.tags k (!i))) → False

structure Tower where
  q : ℕ → ℕ
  hq : ∀ i, 2 ≤ q i
  large : Tendsto (fun i => (q i : ℝ)) atTop atTop
  G : ∀ i, SimpleGraph (Fin (q i ^ 2))
  pred : ∀ i : ℕ, ℕ → Guard (Fin (q i ^ 2))
  blocked : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, Guarded (G i) k (pred i k)
  sparse : ∀ k (a : ℝ), 0 < a → ∀ᶠ i in atTop,
    ∀ L M u, ((pred i k L M u).card : ℝ) ≤ (q i : ℝ)^a
  degree : ∀ a : ℝ, 1 < a → ∀ᶠ i in atTop,
    ∀ x, ((G i).degree x : ℝ) ≤ (q i : ℝ)^a
  mass : ∀ a : ℝ, a < 4 → ∀ᶠ i in atTop, (q i : ℝ)^a ≤ ((crowd (G i)).card : ℝ)

end EP713
