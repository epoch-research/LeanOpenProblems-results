import Mathlib

/-! # Ordinary physical power law needed only for the paired-twin subfamilies -/
namespace Erdos104.F96OrdinaryWall
open Finset Function

/-- One mark per actual center, four point lists: the last list is the helper `x ∘ c`,
not necessarily contained in any of the first three. Both center maps are injective.
`twin_lt` as a threshold in j is supplied by a powered, not just qualitative, theorem. -/
def CenterLaw (C d : ℕ) : Prop := ∀ n j : ℕ, 0 < j → C*(j+1)^d ≤ n →
  ∀ (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ → ℂ),
    (univ.image a).card ≤ n → (univ.image b).card ≤ n → (univ.image c).card ≤ n →
    (univ.image (x ∘ c)).card ≤ n → Set.InjOn x (univ.image c) → Injective r →
    (∀ q, x (c q) ≠ c q ∧ r q = a q+b q-q.val ∧ r q ≠ q.val ∧
      ((a q ≠ b q ∧ a q ≠ c q ∧ b q ≠ c q) ∧
        dist q.val (a q)=1 ∧ dist q.val (b q)=1 ∧ dist q.val (c q)=1) ∧
      ((a q ≠ b q ∧ a q ≠ x (c q) ∧ b q ≠ x (c q)) ∧
        dist (r q) (a q)=1 ∧ dist (r q) (b q)=1 ∧ dist (r q) (x (c q))=1)) → j*Q.card ≤ n^2

end Erdos104.F96OrdinaryWall
