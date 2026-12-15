import Submission.Bits
import Submission.TestCRT

/-!
# Affine families, masks and tests

The factors on these cubes are indexed by nodes of a prefix tree. In a
single test the old factors at depth `i` depend on the first `i` blocks of
an internal label, and positions on different branches of the tree must
satisfy matching congruences up to the point of branching.
-/

namespace Erdos172.Cube
open Grid Avg

/-- Affine factors on `n` levels of a bit cube, coprime at distinct nodes. -/
structure Family {B : Type} (n L : ℕ) (η : ℝ) (l : B → ℕ)
    (m : Word B → ℕ → ℕ) : Prop where
  clean : ∀ a i, i < n → Clean L η (m a i)
  flat : ∀ i, i < n → Flat (fun a ↦ m a i)
  fixed : ∀ a b i, i < n → Agree l i a b → m a i = m b i
  cop : ∀ a b i j, i < n → j < n →
    (i ≠ j ∨ ¬ Agree l i a b) → Nat.Coprime (m a i) (m b j)

/-- A test with internal path `u` yields the candidate quotient `q` at
the translated position `z + U u`. The winning predicate may also depend
on the old factors `v u` there. -/
def Window (n L : ℕ) (box : Finset Lab) (f : Lab → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ v : Lab → ℕ → ℕ,
    (∀ i < n, Low 1 (fun u ↦ (v u i : ℤ))) →
    (∀ i < n, ∀ u w, Same i u w → v u i = v w i) →
    ∃ U : Lab → ℤ, (∀ u ∈ box, (L:ℤ) ∣ U u) ∧
      (∀ i < n, ∀ u ∈ box, ∀ w ∈ box, Same i u w → (v u i:ℤ) ∣ U u - U w) ∧
      ∀ z : ℤ, ∃ u ∈ box, ∀ q : ℕ,
        ((∏ i ∈ Finset.range n, v u i) : ℕ) * (q:ℤ) = z + U u → f u (v u) q

/-- A system of test paths in a larger bit cube. An independent random
mask `R : M` allows every external word `a` to use its own test system.
For each distinguished path `p`, change variables by `flip a p` to share
the distinguished path and separate the branches leaving it. -/
structure Mask {B E : Type} (n : ℕ) (box : Finset Lab) (l : B → ℕ) (r : E → ℕ)
    (M : Type) where
  test : Word B → M → Lab → Word E
  flip : Word B → Lab → Equiv.Perm M
  keep : Lab → M → Word B → Word E
  select : ∀ p R a, test a (flip a p R) p = keep p R a
  embed : ∀ p R i, i < n → ∀ a b, Agree r i (keep p R a) (keep p R b) ↔ Agree l i a b
  flat : ∀ p R {g}, Flat g → Flat (fun a ↦ g (keep p R a))
  fixed : ∀ a R i, i < n → ∀ u v, Same i u v → Agree r i (test a R u) (test a R v)
  reflect : ∀ a R i, i < n → ∀ u ∈ box, ∀ v ∈ box,
    Agree r i (test a R u) (test a R v) → Same i u v
  low : ∀ a R {g}, Flat g → Low 1 (fun u ↦ (g (test a R u) : ℤ))
  separate : ∀ R p, p ∈ box → ∀ a b, a ≠ b → ∀ u ∈ box, ∀ v ∈ box, ∀ i < n,
    Agree r i (test a (flip a p R) u) (test b (flip b p R) v) → Same i u p

end Erdos172.Cube
