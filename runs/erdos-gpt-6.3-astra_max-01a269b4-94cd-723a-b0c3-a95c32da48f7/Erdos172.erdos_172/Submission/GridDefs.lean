import Submission.Packing

/-!
# Definitions for a triangular grid

`Lab` holds a block of bits at each level. A choice at level `i` will be made
using block `i` of this label. Only earlier blocks may influence the coloring
being tested at this level.
-/

namespace Erdos172.Grid

abbrev Lab := ℕ → Finset ℕ

def Same {Y : Type} (i : ℕ) (a b : ℕ → Y) : Prop := ∀ k < i, a k = b k

def Low (d : ℕ) (g : Lab → ℤ) : Prop := ∀ (i : ℕ) (u : Lab),
    ∃ P : (ℕ → ℤ) → ℤ, Pack.Deg d P ∧
    ∀ v : Finset ℕ, g (Function.update u i v) = P (Pack.bits v)

/-- The translations used for compression preserve congruences that are fixed
on all continuations of a given prefix. -/
def Cong {Q : Type} (n : ℕ) (g : Q → Lab → ℤ) (W : Lab → ℤ) : Prop :=
  ∀ i ≤ n, ∀ u v : Lab, Same i u v → ∀ m : ℤ,
    (∀ (q : Q) (a b : Lab), Same i u a → Same i u b → m ∣ g q a - g q b) →
    m ∣ W u - W v

def scale {X : Type} (n : ℕ) (w : ℕ → X → ℕ) (t : ℕ → ℕ) (x : X) : ℤ :=
  ∏ l ∈ Finset.range n, (t l : ℤ) ^ w l x

end Erdos172.Grid
