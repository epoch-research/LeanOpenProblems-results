import Submission.Count

/-!
# Walks and local rules

We describe walks by rows indexed by naturals. Only an initial segment of a row
is used. This convention makes it easy to work with windows inside a walk.
-/

namespace Erdos571
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type}

/-- Distinct on the indicated window. -/
def Dist (s : Finset (ℕ → V)) (i j : ℕ) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, (∀ a, i ≤ a → a ≤ j → p a = q a) → p = q

theorem Dist.subset {s t : Finset (ℕ → V)} {i j : ℕ} (h : Dist s i j) (ht : t ⊆ s) :
    Dist t i j := fun p hp q hq => h p (ht hp) q (ht hq)

def Steps (G : SimpleGraph V) (L : ℕ) (p : ℕ → V) : Prop := ∀ i < L, G.Adj (p i) (p (i+1))

structure Line (G : SimpleGraph V) (L : ℕ) (p : ℕ → V) : Prop where
  edge : Steps G L p
  inj : ∀ i j, i ≤ L → j ≤ L → p i = p j → i = j

variable {G : SimpleGraph V} {L : ℕ} {p : ℕ → V}

theorem Line.ne (h : Line G L p) {i j : ℕ} (hi : i < j) (hj : j ≤ L) : p i ≠ p j :=
  fun e => hi.ne (h.inj i j (hi.le.trans hj) hj e)

theorem Line.rev (h : Line G L p) : Line G L (fun i => p (L-i)) := by
  constructor
  · intro i hi
    have e := (h.edge (L-(i+1)) (by omega)).symm
    rwa [show L-(i+1)+1 = L-i by omega] at e
  · intro i j hi hj e
    have := h.inj _ _ (Nat.sub_le L i) (Nat.sub_le L j) e
    omega

/-- A policy of local restrictions. `turn` can prescribe an orientation on pairs
of neighbors; `bad` forbids certain 2-walks; `ban x b y` forbids the step
`b` to `y` in a walk starting at `x` (also read backwards). -/
structure Rules (V : Type) where
  turn : V → V → Prop
  total : ∀ x y, turn x y ∨ turn y x
  bad : V → V → V → Prop
  ban : V → V → V → Prop
  diag : ∀ x a, ban x a x

structure Mild [Fintype V] (G : SimpleGraph V) (D m : ℕ) (R : Rules V) : Prop where
  pair : ∀ a, m * #((ng G a ×ˢ ng G a).filter (fun z => R.bad z.1 a z.2)) ≤ D ^ 2
  avoid : ∀ x a, m * #((ng G a).filter (R.ban x a)) ≤ D

structure Follows (G : SimpleGraph V) (R : Rules V) (L : ℕ) (p : ℕ → V)
    : Prop extends Line G L p where
  turn : ∀ i, i+2 ≤ L → R.turn (p i) (p (i+2))
  good : ∀ i, i+2 ≤ L → ¬R.bad (p i) (p (i+1)) (p (i+2))
  fwd : ∀ i j, i+2 ≤ j → j ≤ L → ¬R.ban (p i) (p (j-1)) (p j)
  back : ∀ i j, i+2 ≤ j → j ≤ L → ¬R.ban (p j) (p (i+1)) (p i)

end
end Erdos571
