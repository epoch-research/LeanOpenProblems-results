import FormalConjecturesUtil

/-! Auxiliary combinatorics for the cycle decomposition problem. -/
namespace Research184
open SimpleGraph Equiv
open scoped Classical

structure Orientation {V : Type*} (G : SimpleGraph V) where
  src : G.edgeSet → V
  dst : G.edgeSet → V
  edge_eq : ∀ e, s(src e, dst e) = e.val

def Compat {E V : Type*} (src dst : E → V) (π : Perm E) : Prop := ∀ e, src (π e) = dst e

def SimpleOrbits {E V : Type*} (src : E → V) (π : Perm E) : Prop :=
  ∀ e f, π.SameCycle e f → src e = src f → e = f

noncomputable def turns {E V : Type*} [Fintype E] [LinearOrder V]
    (src dst : E → V) (π : Perm E) : ℕ :=
  (Finset.univ.filter fun e => dst (π e) ≤ src e).card

noncomputable def parts {E : Type*} [Fintype E] (π : Perm E) : ℕ := π.cycleFactorsFinset.card

end Research184
