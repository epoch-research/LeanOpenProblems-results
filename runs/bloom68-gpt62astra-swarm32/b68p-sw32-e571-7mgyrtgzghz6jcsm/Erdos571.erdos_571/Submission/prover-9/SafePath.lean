import FormalConjecturesUtil

/-! # Paths with forbidden sets of internal vertices -/

namespace Erdos571

open Finset SimpleGraph Function

variable {V : Type*} {G : SimpleGraph V}

/-- A simple length-`k` path whose internal vertices avoid the supplied set. -/
def SafePath (G : SimpleGraph V) (k : ℕ) (x y : V) (S : Finset V) : Prop :=
  ∃ p : Fin (k + 1) → V, p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧ Injective p ∧
    ∀ i, 0 < i.val → i.val < k → p i ∉ S

/-- Path abundance in the form of avoiding a bounded set of forbidden internal vertices. -/
def RichPath (G : SimpleGraph V) (k : ℕ) (x y : V) (B : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ B → SafePath G k x y S

lemma RichPath.mono {k B B' : ℕ} {x y : V} (h : RichPath G k x y B) (hle : B' ≤ B) :
    RichPath G k x y B' := fun S hS => h S (hS.trans hle)

end Erdos571
