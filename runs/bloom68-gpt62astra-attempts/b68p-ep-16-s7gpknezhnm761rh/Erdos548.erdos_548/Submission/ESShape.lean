import Mathlib

/-! Syntax for rooted trees: `graft a b` joins their roots by one edge. -/
namespace ES
open SimpleGraph
inductive Twig : Type
  | one : Twig
  | graft : Twig → Twig → Twig
  deriving Inhabited

namespace Twig

def Role : Twig → Type
  | .one => Unit
  | .graft a b => a.Role ⊕ b.Role

instance instFintype : (t : Twig) → Fintype t.Role
  | .one => inferInstanceAs (Fintype Unit)
  | .graft a b => @instFintypeSum a.Role b.Role (instFintype a) (instFintype b)

def root : (t : Twig) → t.Role
  | .one => ()
  | .graft a _ => .inl a.root

def joinGraph {U W : Type} (A : SimpleGraph U) (B : SimpleGraph W) (u : U) (w : W) :
    SimpleGraph (U ⊕ W) where
  Adj
    | .inl x, .inl y => A.Adj x y
    | .inr x, .inr y => B.Adj x y
    | .inl x, .inr y => x = u ∧ y = w
    | .inr y, .inl x => x = u ∧ y = w
  symm.symm
    | .inl _, .inl _ => A.adj_symm
    | .inr _, .inr _ => B.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl _ => A.irrefl
    | .inr _ => B.irrefl

def graph : (t : Twig) → SimpleGraph t.Role
  | .one => ⊥
  | .graft a b => joinGraph a.graph b.graph a.root b.root

def edges : Twig → ℕ
  | .one => 0
  | .graft a b => a.edges + (b.edges + 1)

@[simp] theorem card_role (t : Twig) : Fintype.card t.Role = t.edges + 1 := by
  induction t with
  | one => exact Fintype.card_unit
  | graft a b ha hb =>
    change Fintype.card (a.Role ⊕ b.Role) = a.edges + (b.edges + 1) + 1
    rw [Fintype.card_sum, ha, hb]
    omega

end Twig
end ES
