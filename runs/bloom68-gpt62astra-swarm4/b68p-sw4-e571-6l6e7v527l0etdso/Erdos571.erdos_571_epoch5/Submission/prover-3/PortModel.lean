import FormalConjecturesUtil

/-! # Models of anchored subdivisions -/
namespace Erdos571
open SimpleGraph Function

def relGraph {A B : Type*} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
  | .inl a,.inr b | .inr b,.inl a => R a b
  | _,_ => False
  symm.symm := by rintro (x | x) (y | y) h <;> exact h

def stretched {W : Type*} {l : ℕ} (x : W) (w : Fin l → W) (y : W) : Fin (l+2) → W :=
  Fin.cons x (Fin.snoc w y)

@[simp] theorem stretched_zero {W : Type*} {l : ℕ} (x y : W) (w : Fin l → W) :
    stretched x w y 0 = x := by simp [stretched]
@[simp] theorem stretched_inner {W : Type*} {l : ℕ} (x y : W) (w : Fin l → W) (i : Fin l) :
    stretched x w y i.castSucc.succ = w i := by simp [stretched]
@[simp] theorem stretched_last {W : Type*} {l : ℕ} (x y : W) (w : Fin l → W) :
    stretched x w y (Fin.last (l+1)) = y := by
  change stretched x w y (Fin.last l).succ = y
  simp [stretched]

abbrev PortEdge {A B : Type*} (R : A → B → Prop) := {p : A × B // R p.1 p.2}
abbrev PortSites {A B : Type*} (R : A → B → Prop) (l : ℕ) :=
  Bool ⊕ ((A ⊕ B) ⊕ PortEdge R × Fin l)

def portRoute {A B : Type*} {R : A → B → Prop} (l : ℕ) (p : PortEdge R) : Fin (l+2) → PortSites R l :=
  stretched (.inr (.inl (.inl p.val.1))) (fun i ↦ .inr (.inr (p,i))) (.inr (.inl (.inr p.val.2)))

structure PortModel {V A B : Type*} (G : SimpleGraph V) (R : A → B → Prop) (l : ℕ) where
  pt : PortSites R l ↪ V
  left (a : A) : G.Adj (pt (.inl false)) (pt (.inr (.inl (.inl a))))
  right (b : B) : G.Adj (pt (.inl true)) (pt (.inr (.inl (.inr b))))
  edge (p : PortEdge R) (i : Fin (l+1)) :
    G.Adj (pt (portRoute l p i.castSucc)) (pt (portRoute l p i.succ))
end Erdos571
