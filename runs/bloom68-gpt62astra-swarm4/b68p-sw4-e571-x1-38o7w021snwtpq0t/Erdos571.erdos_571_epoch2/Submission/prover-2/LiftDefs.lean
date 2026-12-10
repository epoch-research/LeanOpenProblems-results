import Mathlib

namespace Erdos571.Lift
open SimpleGraph Finset Fintype

abbrev Row (V : Type) (j : ℕ) := Fin (j+1) → V
namespace Row
variable {V : Type} {j : ℕ}

def first (f : Row V j) := f 0
def last (f : Row V j) := f (Fin.last j)
def sub (f : Row V j) (a t : ℕ) (ha : a+t ≤ j) : Row V t :=
  fun i => f ⟨a+i, by omega⟩
def isWalk (G : SimpleGraph V) (f : Row V j) : Prop := ∀ i : Fin j, G.Adj (f i.castSucc) (f i.succ)
def isPath (G : SimpleGraph V) (f : Row V j) : Prop := isWalk G f ∧ Function.Injective f
noncomputable def paths [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (Row V j) := by
  classical exact univ.filter (isPath G)
noncomputable def verts (f : Row V j) : Finset V := by classical exact univ.image f
noncomputable def inner (f : Row V j) : Finset V := by
  classical exact (univ.filter (fun i : Fin (j+1) => 0 < i.val ∧ i.val < j)).image f
end Row

abbrev UV (W E : Type) (k : ℕ) := Bool ⊕ (W ⊕ (E × Fin (k-1)))
def ux {W E : Type} {k : ℕ} (w : W) : UV W E k := .inr (.inl w)
def ua {W E : Type} {k : ℕ} (a : Bool) : UV W E k := .inl a
def ui {W E : Type} {k : ℕ} (e : E) (i : Fin (k-1)) : UV W E k := .inr (.inr (e,i))
def spot {W E : Type} (l r : E → W) (k : ℕ) (e : E) (i : Fin (k+1)) : UV W E k :=
  if h0 : i.val = 0 then ux (l e) else if h : i.val < k then ui e ⟨i.val-1,by omega⟩ else ux (r e)
def base {W E : Type} (l r : E → W) : SimpleGraph W := fromEdgeSet (Set.range (fun e => s(l e,r e)))
def apexLift {W E : Type} (l r : E → W) (side : W → Bool) (k : ℕ) : SimpleGraph (UV W E k) :=
  fromEdgeSet ((Set.range (fun w : W => s(ua (side w),ux w))) ∪
    Set.range (fun p : E × Fin k => s(spot l r k p.1 p.2.castSucc, spot l r k p.1 p.2.succ)))

/-- The branch vertices, the apices, and internally disjoint connecting paths of a lift. -/
structure Routes {V W E : Type} (G : SimpleGraph V) (l r : E → W) (side : W → Bool) (k : ℕ) where
  a : Bool ↪ V
  b : W ↪ V
  ab : ∀ c w, a c ≠ b w
  spoke : ∀ w, G.Adj (a (side w)) (b w)
  p : E → Row V k
  walk : ∀ e, Row.isPath G (p e)
  left : ∀ e, (p e).first = b (l e)
  right : ∀ e, (p e).last = b (r e)
  ia : ∀ e c, a c ∉ (p e).inner
  ib : ∀ e w, b w ∉ (p e).inner
  ii : ∀ e e', e ≠ e' → Disjoint (p e).inner (p e').inner

end Erdos571.Lift
