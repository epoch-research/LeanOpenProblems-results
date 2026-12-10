import Mathlib

/-! A bipartite pattern has named, oriented edges. Keeping track of the bipartition up to
one global swap lets us iterate the two-apex construction even in the presence of isolates. -/
namespace Apex571
open SimpleGraph Function Finset

structure Bi (V E : Type) where
  color : V → Bool
  left : E → V
  right : E → V
  cleft : ∀ e, color (left e) = false
  cright : ∀ e, color (right e) = true
  inj : Injective (fun e => (left e, right e))

noncomputable def ec {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ := by
  classical exact G.edgeFinset.card
noncomputable def deg {W : Type} [Fintype W] (G : SimpleGraph W) (x : W) : ℕ := by
  classical exact G.degree x

def Proper {W : Type} (G : SimpleGraph W) (c : W → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def Aligned {V W : Type} (c : V → Bool) (d : W → Bool) (f : V → W) : Prop :=
  (∀ v, d (f v) = c v) ∨ (∀ v, d (f v) = !(c v))

def Occurs {V E W : Type} (B : Bi V E) (G : SimpleGraph W) (c : W → Bool) : Prop :=
  ∃ f : V ↪ W, Aligned B.color c f ∧ ∀ e, G.Adj (f (B.left e)) (f (B.right e))

/-- Two-colored extremal upper estimate, with no prescribed orientation of the overall copy. -/
def Upper {V E : Type} (B : Bi V E) (η : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
    Proper G c → C * (Fintype.card W : ℝ) ^ (1+η) < (ec G : ℝ) → Occurs B G c

abbrev Chain (W : Type) (j : ℕ) := Fin (j+1) → W

def IsWalk {W : Type} (G : SimpleGraph W) {j : ℕ} (p : Chain W j) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def IsPath {W : Type} (G : SimpleGraph W) {j : ℕ} (p : Chain W j) : Prop :=
  Injective p ∧ IsWalk G p

def seg {W : Type} {k : ℕ} (p : Chain W k) (o j : ℕ) (h : o+j≤k) : Chain W j :=
  fun i => p ⟨o+i.val, by omega⟩

/-- Robust reachability despite arbitrary forbidden internal labels. -/
def Rich {W : Type} (G : SimpleGraph W) (j L : ℕ) (x y : W) : Prop :=
  ∀ S : Finset W, S.card ≤ L → ∃ p : Chain W j, IsPath G p ∧ p 0 = x ∧ p (Fin.last j) = y ∧
    ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S

def Good {W : Type} (G : SimpleGraph W) {j : ℕ} (h : ℕ) (L : ℕ → ℕ) (p : Chain W j) : Prop :=
  ∀ u v : Fin (j+1), u.val+2 ≤ v.val → v.val-u.val ≤ h →
    ¬Rich G (v.val-u.val) (L (v.val-u.val)) (p u) (p v)

noncomputable def paths {W : Type} [Fintype W] (G : SimpleGraph W) (j : ℕ) : Finset (Chain W j) := by
  classical exact univ.filter (IsPath G)

noncomputable def richPaths {W : Type} [Fintype W] (G : SimpleGraph W) (j L : ℕ) : Finset (Chain W j) := by
  classical exact (paths G j).filter fun p => Rich G j L (p 0) (p (Fin.last j))

noncomputable def goodPaths {W : Type} [Fintype W] (G : SimpleGraph W) (j h : ℕ) (L : ℕ → ℕ) : Finset (Chain W j) := by
  classical exact (paths G j).filter (Good G h L)

/-- A common pool of far ends robustly reachable from each of the anchor sites. -/
structure Patch (A W : Type) (G : SimpleGraph W) (j L D C : ℕ) where
  pivot : W
  near : A ↪ W
  adj : ∀ i, G.Adj pivot (near i)
  far : Finset W
  large : D ^ (j-1) ≤ C * far.card
  rich : ∀ w ∈ far, ∀ i, Rich G j L (near i) w

/-- Named paths and apices, all injective off their intended identifications.
There are `m` internal vertices on each connection. -/
structure Lift {V E : Type} (B : Bi V E) (m : ℕ) {W : Type} (G : SimpleGraph W) where
  apex : Bool → W
  branch : V → W
  path : E → Chain W (m+1)
  head : ∀ e, path e 0 = branch (B.left e)
  last : ∀ e, path e (Fin.last (m+1)) = branch (B.right e)
  walk : ∀ e, IsWalk G (path e)
  apexAdj : ∀ v, G.Adj (apex (B.color v)) (branch v)
  inj : Injective (Sum.elim apex (Sum.elim branch (fun ei : E × Fin m => path ei.1 ei.2.succ.castSucc)))

end Apex571
