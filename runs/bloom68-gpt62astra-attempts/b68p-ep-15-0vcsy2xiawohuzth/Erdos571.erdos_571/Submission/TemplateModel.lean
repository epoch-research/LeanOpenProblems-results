import Submission.BranchInterfaces

noncomputable section
namespace Erdos571
open Branch SimpleGraph Filter

namespace Template

/-- A copy that aligns its two parts (up to global reversal) with any proper
2-colouring of its host. Extra information about the alignment is used when
applying the upper bound to an ordinary two-part link. -/
def Draw {S E V : Type} (G : SimpleGraph V) (l r : E → S) (side : S → Bool) : Prop :=
  ∃ f : S ↪ V, (∀ e, G.Adj (f (l e)) (f (r e))) ∧
    ∀ c : V → Bool, (∀ x y, G.Adj x y → c x ≠ c y) →
      (∀ v, c (f v) = side v) ∨ (∀ v, c (f v) = !(side v))

open scoped Classical in
def Forces {S E : Type} (l r : E → S) (side : S → Bool) (z : ℝ) : Prop :=
  ∃ C : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (C:ℝ)*(Fintype.card V:ℝ)^z < G.edgeFinset.card → Draw G l r side

/-- Edges certified by an `Anchored` embedding. -/
inductive BAdj {P Q E : Type} (l : E → P) (r : E → Q) (h : ℕ) :
    BV P Q E h → BV P Q E h → Prop where
  | left (p : P) : BAdj l r h .a (.left p)
  | right (q : Q) : BAdj l r h .b (.right q)
  | step (e : E) (i : Fin (h+1)) : BAdj l r h (route l r e i.castSucc) (route l r e i.succ)
  | symm {x y} : BAdj l r h x y → BAdj l r h y x

/-- The canonical side at a vertex of the anchored subdivision (the old left
vertices have colour `false`). -/
def bSide {P Q E : Type} {h : ℕ} : BV P Q E h → Bool
  | .a => true
  | .b => !(decide ((h+1)%2 = 1))
  | .left _ => false
  | .right _ => decide ((h+1)%2 = 1)
  | .mid _ i => decide ((i.val+1)%2 = 1)

def BookSub {P Q E S F : Type} (l : E → P) (r : E → Q) (h : ℕ)
    (l' r' : F → S) (side : S → Bool) : Prop :=
  ∃ f : S ↪ BV P Q E h, (∀ e, BAdj l r h (f (l' e)) (f (r' e))) ∧ ∀ v, bSide (f v) = side v

/-- Independent-root graph template, with distinct edge labels, no isolates,
and oriented bipartition. -/
structure Pattern where
  R : Type
  U : Type
  E : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fe : Fintype E]
  l : E → R ⊕ U
  r : E → R ⊕ U
  side : R ⊕ U → Bool
  sl : ∀ e, side (l e) = false
  sr : ∀ e, side (r e) = true
  simple : Function.Injective (fun e => (l e,r e))
  indep : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, r e = .inr u)
  incident : ∀ v, ∃ e, l e = v ∨ r e = v

attribute [instance] Pattern.fr Pattern.fu Pattern.fe

namespace Pattern
variable (T : Pattern)

abbrev Vtx (t : ℕ) := T.R ⊕ (Fin t × T.U)
abbrev Ed (t : ℕ) := Fin t × T.E

def liftV {t : ℕ} (i : Fin t) : T.R ⊕ T.U → T.Vtx t := Sum.map id (fun v => (i,v))
def forget {t : ℕ} : T.Vtx t → T.R ⊕ T.U := Sum.map id Prod.snd
def L {t : ℕ} (e : T.Ed t) : T.Vtx t := T.liftV e.1 (T.l e.2)
def H {t : ℕ} (e : T.Ed t) : T.Vtx t := T.liftV e.1 (T.r e.2)
def sideT {t : ℕ} (v : T.Vtx t) : Bool := T.side (T.forget v)

@[simp] theorem forget_lift {t : ℕ} (i : Fin t) (v : T.R ⊕ T.U) : T.forget (T.liftV i v) = v := by cases v <;> rfl
@[simp] theorem sideT_L {t : ℕ} (e : T.Ed t) : T.sideT (T.L e) = false := by simp [L,sideT,T.sl]
@[simp] theorem sideT_H {t : ℕ} (e : T.Ed t) : T.sideT (T.H e) = true := by simp [H,sideT,T.sr]
abbrev LP (t : ℕ) := {v : T.Vtx t // T.sideT v = false}
abbrev RP (t : ℕ) := {v : T.Vtx t // T.sideT v = true}
def le {t : ℕ} (e : T.Ed t) : T.LP t := ⟨T.L e, T.sideT_L e⟩
def re {t : ℕ} (e : T.Ed t) : T.RP t := ⟨T.H e, T.sideT_H e⟩

def powGraph (t : ℕ) : SimpleGraph (T.Vtx t) := SimpleGraph.fromEdgeSet
  (Set.range (fun e : T.Ed t => s(T.L e,T.H e)))

def Good (z : ℝ) : Prop := ∀ t : ℕ, 0<t → Forces (@T.L t) (@T.H t) (@T.sideT t) z

end Pattern

/-- Realizability invariant: a single template for a pair (number of nonroots,
number of edges), with forcing estimates at every positive strand count. -/
def Realized (a b : ℕ) : Prop := ∃ T : Pattern, Fintype.card T.U = a ∧ Fintype.card T.E = b ∧
  T.Good (2-(a:ℝ)/(b:ℝ))

end Template
end Erdos571
