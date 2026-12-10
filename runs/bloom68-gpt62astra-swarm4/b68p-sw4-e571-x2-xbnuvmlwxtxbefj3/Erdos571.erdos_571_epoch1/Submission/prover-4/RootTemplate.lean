import Submission.Pattern

/-! A rooted bipartite pattern with labelled edges, all oriented from `false` to `true`.
The powers only identify the named roots, keeping the interior of each wing separate. -/

namespace Erdos571

open Function SimpleGraph

structure RootTemplate where
  R : Type
  U : Type
  E : Type
  [finR : Fintype R]
  [finU : Fintype U]
  [finE : Fintype E]
  l : E → R ⊕ U
  h : E → R ⊕ U
  side : R ⊕ U → Bool
  side_l : ∀ e, side (l e) = false
  side_h : ∀ e, side (h e) = true
  inj : Injective (fun e => (l e, h e))
  nonroot : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u)

attribute [instance] RootTemplate.finR RootTemplate.finU RootTemplate.finE
namespace RootTemplate
variable (P : RootTemplate)

abbrev V (t : ℕ) := P.R ⊕ Fin t × P.U

def graph (t : ℕ) : SimpleGraph (P.V t) :=
  SimpleGraph.fromRel (fun x y => ∃ (i : Fin t) (e : P.E), x = wing i (P.l e) ∧ y = wing i (P.h e))

def forget {t : ℕ} : P.V t → P.R ⊕ P.U := Sum.map id Prod.snd

def color {t : ℕ} (v : P.V t) : Bool := P.side (P.forget v)

@[simp] theorem forget_wing {t : ℕ} (i : Fin t) (v : P.R ⊕ P.U) : P.forget (wing i v) = v := by
  cases v <;> rfl
@[simp] theorem color_wing {t : ℕ} (i : Fin t) (v : P.R ⊕ P.U) : P.color (wing i v) = P.side v := by simp [color]

def Both : Prop := ∀ s : Bool, ∃ u : P.U, P.side (.inr u) = s

abbrev NextR := Bool ⊕ P.R
abbrev NextU (k : ℕ) := P.U ⊕ P.E × Fin (k-1)
abbrev NextE (k : ℕ) := P.U ⊕ P.E × Fin k
abbrev NextV (k : ℕ) := P.NextR ⊕ P.NextU k

def old {k : ℕ} : P.R ⊕ P.U → P.NextV k := Sum.map Sum.inr Sum.inl
abbrev hub {k : ℕ} (s : Bool) : P.NextV k := .inl (.inl s)
abbrev mid {k : ℕ} (e : P.E) (j : Fin (k-1)) : P.NextV k := .inr (.inr (e,j))

def segVert {k : ℕ} (e : P.E) (j : Fin (k+1)) : P.NextV k :=
  if _h0 : j.val = 0 then P.old (P.l e) else if _hk : j.val = k then P.old (P.h e)
  else P.mid e ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The two ends of each new edge before reorientation by the new colors. -/
def fstEnd {k : ℕ} : P.NextE k → P.NextV k
  | .inl u => P.hub (P.side (.inr u))
  | .inr (e,j) => P.segVert e j.castSucc

def sndEnd {k : ℕ} : P.NextE k → P.NextV k
  | .inl u => P.old (.inr u)
  | .inr (e,j) => P.segVert e j.succ

/-- On an old vertex, use its old color for odd corridor length and `false` for even length. -/
def oldColor (k : ℕ) (s : Bool) : Bool := s && decide (k % 2 = 1)

def nextSide (k : ℕ) : P.NextV k → Bool
  | .inl (.inl s) => !(oldColor k s)
  | .inl (.inr r) => oldColor k (P.side (.inl r))
  | .inr (.inl u) => oldColor k (P.side (.inr u))
  | .inr (.inr (_,j)) => decide ((j.val+1) % 2 = 1)

def nextL (k : ℕ) (d : P.NextE k) := if P.nextSide k (P.fstEnd d) then P.sndEnd d else P.fstEnd d
def nextH (k : ℕ) (d : P.NextE k) := if P.nextSide k (P.fstEnd d) then P.fstEnd d else P.sndEnd d

structure NextLaws (k : ℕ) : Prop where
  side_l : ∀ e, P.nextSide k (P.nextL k e) = false
  side_h : ∀ e, P.nextSide k (P.nextH k e) = true
  inj : Injective (fun e => (P.nextL k e, P.nextH k e))
  nonroot : ∀ e, (∃ u, P.nextL k e = .inr u) ∨ (∃ u, P.nextH k e = .inr u)

noncomputable def grow (k : ℕ) (hlaw : P.NextLaws k) : RootTemplate where
  R := P.NextR
  U := P.NextU k
  E := P.NextE k
  l := P.nextL k
  h := P.nextH k
  side := P.nextSide k
  side_l := hlaw.side_l
  side_h := hlaw.side_h
  inj := hlaw.inj
  nonroot := hlaw.nonroot

abbrev Side (t : ℕ) (b : Bool) := {v : P.V t // P.color v = b}
def rel (t : ℕ) (x : P.Side t false) (y : P.Side t true) : Prop := (P.graph t).Adj x.val y.val

end RootTemplate
end Erdos571
