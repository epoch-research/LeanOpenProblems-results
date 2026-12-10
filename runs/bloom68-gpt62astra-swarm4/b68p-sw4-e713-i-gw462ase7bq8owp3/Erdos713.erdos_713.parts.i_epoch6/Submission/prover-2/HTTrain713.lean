import Mathlib

/-! Universal bipartite patch template: length-three subdivision of the complete bipartite
graph, extended at every template vertex by private ternary-depth bushy trees. -/
namespace HTTrain713

inductive Core (b : ℕ)
| l (i : Fin b) | r (j : Fin b) | p (i j : Fin b) | w (i j : Fin b)
deriving DecidableEq, Fintype

inductive Twig (h : ℕ)
| root | one (i : Fin h) | two (i j : Fin h) | three (i j k : Fin h)
deriving DecidableEq, Fintype

abbrev Place (b h : ℕ) := Core b × Twig h

def Core.left {b} : Core b → Bool
| .l _ | .p _ _ => true
| _ => false

def Twig.even {h} : Twig h → Bool
| .root | .two _ _ => true
| _ => false

def left {b h} (v : Place b h) : Bool := v.1.left == v.2.even

/-- Column end to row end: r j, p i j, w i j, l i. -/
inductive CoreStep {b : ℕ} : Core b → Core b → Prop
| lw (i j) : CoreStep (.l i) (.w i j)
| pw (i j) : CoreStep (.p i j) (.w i j)
| pr (i j) : CoreStep (.p i j) (.r j)

inductive Next {h : ℕ} : Twig h → Twig h → Prop
| one (i) : Next .root (.one i)
| two (i j) : Next (.one i) (.two i j)
| three (i j k) : Next (.two i j) (.three i j k)

def step {b h} (l r : Place b h) : Prop :=
 (l.2 = .root ∧ r.2 = .root ∧ CoreStep l.1 r.1) ∨
 (l.1 = r.1 ∧ (Next l.2 r.2 ∨ Next r.2 l.2))

abbrev Row (b h : ℕ) := {q : Place b h // left q = true}
abbrev Col (b h : ℕ) := {q : Place b h // left q = false}

/-- A sorted realization in `G`, using the same actual mask on every template edge. -/
structure MaskCopy {b h : ℕ} {A B V : Type*} (S : A → B → Prop) (G : SimpleGraph V) where
  lo : Row b h × A → V
  ro : Col b h × B → V
  lo_inj : Function.Injective lo
  ro_inj : Function.Injective ro
  disjoint : ∀ p q, lo p ≠ ro q
  adjacent : ∀ l r i j, step l.val r.val → S i j → G.Adj (lo (l,i)) (ro (r,j))

end HTTrain713
