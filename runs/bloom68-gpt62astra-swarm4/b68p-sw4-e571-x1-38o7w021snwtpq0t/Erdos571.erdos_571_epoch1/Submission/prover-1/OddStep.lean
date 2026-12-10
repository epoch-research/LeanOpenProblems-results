import Submission.ShortPath
/-! Common local output for odd `k`, even `j`. Route all stubs **from the opposite R shore**
  toward rich tips on the active L shore. Every rich hop will be chosen in the final graph after
  all endpoint, tooth, and tail labels have been assigned. -/
namespace Erdos571.OddStep
open Finset SimpleGraph Function
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V}
/-- Global right-to-left orientation of each shadow edge. -/
abbrev Arm (q : ℕ) := Unit ⊕ (Unit ⊕ Fin q)
abbrev Place (t q : ℕ) := Fin (t+1) ⊕ (Fin (t+1) ⊕ Fin q)
def rTooth {t q : ℕ} : Place t q := .inl 0
def rRep {t q : ℕ} (i : Fin t) : Place t q := .inl i.succ
def lTooth {t q : ℕ} : Place t q := .inr (.inl 0)
def lRep {t q : ℕ} (i : Fin t) : Place t q := .inr (.inl i.succ)
def leaf {t q : ℕ} (i : Fin q) : Place t q := .inr (.inr i)
def dest {q t : ℕ} (parent : Fin t → V) (lab : Place t q → V) (i : Fin t) : Arm q → V
  | .inl _ => parent i
  | .inr (.inl _) => lab (lRep i)
  | .inr (.inr a) => lab (leaf a)
/-- Disjointness budget for a family of oriented R stubs, possibly sharing starting points.
`W` contains all old vertices (including all parent images), `lab` enumerates all new labels.
No positive coordinate in a stub may collide with *either*, including all labels in other layers. -/
structure Trails {X E : Type*} (G : SimpleGraph V) (r : ℕ) (W : Finset V) (lab : X → V) (src : E → V) where
  path : E → SP.Path G r
  start : ∀ e, (path e).start = src e
  fresh : ∀ e i, 0 < i.val → (path e).val i ∉ W
  off : ∀ e i, 0 < i.val → ∀ b, (path e).val i ≠ lab b
  sep : ∀ ⦃e f⦄, e ≠ f → ∀ i i', 0 < i.val → 0 < i'.val → (path e).val i ≠ (path f).val i'
/-- The R spine star, its forward correctly oriented L state and its q naked L children.
All rich hypotheses oriented active-source→stub-tip. -/
structure Pair (G : SimpleGraph V) (shore W : Finset V) {t : ℕ} (parent : Fin t → V)
    (R : V → V → Prop) (r q : ℕ) where
  lab : Place t q ↪ V
  fresh : ∀ b, lab b ∉ W
  right : ∀ i, G.Adj (lab rTooth) (lab (rRep i))
  left : ∀ i, G.Adj (lab lTooth) (lab (lRep i))
  phase : ∀ i, lab (lRep i) ∈ shore
  trails : Trails G r W lab (fun (z : Fin t × Arm q) ↦ lab (rRep z.1))
  red : ∀ z, R (dest parent lab z.1 z.2) (trails.path z).finish
/-- One new naked R child attached to every retained layer of the active L parent. -/
structure Naked (G : SimpleGraph V) (W : Finset V) {t : ℕ} (parent : Fin t → V)
    (R : V → V → Prop) (r : ℕ) where
  child : V
  fresh : child ∉ W
  trails : Trails G r W (fun _ : Unit ↦ child) (fun _ : Fin t ↦ child)
  red : ∀ i, R (parent i) (trails.path i).finish
/-- Buffered k=2j-1 step. The private R vertices get actual tooth `lab (.inl 0)`.
Forward suffixes (middle summand of `Arm`) end at pairwise distinct tips adjacent to `hub`.
`hub` is an auxiliary, allowed to coincide with an old true tooth when j=2; it must not be
hidden in a *new* trail or label. `shore` certifies that the buffered tips form a usable stem set. -/
structure Buffer (G : SimpleGraph V) (shore W : Finset V) {t : ℕ} (parent : Fin t → V)
    (R : V → V → Prop) (r q : ℕ) where
  lab : (Fin (t+1) ⊕ Fin q) ↪ V
  fresh : ∀ b, lab b ∉ W
  right : ∀ i : Fin t, G.Adj (lab (.inl 0)) (lab (.inl i.succ))
  trails : Trails G r W lab (fun (z : Fin t × Arm q) ↦ lab (.inl z.1.succ))
  hub : V
  hub_adj : ∀ i : Fin t, G.Adj hub (trails.path (i,.inr (.inl ()))).finish
  phase : ∀ i : Fin t, (trails.path (i,.inr (.inl ()))).finish ∈ shore
  red_parent : ∀ i : Fin t, R (parent i) (trails.path (i,.inl ())).finish
  red_leaf : ∀ (i : Fin t) b, R (lab (.inr b)) (trails.path (i,.inr (.inr b))).finish
/-- Reserved for the unbuffering exact-j step: shared fresh true L tooth and m true L images,
linked to the appropriate buffered tips via j-rich promises. -/
structure FreshStar (G : SimpleGraph V) (shore W : Finset V) {t : ℕ} (parent : Fin t → V)
    (R : V → V → Prop) where
  lab : Fin (t+1) ↪ V
  fresh : ∀ b, lab b ∉ W
  left : ∀ i : Fin t, G.Adj (lab 0) (lab i.succ)
  phase : ∀ i : Fin t, lab i.succ ∈ shore
  red : ∀ i : Fin t, R (parent i) (lab i.succ)
end
end Erdos571.OddStep
