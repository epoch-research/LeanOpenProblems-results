import Submission.lower_Template

/-!
# Edge-indexed pinned subdivisions of positive clean powers

A `Pattern` records a finite rooted template with consistently oriented edges.
The full pinned graph below has two poles and a separate `(s+1)`-edge chain for
every listed edge of the `h`-th power. Poles in the full graph may be attached
even to old roots; they are omitted there in the rooted successor template.
-/

namespace Erdos571.PinCore

open LowerTemplate SimpleGraph
open scoped Sym2

/-- A connected two-color template, including a variable of each color. -/
structure Pattern (r a b : ℕ) where
  T : Template r a b
  color : Fin r ⊕ Fin a → Bool
  left_false : ∀ j, color (T.left j) = false
  right_true : ∀ j, color (T.right j) = true
  both : ∀ t : Bool, ∃ w : Fin a, color (.inr w) = t
  connected : ∀ h : ℕ, 0 < h → (T.power h).Connected

/-- Full pinned graph: left/right poles, original vertices, individual path interiors.
The middle coordinate `s` is the number of new interiors per edge. -/
abbrev PNode (r a b s h : ℕ) := Bool ⊕ Node r a h ⊕ ((Fin h × Fin b) × Fin s)

/-- Embed the base vertex into the full pinned graph's original-vertex block. -/
def orig {r a b s h : ℕ} (v : Node r a h) : PNode r a b s h := .inr (.inl v)

/-- Ordered position in the path assigned to edge `t` of copy `i`. -/
def chain {r a b h : ℕ} (T : Template r a b) (s : ℕ) (i : Fin h) (t : Fin b) :
    Fin (s+2) → PNode r a b s h :=
  Fin.cases (orig (lift i (T.left t))) <|
    Fin.lastCases (orig (lift i (T.right t))) (fun j : Fin s ↦ .inr (.inr ((i,t),j)))

@[simp] lemma chain_zero {r a b h : ℕ} (T : Template r a b) (s : ℕ) (i : Fin h) (t : Fin b) :
    chain T s i t 0 = orig (lift i (T.left t)) := by simp [chain]

@[simp] lemma chain_last {r a b h : ℕ} (T : Template r a b) (s : ℕ) (i : Fin h) (t : Fin b) :
    chain T s i t (Fin.last (s+1)) = orig (lift i (T.right t)) := by
  change chain T s i t (Fin.last s).succ = _
  rw [chain, Fin.cases_succ, Fin.lastCases_last]

@[simp] lemma chain_interior {r a b h : ℕ} (T : Template r a b) (s : ℕ) (i : Fin h) (t : Fin b)
    (j : Fin s) : chain T s i t j.castSucc.succ = .inr (.inr ((i,t),j)) := by simp [chain]

/-- A prescribed walk along the path or between a pole and one old vertex. -/
inductive Forward {r a b : ℕ} (I : Pattern r a b) (s h : ℕ) : PNode r a b s h → PNode r a b s h → Prop
  | step (i : Fin h) (t : Fin b) (j : Fin (s+1)) :
      Forward I s h (chain I.T s i t j.castSucc) (chain I.T s i t j.succ)
  | pole (v : Node r a h) : Forward I s h (.inl (I.color (project v))) (orig v)

/-- The full two-pin augmentation, with looplessness enforced in the definition. -/
def full {r a b : ℕ} (I : Pattern r a b) (s h : ℕ) : SimpleGraph (PNode r a b s h) where
  Adj x y := x ≠ y ∧ (Forward I s h x y ∨ Forward I s h y x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Uniform-in-order Turán upper for a fixed forbidden graph. -/
def Upper {V : Type*} (F : SimpleGraph V) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n:ℝ) ^ (1+β)

/-- The upper operation needed by the rational induction. -/
def PinEstimate : Prop :=
  ∀ {r a b : ℕ} (I : Pattern r a b) (s h : ℕ) (_hh : 0 < h) (β : ℝ),
    0 ≤ β → β < 1 → Upper (I.T.power h) β → Upper (full I s h) ((1:ℝ)/(s+2-β))

end Erdos571.PinCore
