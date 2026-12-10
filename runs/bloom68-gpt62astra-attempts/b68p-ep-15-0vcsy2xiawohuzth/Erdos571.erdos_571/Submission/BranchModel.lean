import Mathlib

/-! Data shared by the counting and embedding arguments for the anchored subdivision. -/
noncomputable section
namespace Erdos571.Branch

open Finset SimpleGraph
abbrev Word (V : Type) (j : ℕ) := Fin (j+1) → V

def subWord {V : Type} {j : ℕ} (w : Word V j) (s l : ℕ) (h : s+l ≤ j) : Word V l :=
  fun i => w ⟨s+i.val, by have := i.isLt; omega⟩

def IsPath {V : Type} (G : SimpleGraph V) {j : ℕ} (w : Word V j) : Prop :=
  Function.Injective w ∧ ∀ i : Fin j, G.Adj (w i.castSucc) (w i.succ)

open scoped Classical in
def paths {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (Word V j) :=
  univ.filter (IsPath G)

open scoped Classical in
/-- A pair with many routes, for which any bounded set of vertices can be avoided in the interior. -/
def Rich {V : Type} [Fintype V] (G : SimpleGraph V) (j M : ℕ) (x y : V) : Prop :=
  M ≤ ((paths G j).filter (fun w => w 0 = x ∧ w (Fin.last j) = y)).card ∧
  ∀ Z : Finset V, Z.card ≤ M → ∃ w : Word V j, IsPath G w ∧ w 0 = x ∧ w (Fin.last j) = y ∧
    ∀ i : Fin (j+1), i.val ≠ 0 → i.val ≠ j → w i ∉ Z

/-- An ordered bipartite pattern, or its reverse, occurs across two given parts. -/
def Meets {P Q E X Y : Type} (l : E → P) (r : E → Q) (R : X → Y → Prop) : Prop :=
  (∃ u : P ↪ X, ∃ v : Q ↪ Y, ∀ e, R (u (l e)) (v (r e))) ∨
  (∃ u : P ↪ Y, ∃ v : Q ↪ X, ∀ e, R (v (r e)) (u (l e)))

/-- Upper bound for bipartite hosts, retaining consistency of the two parts. -/
def BiUpper {P Q E : Type} (l : E → P) (r : E → Q) (z : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (A : Finset (X × Y)),
    (C : ℝ) * ((Fintype.card X : ℝ) + Fintype.card Y)^z < A.card →
      Meets l r (fun x y => (x,y) ∈ A)

inductive BV (P Q E : Type) (h : ℕ) where
  | a | b | left (p : P) | right (q : Q) | mid (e : E) (i : Fin h)
deriving DecidableEq, Fintype

/-- Word on the path from a left branch vertex to a right branch vertex with `h` private interiors. -/
def route {P Q E : Type} {h : ℕ} (l : E → P) (r : E → Q) (e : E) : Word (BV P Q E h) (h+1) :=
  Fin.cons (.left (l e)) (Fin.snoc (fun i : Fin h => BV.mid e i) (.right (r e)))

/-- Branch-anchored subdivision embedding, with edge length `h+1`. -/
def Anchored {P Q E V : Type} (G : SimpleGraph V) (l : E → P) (r : E → Q) (h : ℕ) : Prop :=
  ∃ f : BV P Q E h ↪ V, (∀ p, G.Adj (f .a) (f (.left p))) ∧
    (∀ q, G.Adj (f .b) (f (.right q))) ∧
    ∀ e (i : Fin (h+1)), G.Adj (f (route l r e i.castSucc)) (f (route l r e i.succ))

/-- Vertices of a fan with `n` children and `n` tails of length `h` per child. -/
inductive FV (n h : ℕ) where
  | apex | child (i : Fin n) | arm (i b : Fin n) (z : Fin h)
deriving DecidableEq, Fintype

def tailRoute {n h : ℕ} (i b : Fin n) : Word (FV n h) h := Fin.cons (.child i) (FV.arm i b)

/-- A fan avoiding a specified set throughout; for zero-length tails the children are terminals. -/
def HasFan {V : Type} (G : SimpleGraph V) (n h : ℕ) (U Z : Finset V) : Prop :=
  ∃ f : FV n h ↪ V, (∀ v, f v ∉ Z) ∧ (∀ i, G.Adj (f .apex) (f (.child i))) ∧
    (∀ i b (z : Fin h), G.Adj (f (tailRoute i b z.castSucc)) (f (tailRoute i b z.succ))) ∧
    ∀ i b, f (tailRoute i b (Fin.last h)) ∈ U

def degree {V : Type} (G : SimpleGraph V) (v : V) : ℕ := Nat.card (G.neighborSet v)

def Bounded {V : Type} (G : SimpleGraph V) (D : ℕ) : Prop := ∀ v, degree G v ≤ D

def Near {V : Type} (G : SimpleGraph V) (K D : ℕ) : Prop :=
  Bounded G D ∧ ∀ v, D ≤ K * degree G v

def Reservoir {V : Type} [Fintype V] (G : SimpleGraph V) (j s M c D : ℕ) : Prop :=
  ∃ (v : V) (S U : Finset V), s ≤ S.card ∧ (∀ x ∈ S, G.Adj v x) ∧
    Disjoint S U ∧ v ∉ U ∧ D^(j-1) ≤ c*U.card ∧ ∀ x ∈ S, ∀ y ∈ U, Rich G j M x y

def tipL {V : Type} {h : ℕ} (w : Word V (h+3)) := w ⟨1, by omega⟩
def tipR {V : Type} {h : ℕ} (w : Word V (h+3)) := w ⟨h+2, by omega⟩
def inside {V : Type} {h : ℕ} (w : Word V (h+3)) (i : Fin h) := w ⟨i.val+2, by have := i.isLt; omega⟩

open scoped Classical in
def Links {V : Type} [Fintype V] (G : SimpleGraph V) (h B D : ℕ) : Prop :=
  ∃ (a b : V) (W : Finset (Word V (h+3))),
    (∀ w ∈ W, IsPath G w ∧ w 0 = a ∧ w (Fin.last (h+3)) = b) ∧
    (∀ x y, (W.filter fun w => tipL w = x ∧ tipR w = y).card ≤ B) ∧
    (∀ i z, (W.filter fun w => inside w i = z).card ≤ B) ∧
    D^(h+3) ≤ B * Fintype.card V * W.card

end Erdos571.Branch
