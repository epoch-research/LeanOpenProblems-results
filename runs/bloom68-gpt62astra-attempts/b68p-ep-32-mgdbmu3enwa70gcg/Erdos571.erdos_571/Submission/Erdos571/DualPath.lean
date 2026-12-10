import Submission.Erdos571.DualAPI

/-! Finite walk and cut interfaces. A window at parameter `s` has `s+3` edges,
of which the first and last are pole edges. -/
namespace E571Work.Dual
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type}
abbrev Route (V : Type) (k : ℕ) := Fin (k+1) → V
def adjRoute (H : Host V M) {k : ℕ} (p : Route V k) := ∀ i : Fin k, H.G.Adj (p i.castSucc) (p i.succ)
def lab (H : Host V M) {k : ℕ} (p : Route V k) (i : Fin k) := H.marks (p i.castSucc) (p i.succ)
def goodRoute (H : Host V M) {k : ℕ} (p : Route V k) :=
  adjRoute H p ∧ Injective p ∧ Pairwise (fun i j ↦ Disjoint (lab H p i) (lab H p j))

def routes [Fintype V] (H : Host V M) (k : ℕ) (x y : V) : Finset (Route V k) :=
  univ.filter (fun p ↦ adjRoute H p ∧ p 0 = x ∧ p (Fin.last k) = y)

def μ [Fintype V] (H : Host V M) (k : ℕ) (x y : V) : ℝ := (routes H k x y).card

def μmark [Fintype V] (H : Host V M) (k : ℕ) (i : Fin k) (x y : V) (c : M) : ℝ :=
  ((routes H k x y).filter (fun p ↦ c ∈ lab H p i)).card

abbrev Window (V : Type) (s : ℕ) := Route V (s+3)
namespace Window
variable {s : ℕ}
def left (p : Window V s) := p 1
def right (p : Window V s) := p (Fin.last (s+2)).castSucc
def inner (p : Window V s) (i : Fin s) := p ⟨i.val+2,by omega⟩
def central (p : Window V s) (i : Fin (s+2)) := p ⟨i.val+1,by omega⟩
def coreMarks (H : Host V M) (p : Window V s) : Finset (V ⊕ M) :=
  (univ.image (fun i ↦ Sum.inl (inner p i))) ∪
    univ.biUnion (fun i : Fin (s+1) ↦ (H.marks (central p i.castSucc) (central p i.succ)).image Sum.inr)
end Window

structure Cut {s : ℕ} (H : Host V M) (P Q : V) (L : ℕ) (X : Finset (Window V s)) : Prop where
  start : ∀ p ∈ X, p 0 = P
  stop : ∀ p ∈ X, p (Fin.last (s+3)) = Q
  side : H.side P = true
  good : ∀ p ∈ X, goodRoute H p
  mult : ∀ x y, (X.filter (fun p ↦ Window.left p = x ∧ Window.right p = y)).card ≤ L
  loadL : ∀ x c, (X.filter (fun p ↦ Window.left p = x ∧ c ∈ Window.coreMarks H p)).card ≤ L
  loadR : ∀ y c, (X.filter (fun p ↦ Window.right p = y ∧ c ∈ Window.coreMarks H p)).card ≤ L

/-- Two halves of a simple mark-clean cycle. The second is read in reverse. -/
def compatible (H : Host V M) {k : ℕ} (p q : Route V k) : Prop :=
  goodRoute H p ∧ goodRoute H q ∧
  (∀ i j : Fin (k+1), p i = q j → (i = 0 ∧ j = 0) ∨ (i = Fin.last k ∧ j = Fin.last k)) ∧
  ∀ i j : Fin k, Disjoint (lab H p i) (lab H q j)

def badPairs [Fintype V] (H : Host V M) (k : ℕ) (x y : V) : ℝ :=
  (((routes H k x y) ×ˢ (routes H k x y)).filter (fun pq ↦ ¬compatible H pq.1 pq.2)).card
end
end E571Work.Dual
