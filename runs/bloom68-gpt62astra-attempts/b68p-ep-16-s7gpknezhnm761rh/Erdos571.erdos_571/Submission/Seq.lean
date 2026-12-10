import Submission.Cap

/-! Finite vertex sequences, with length indexed by the number of edges. -/
namespace E571

abbrev Seq (X : Type) (l : ℕ) := Fin (l+1) → X
namespace Seq
variable {X : Type} {l : ℕ}
def path (G : SimpleGraph X) (p : Seq X l) : Prop :=
  Function.Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def slice (p : Seq X l) (j m : ℕ) (hj : j+m ≤ l) : Seq X m :=
  fun i => p ⟨j+i.val, by omega⟩

def first (p : Seq X l) := p 0
def last (p : Seq X l) := p (Fin.last l)

open scoped Classical in
noncomputable def paths [Fintype X] (G : SimpleGraph X) (l : ℕ) : Finset (Seq X l) :=
  Finset.univ.filter (path G)

def cut {m : ℕ} (T : Finset (Seq X l)) (j : ℕ) (hj : j+m ≤ l) [DecidableEq X] : Finset (Seq X m) :=
  T.image (fun p => slice p j m hj)

open scoped Classical in
noncomputable def fiber (T : Finset (Seq X l)) (x y : X) := T.filter (fun p => first p = x ∧ last p = y)

def Thin (T : Finset (Seq X l)) (B : ℕ) := ∀ x y, (fiber T x y).card ≤ B

open scoped Classical in
def ThinCuts (T : Finset (Seq X l)) (L B : ℕ) :=
  ∀ j m (hj : j+m ≤ l), 1 ≤ m → m ≤ L → Thin (cut (m := m) T j hj) B

open scoped Classical in
noncomputable def heavy (T : Finset (Seq X l)) (B : ℕ) :=
  T.filter (fun p => B < (fiber T (first p) (last p)).card)

end Seq

/- Almost-regular host parameters. -/
open scoped Classical in
def Degrees {X : Type} [Fintype X] (G : SimpleGraph X) (d D : ℕ) :=
  ∀ x, d ≤ G.degree x ∧ G.degree x ≤ D

end E571
