import Submission.Erdos713.BoolNetCommon

/-! Combinatorial grids in a symmetric incidence relation. -/
namespace Erdos713.BoolNet
open scoped Classical
universe u
variable {X : Type u}

def HasStrongFailure (Q : SimpleGraph X) : Prop :=
  ∃ p : FPoint → X, ∃ l : FLine → X, Function.Injective (Sum.elim p l) ∧
    ∀ i j, Inc i j → Q.Adj (p i) (l j)

structure Seed (Q : SimpleGraph X) where
  inf : X
  v : X
  h : X
  d : X
  Iv : Q.Adj v inf
  Ih : Q.Adj h inf
  Id : Q.Adj d inf
  neVH : v ≠ h
  neVD : v ≠ d
  neHD : h ≠ d

variable (Q : SimpleGraph X)
noncomputable def N [Fintype X] (x : X) : Finset X := Finset.univ.filter (Q.Adj x)
noncomputable def pencil [Fintype X] (dir i : X) : Finset X := (N Q dir).erase i

def UniqueAt (a b w : X) : Prop := Q.Adj a w ∧ Q.Adj b w ∧ ∀ w', Q.Adj a w' → Q.Adj b w' → w' = w

structure Clean (s : Seed Q) (r c z t : X) : Prop where
  rv : UniqueAt Q s.inf r s.v
  ch : UniqueAt Q s.inf c s.h
  td : UniqueAt Q s.inf t s.d
  meet : UniqueAt Q r c z
  rt : UniqueAt Q r t z
  ct : UniqueAt Q c t z
  vz : UniqueAt Q s.v z r
  hz : UniqueAt Q s.h z c
  dz : UniqueAt Q s.d z t

noncomputable def gaps [Fintype X] (s : Seed Q) : Finset (X × X) :=
  ((pencil Q s.v s.inf).product (pencil Q s.h s.inf)).filter fun rc =>
     ¬ ∃ z t, Clean Q s rc.1 rc.2 z t

noncomputable def Dg [Fintype X] (x : X) : ℕ := (N Q x).card
noncomputable def CoDg [Fintype X] (x y : X) : ℕ := ((N Q x) ∩ (N Q y)).card
noncomputable def defect [Fintype X] : ℝ :=
  ∑ x : X, ∑ y : X, if x=y then 0 else |(CoDg Q x y : ℝ) - 1|

end Erdos713.BoolNet
