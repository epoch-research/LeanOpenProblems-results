import Submission.ReadyDefs

/-! # Bookkeeping graphs for boundary cleaning. -/
namespace EG184.Prep
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of G crossing the indicated pair in either direction. -/
def slice (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ S ∧ y ∈ T) ∨ (y ∈ S ∧ x ∈ T))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Remove the edges between the core and the heavy outsiders. -/
def afterHeavy (G : SimpleGraph V) (C H : Finset V) := G \ slice G C H

/-- Remaining boundary after the heavy-outsider payment. -/
def boundaryGraph (G : SimpleGraph V) (C H : Finset V) := slice (afterHeavy G C H) (Cᶜ \ H) C

/-- Remaining graph after paying heavy, long, separator-outside and boundary-inside edges. -/
def cleaned (G : SimpleGraph V) (C H : Finset V) (F : SimpleGraph V) (X K : Finset V) :=
  let J := afterHeavy G C H \ (boundaryGraph G C H \ F)
  let U := J \ slice J C (X \ C)
  U \ slice U K (C \ K)

/-- Marked vertices at which too many exterior terminals could occur. -/
noncomputable def overloaded (F : SimpleGraph V) (C : Finset V) (t : ℕ) :=
  C.filter (fun x => C.card < t^20 * (Cᶜ.filter (F.Adj x)).card)

end EG184.Prep
