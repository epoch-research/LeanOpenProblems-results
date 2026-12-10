import Submission.EGBase

/-! # Incidence lists for cycle packing across a vertex cover -/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- Edge pairs indexed by the row at which they join. -/
def inventory (R : Finset V) (M : V → Finset (Sym2 V)) : Finset (V × Sym2 V) :=
  R.biUnion (fun r ↦ (M r).image (fun p ↦ (r,p)))

@[simp] theorem mem_inventory {R : Finset V} {M : V → Finset (Sym2 V)} {r : V} {p : Sym2 V} :
    (r,p) ∈ inventory R M ↔ r ∈ R ∧ p ∈ M r := by simp [inventory]

/-- The actual graph edges of a segment, given its middle vertex and endpoints. -/
def legs (a : V × Sym2 V) : Finset (Sym2 V) := a.2.toFinset.image (fun y ↦ s(a.1,y))

def star (r : V) (U : Finset V) : Finset (Sym2 V) := U.image (fun y ↦ s(r,y))

/-- Abstract projected matching with all vertices of `U` used exactly once. -/
structure On (U : Finset V) (M : Finset (Sym2 V)) : Prop where
  cover : M.biUnion Sym2.toFinset = U
  separate : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset

/-- Incidences assigned to one projected cycle by a row-valued injection. -/
def selection (C : Finset (Sym2 V)) (f : Sym2 V → V) : Finset (V × Sym2 V) :=
  C.image (fun p ↦ (f p,p))

end EG.SC
