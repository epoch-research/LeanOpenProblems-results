import Submission.EG184.Paths
import Submission.EG184.Cost

/-! # Boundary segments and the edge accounting interface -/
namespace EG184
open SimpleGraph
open scoped Classical

abbrev Segment (V : Type*) := Research184.PathPartition.Piece (⊤ : SimpleGraph V)

/-- A cyclically ordered batch of disjoint nontrivial main segments to be joined.
The length-two condition rules out digons even for a batch of one segment. -/
structure Job (V : Type*) where
  segs : List (Segment V)
  ne : segs ≠ []
  long : ∀ a ∈ segs, 2 ≤ a.walk.length
  simple : (segs.flatMap fun a ↦ a.walk.support).Nodup

variable {V W : Type*}

def Job.edges (j : Job V) : Multiset (Sym2 V) :=
  (j.segs : Multiset (Segment V)).bind Research184.PathPartition.Piece.edges

def Job.ends (j : Job V) : Multiset V :=
  (j.segs : Multiset (Segment V)).bind (fun a ↦ {a.start} + {a.finish})

def Job.Fits (j : Job V) (s : Finset V) : Prop :=
  ∀ a ∈ j.segs, a.start ∈ s ∧ a.finish ∈ s ∧
    ∀ v ∈ a.walk.support, v ∈ s → v = a.start ∨ v = a.finish

def jobEdges (l : List (Job V)) : Multiset (Sym2 V) := (l : Multiset (Job V)).bind Job.edges
def jobEnds (l : List (Job V)) : Multiset V := (l : Multiset (Job V)).bind Job.ends
def jobSize (l : List (Job V)) : ℕ := (l.map fun j ↦ j.segs.length).sum

/-- Core box: the edges on `p` with at least one endpoint in `s`. -/
def box (G : SimpleGraph V) (s p : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ p ∧ y ∈ p ∧ (x ∈ s ∨ y ∈ s)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- A proxy for unpaired edges. `none` is adjacent once to every tagged vertex. -/
def proxy (H : SimpleGraph W) (a : W → Option V) : SimpleGraph (Option W) where
  Adj
    | none, none => False
    | none, some x | some x, none => (a x).isSome
    | some x, some y => H.Adj x y
  symm := ⟨by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|x); exact id; exact fun e ↦ e.ne rfl⟩

def tagList [Fintype W] (a : W → Option V) : Multiset V := Finset.univ.val.filterMap a

def tagEdges [Fintype W] (f : W → V) (a : W → Option V) : Multiset (Sym2 V) :=
  Finset.univ.val.filterMap (fun w ↦ (a w).map (fun x ↦ s(x, f w)))

end EG184
