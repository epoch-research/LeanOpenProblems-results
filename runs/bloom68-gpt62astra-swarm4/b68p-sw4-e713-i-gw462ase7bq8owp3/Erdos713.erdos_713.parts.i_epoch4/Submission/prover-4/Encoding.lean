import FormalConjecturesUtil

/-! # Split-Fano incidence and the spaced-port graph -/

open SimpleGraph Finset
open scoped Classical
namespace E713

/-- An ordinary bipartite graph from a rectangular incidence relation. -/
def biGraph {P L : Type*} (inc : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l => inc p l
    | .inr l, .inl p => inc p l
    | _, _ => False
  symm.symm := by rintro (_|_) (_|_) <;> simp_all
  loopless.irrefl := by rintro (_|_) <;> exact id

theorem biGraph_bipartite {P L : Type*} (inc : P → L → Prop) : (biGraph inc).IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ (1 : Fin 2)), ?_⟩⟩
  rintro (p|l) (q|r) h <;> first | exact h.elim | exact (by decide : (0:Fin 2) ≠ 1) | exact (by decide : (1:Fin 2) ≠ 0)

/-- Line at infinity, two rows, two columns, common diagonal, two split diagonals (in order).
Point labels are X,Y,D,11,12,21,22, respectively. -/
def linesOf : Fin 7 → List (Fin 8) :=
  ![[0,1,2],[0,3,4],[0,5,6,7],[1,3,5],[1,4,6],[2,3,7],[2,4,5]]

def incB (p : Fin 7) (l : Fin 8) : Prop := l ∈ linesOf p
instance : DecidableRel incB := fun p l ↦ inferInstanceAs (Decidable (l ∈ linesOf p))

abbrev BV := Fin 7 ⊕ Fin 8
abbrev B : SimpleGraph BV := biGraph incB

/-- The `i`th incidence at a point uses port `2*i` (zero-based). -/
def portAt (p : Fin 7) (l : Fin 8) : Fin 8 := ⟨2 * ((linesOf p).idxOf l % 4), by omega⟩
abbrev Link := Fin 7 × Fin 7
abbrev Rt := Fin 8 ⊕ Link
inductive JP
  | port (p : Fin 7) (a : Fin 8)
  | hub (r : Rt)
  | bookA (r : Rt) (i : Fin 14)
  deriving DecidableEq, Fintype
inductive JL
  | old (l : Fin 8)
  | first (e : Link)
  | second (e : Link)
  | bookB (r : Rt) (i : Fin 14)
  deriving DecidableEq, Fintype
abbrev JV := JP ⊕ JL

def rootLine : Rt → JL := Sum.elim JL.old JL.first

def atLink (e : Link) (p : Fin 7) (a : Fin 8) : Prop :=
  p = e.1 ∧ (a = e.2.castSucc ∨ a = e.2.succ)

def incJ : JP → JL → Prop
  | .port p a, .old l => incB p l ∧ a = portAt p l
  | .port p a, .first e | .port p a, .second e => atLink e p a
  | .hub r, .bookB s _ => r = s
  | .hub r, l => rootLine r = l
  | .bookA r i, .bookB s j => r = s ∧ i = j
  | .bookA r _, l => rootLine r = l
  | _, _ => False

abbrev J : SimpleGraph JV := biGraph incJ

/-- `eightClone F` has eight independent copies of each vertex, with full blocks at edges. -/
abbrev eightClone {V : Type*} (F : SimpleGraph V) : SimpleGraph (V × Fin 8) := F.comap Prod.fst

/-- A graph in which each pair of distinct vertices has at most one common neighbor. -/
def SqFree {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d : V⦄, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d a → a = c ∨ b = d

end E713
