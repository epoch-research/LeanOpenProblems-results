import Submission.NonFano.Pattern

namespace NonFano
open SimpleGraph

def clone {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Fin k) := G.comap Prod.fst
@[simp] lemma clone_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y : V × Fin k} :
  (clone G k).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

namespace Gadget
abbrev P := Fin 8
abbrev L := Fin 7
abbrev F := {i : P × L // flag i.1 i.2}
def leftPt : L → P := ![0,0,0,1,2,2,3]
def rightPt : L → P := ![1,4,6,4,4,5,5]
theorem leftFlag (l : L) : flag (leftPt l) l := by decide +revert
theorem rightFlag (l : L) : flag (rightPt l) l := by decide +revert
theorem pts_ne (l : L) : leftPt l ≠ rightPt l := by decide +revert
def rightF (l : L) : F := ⟨(rightPt l,l), rightFlag l⟩

inductive Leaf where
| red (p : P) (i : Fin 2)
| blue (p : P) (i j : Fin 2)
| flag (f : F)
deriving DecidableEq, Fintype

inductive Center where
| atom (p : P) (i : Fin 2)
| line (l : L)
deriving DecidableEq, Fintype

def parent : Leaf → Center
| .red p i | .blue p i _ => .atom p i
| .flag f => .line f.val.2

def owner : Leaf → P
| .red p _ | .blue p _ _ => p
| .flag f => f.val.1

inductive Demand where
| alias (p : P) (i j b : Fin 2) -- red p i to blue p j b
| tie (f : F) (i : Fin 2) -- red of f's semantic point to f
| cross (l : L) -- red of leftPt to flag of rightPt
 deriving DecidableEq, Fintype

def Demand.start : Demand → Leaf
| .alias p i _ _ => .red p i
| .tie f i => .red f.val.1 i
| .cross l => .red (leftPt l) 0

def Demand.stop : Demand → Leaf
| .alias p _ j b => .blue p j b
| .tie f _ => .flag f
| .cross l => .flag (rightF l)

def Demand.size : Demand → ℕ
| .alias _ i j b => if i = j ∧ b = 1 then 4 else 5
| _ => 5

abbrev Priv := (d : Demand) × Fin d.size
abbrev Vertex := Leaf ⊕ (Center ⊕ Priv)
abbrev leaf (l : Leaf) : Vertex := .inl l
abbrev center (c : Center) : Vertex := .inr (.inl c)
abbrev priv (d : Demand) (q : Fin d.size) : Vertex := .inr (.inr ⟨d,q⟩)

def incidence (x : Leaf) : Center ⊕ Priv → Prop
| .inl c => parent x = c
| .inr p => x = p.1.start ∨ x = p.1.stop

def graph : SimpleGraph Vertex where
  Adj x y := match x,y with
    | .inl x, .inr y | .inr y,.inl x => incidence x y
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> simp⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

theorem adj_parent (x : Leaf) : graph.Adj (leaf x) (center (parent x)) := rfl
theorem adj_start (d : Demand) (j : Fin d.size) : graph.Adj (leaf d.start) (priv d j) := Or.inl rfl
theorem adj_stop (d : Demand) (j : Fin d.size) : graph.Adj (leaf d.stop) (priv d j) := Or.inr rfl

lemma copy_of_labels {V : Type*} (G : SimpleGraph V) (f : Vertex ↪ V)
  (hs : ∀ x : Leaf, G.Adj (f (leaf x)) (f (center (parent x))))
  (hp : ∀ (d : Demand) (j : Fin d.size), G.Adj (f (leaf d.start)) (f (priv d j)) ∧
      G.Adj (f (leaf d.stop)) (f (priv d j))) : graph ⊑ G := by
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  have hx {x : Leaf} {y : Center ⊕ Priv} (h : incidence x y) :
      G.Adj (f (.inl x)) (f (.inr y)) := by
    rcases y with c|⟨d,j⟩
    · exact (show parent x = c from h) ▸ hs x
    · rcases (show x = d.start ∨ x = d.stop from h) with rfl|rfl
      · exact (hp d j).1
      · exact (hp d j).2
  intro x y h
  cases x <;> cases y
  · exact False.elim h
  · exact hx h
  · exact (hx h).symm
  · exact False.elim h

end Gadget
end NonFano
