import FormalConjecturesUtil

/-! # Incidence pattern for the cap counterexample -/

namespace Cap713
open SimpleGraph

/-- Ordinary bipartite incidence graph of a specified row--column relation. -/
def inc {R C : Type*} (E : R → C → Prop) : SimpleGraph (R ⊕ C) where
  Adj
    | .inl r, .inr c | .inr c, .inl r => E r c
    | _, _ => False
  symm := ⟨by rintro (r|c) (s|t) <;> simp⟩
  loopless := ⟨by rintro (r|c) <;> simp⟩

/-- Point labels A through G on each non-Fano block. -/
def block : Fin 9 → Finset (Fin 7) := ![{0,1,4}, {2,3,4}, {0,2,5}, {1,3,5},
  {0,3,6}, {1,2,6}, {4,5}, {5,6}, {6,4}]

def N : SimpleGraph (Fin 7 ⊕ Fin 9) := inc (fun p L ↦ p ∈ block L)

abbrev s : ℕ := 3572
abbrev t : ℕ := 28*s-1
abbrev Pos := Fin 7 × Fin (4*s)
abbrev Tie := Fin 7 × Fin (4*s-1)
abbrev Pair := {z : Fin 7 × Fin 7 // z.1 < z.2}

def lo (e : Tie) : Pos := (e.1, e.2.castSucc)
def hi (e : Tie) : Pos := (e.1, e.2.succ)

def fstPos (z : Pair) : Pos := (z.1.1, ⟨2*(6+z.1.2.val), by have := z.1.2.isLt; unfold s; omega⟩)
def sndPos (z : Pair) : Pos := (z.1.2, ⟨2*(6+z.1.1.val)+1, by have := z.1.1.isLt; unfold s; omega⟩)

def mult (z : Pair) : ℕ := if 4 ≤ z.1.1 then 14*s else 7*s

def starPos (j : Fin 6) (p : Fin 7) : Pos := (p, ⟨2*j.val, by have := j.isLt; unfold s; omega⟩)

inductive Row where
  | pt (v : Pos)
  | aux (e : Tie)
  deriving DecidableEq, Fintype

inductive Col where
  | star (j : Fin 6)
  | pair (z : Pair) (u : Fin (mult z))
  | full (e : Tie)
  | pure (e : Tie) (u : Fin (t-1))
  | left (e : Tie)
  | right (e : Tie)
  deriving DecidableEq, Fintype

/-- Obligatory incidences; there are no constraints on nonedges in the host. -/
def req : Row → Col → Prop
  | .pt v, .star j => v.1 ∈ block ⟨j.val, by omega⟩ ∧ v = starPos j v.1
  | .pt v, .pair z _ => v = fstPos z ∨ v = sndPos z
  | .pt v, .full e | .pt v, .pure e _ => v = lo e ∨ v = hi e
  | .pt v, .left e => v = lo e
  | .pt v, .right e => v = hi e
  | .aux a, .full e | .aux a, .left e | .aux a, .right e => a = e
  | _, _ => False

def H : SimpleGraph (Row ⊕ Col) := inc req

/-- Independent `t`-fold blowup; edge-membership depends on sites only. -/
def blow {V : Type*} (X : SimpleGraph V) : SimpleGraph (V × Fin t) := X.comap Prod.fst

lemma inc_isBipartite {R C : Type*} (E : R → C → Prop) : (inc E).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (r|c) (s|d) h <;> simp_all [inc]

end Cap713
