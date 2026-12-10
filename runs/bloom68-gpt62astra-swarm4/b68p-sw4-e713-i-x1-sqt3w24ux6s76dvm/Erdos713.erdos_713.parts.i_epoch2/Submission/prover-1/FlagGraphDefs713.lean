import FormalConjecturesUtil

/-! # A single forbidden graph constructed by guarded flag paths -/
namespace FlagGraph713
open Finset SimpleGraph

/-- Bipartite incidence graph of a relation. -/
def bip {P L : Type*} (R : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj u v := match u,v with
    | .inl p,.inr l | .inr l,.inl p => R p l
    | _,_ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> simp⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

/-- A complete independent `r`-fold blowup. -/
def blow {V : Type*} (D : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) := D.comap Prod.fst

/-- Guard every line of `R` by a private square book of `s` pages. The additional point labels
are a spine endpoint (`none`) and one per page. -/
abbrev GP (P L : Type*) (s : ℕ) := P ⊕ L × Option (Fin s)
abbrev GLine (L : Type*) (s : ℕ) := L ⊕ L × Fin s

def gRel {P L : Type*} (R : P → L → Prop) (s : ℕ) : GP P L s → GLine L s → Prop
  | .inl p,.inl l => R p l
  | .inr (g,_),.inl l => g = l
  | .inr (g,none),.inr (l,_) => g = l
  | .inr (g,some a),.inr (l,b) => g = l ∧ a=b
  | _,_ => False

abbrev guarded {P L : Type*} (R : P → L → Prop) (s : ℕ) := bip (gRel R s)

/-- The eight line types of the two-connector quadrangle. -/
def side (p : Fin 7) (l : Fin 8) : Prop :=
  match l.val with
  | 0 => p=0 ∨ p=1 ∨ p=4
  | 1 => p=0 ∨ p=2 ∨ p=5
  | 2 => p=0 ∨ p=3 ∨ p=6
  | 3 => p=1 ∨ p=2 ∨ p=6
  | 4 => p=1 ∨ p=3 ∨ p=5
  | 5 => p=2 ∨ p=3 ∨ p=4
  | 6 => p=4 ∨ p=5
  | _ => p=5 ∨ p=6

def J := bip side
instance (p : Fin 7) (l : Fin 8) : Decidable (side p l) := by unfold side; split <;> infer_instance
abbrev Inc := {e : Fin 7 × Fin 8 // side e.1 e.2}

/-- The parameter `k` denotes one less than the number of private flags on each incidence:
there are `k+1` of those, and the path connecting point and station flags has `k+2` steps. -/
abbrev Slot (k : ℕ) := Fin 7 ⊕ Inc × Fin (k+1)

def owner {k : ℕ} : Slot k → Fin 7
  | .inl i => i
  | .inr (e,_) => e.val.1

/-- A link in the outward direction. All edges between different flags come from such links. -/
def forward {k : ℕ} : Slot k → Slot k → Prop
  | .inl i,.inr (e,j) => i=e.val.1 ∧ j=0
  | .inr (e,j),.inr (f,l) => e=f ∧ j.val+1=l.val
  | _,_ => False

abbrev CP (k : ℕ) := Option (Slot k)
-- `none` is the hinge tail. The core lines are flag lines, station lines, and the two hinge lines.
abbrev CL (k : ℕ) := Slot k ⊕ Fin 8 ⊕ Fin 2

def core (k : ℕ) : CP k → CL k → Prop
  | some p,.inl f => p=f ∨ forward p f ∨ forward f p
  | some (.inr (e,j)),.inr (.inl l) => e.val.2=l ∧ j=Fin.last k
  | some (.inl i),.inr (.inr _) => i=0
  | none,.inr (.inr _) => True
  | _,_ => False

def cap (k : ℕ) := Fintype.card (Slot k)
def pages (k : ℕ) := 2 * cap k - 2
abbrev H (k : ℕ) := guarded (core k) (pages k)

end FlagGraph713
