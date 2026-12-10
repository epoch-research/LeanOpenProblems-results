import FormalConjecturesUtil

/-! # Canonical local triple frame on eleven vertices -/
namespace Erdos1020.Local3
open Finset

abbrev Edge := Finset (Fin 11)
def hole : Edge := {0,1}
def block (i : Fin 3) : Edge := ![{2,3,4}, {5,6,7}, {8,9,10}] i
def arm (i : Fin 3) : Fin 11 := ![2,5,8] i
/-- Number of the part containing `x`, using 0 for the hole and 1,2,3 for the blocks. -/
def zone (x : Fin 11) : ℕ := if x.val < 2 then 0 else 1+(x.val-2)/3

def width (e : Edge) : ℕ := ((univ : Finset (Fin 3)).filter fun i ↦ ¬ Disjoint (block i) e).card

def weight (s v : ℕ) : ℕ := match v with
  | 0 => 6
  | 1 => 2*s
  | 2 => s*(s-1)
  | 3 => s*(s-1)*(s-2)
  | _ => 0

def ZoneShifted (L : Finset Edge) : Prop := ∀ e ∈ L, ∀ x ∈ e, ∀ y ∉ e,
  y < x → zone y = zone x → insert y (e.erase x) ∈ L

structure Admissible (L R : Finset Edge) : Prop where
  pairs : ∀ e ∈ L, e.card = 2
  triples : ∀ e ∈ R, e.card = 3
  upper : ∀ e ∈ L, ∀ x ∉ e, insert x e ∈ R
  pairShift : ZoneShifted L
  tripleShift : ZoneShifted R
  noHole : hole ∉ L
  hasBlock : ∀ i, block i ∈ R
  hasArm : ∀ i, insert (arm i) hole ∈ R
  edgeArm : ∀ e ∈ R, Disjoint e hole → ∃ x ∈ e, insert x hole ∈ R
  noPartition : ∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, ¬ [a,b,c,d].Pairwise Disjoint

abbrev triplesU : Finset Edge := (univ : Edge).powersetCard 3

/-- Binomial-weight inequality obtained from coefficientwise inequalities at `s = x+3`. -/
abbrev Goal (L R : Finset Edge) (s : ℕ) : Prop :=
  (2*s+2).choose 3 * (∑ e ∈ L, weight s (width e)) ≤
    ((3*s+2).choose 2 - (2*s+2).choose 2) * ∑ e ∈ triplesU \ R, weight s (width e)

end Erdos1020.Local3
