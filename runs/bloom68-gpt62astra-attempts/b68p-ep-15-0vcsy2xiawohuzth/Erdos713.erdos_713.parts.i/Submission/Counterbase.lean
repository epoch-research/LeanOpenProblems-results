import FormalConjecturesUtil

/-! # The split-Fano graph, its private-book encoding, and four-fold blow-ups -/
namespace E713
open SimpleGraph
abbrev Pt := Fin 7
abbrev Ln := Fin 8
abbrev GroupId := Sum Pt Ln
/-- Incidences in the split Fano configuration. -/
def flags : Finset (Pt × Ln) :=
  {(0,0),(1,0),(4,0),(2,1),(3,1),(4,1),(0,2),(2,2),(5,2),
   (1,3),(3,3),(5,3),(0,4),(3,4),(6,4),(1,5),(2,5),(6,5),
   (4,6),(5,6),(4,7),(6,7)}
def incRel : GroupId → GroupId → Prop
  | .inl p, .inr l => (p,l) ∈ flags
  | _, _ => False
def F : SimpleGraph GroupId := SimpleGraph.fromRel incRel

def pslot (p : Pt) (l : Ln) : Fin 4 := Fin.ofNat 4 ((flags.filter (fun e => e.1 == p && e.2 < l)).card)
def lslot (p : Pt) (l : Ln) : Fin 4 := Fin.ofNat 4 ((flags.filter (fun e => e.2 == l && e.1 < p)).card + 1)
inductive Tag
  | term (s : Fin 4)
  | v (i : Fin 3) | w (i : Fin 3) | z (i : Fin 3)
  | a (i : Fin 3) (j : Fin 6) | b (i : Fin 3) (j : Fin 6)
  deriving DecidableEq, Fintype, Repr
abbrev HV := GroupId × Tag

def localRel : Tag → Tag → Prop
  | .term s, .v i | .term s, .w i => s = 0 ∨ s = i.succ
  | .v i, .z i' => i = i'
  | .v i, .a i' _ => i = i'
  | .a i j, .b i' j' => i = i' ∧ j = j'
  | .b i _, .z i' => i = i'
  | _, _ => False

def outerRel : HV → HV → Prop
  | (.inl p, .term s), (.inr l, .term t) => (p,l) ∈ flags ∧ s = pslot p l ∧ t = lslot p l
  | _, _ => False

def H : SimpleGraph HV := SimpleGraph.fromRel fun a b =>
  (a.1 = b.1 ∧ localRel a.2 b.2) ∨ outerRel a b

def blow {V : Type*} (B : SimpleGraph V) : SimpleGraph (V × Fin 4) where
  Adj u v := B.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def Linear {V : Type*} (B : SimpleGraph V) : Prop :=
  ∀ ⦃u x v w : V⦄, B.Adj u v → B.Adj u w → B.Adj x v → B.Adj x w → u = x ∨ v = w

noncomputable def cg {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : ℕ := by
  classical exact (G.neighborFinset a ∩ G.neighborFinset b).card

noncomputable def excess {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ := by
  classical exact ∑ a, ∑ b, if a = b then 0 else cg G a b - r

end E713
