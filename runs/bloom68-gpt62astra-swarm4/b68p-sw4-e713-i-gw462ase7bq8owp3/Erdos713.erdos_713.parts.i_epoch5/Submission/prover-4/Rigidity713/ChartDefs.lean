import Submission.Rigidity713.Defs
/-! # The split-Fano incidence obstruction and affine chart data -/

open SimpleGraph Finset Fintype
namespace Rigidity713

/-- No two distinct vertices have two distinct common neighbours. -/
def Linear {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {u v l k : V}, u ≠ v → G.Adj u l → G.Adj v l → G.Adj u k → G.Adj v k → l = k

inductive BNode
  | a | b | c | p | q | r | s -- four cells: (i,h)=p, (i,k)=q, (j,h)=r, (j,k)=s
  | o | i | j | h | k | z | w | t
  deriving DecidableEq, Repr

instance : Fintype BNode where
  elems := {.a,.b,.c,.p,.q,.r,.s,.o,.i,.j,.h,.k,.z,.w,.t}
  complete u := by cases u <;> simp

def BNode.flag : BNode → BNode → Prop
  | .a, .o | .b, .o | .c, .o => True
  | .a, .i | .p, .i | .q, .i | .a, .j | .r, .j | .s, .j => True
  | .b, .h | .p, .h | .r, .h | .b, .k | .q, .k | .s, .k => True
  | .c, .z | .p, .z | .s, .z | .c, .w | .q, .w | .c, .t | .r, .t => True
  | _, _ => False

def B : SimpleGraph BNode where
  Adj u v := BNode.flag u v ∨ BNode.flag v u
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by cases x <;> simp [BNode.flag]

open scoped Classical
variable {V : Type*} [Fintype V]
/-- Three pencils at the points `a` of `o`, and a clean set `T` of affine points
on which all three joins can be taken. `q` is an upper bound on pencil sizes. -/
structure Chart (G : SimpleGraph V) (q : ℕ) where
  o : V
  a : Fin 3 ↪ V
  flags : ∀ i, G.Adj (a i) o
  bound : ∀ i, G.degree (a i) ≤ q
  T : Finset V
  clean : ∀ u ∈ T, u ≠ o ∧ ∀ i, u ≠ a i ∧ ¬ G.Adj (a i) u
  joins : ∀ u ∈ T, ∀ i, ∃ l, G.Adj (a i) l ∧ G.Adj u l ∧ l ≠ o

noncomputable def linEx (n : ℕ) : ℕ :=
  sup {G : SimpleGraph (Fin n) | B.Free G ∧ Linear G} (fun G => G.edgeFinset.card)
end Rigidity713
