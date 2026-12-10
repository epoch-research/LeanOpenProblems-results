import Submission.Packet

/-! # Legs and cyclic batches for low-edge elimination -/

open SimpleGraph Finset
open scoped Classical

namespace EG.Low

universe u v

/-- `a–b–c` with `b` low and `a,c` selected. -/
structure Leg (V : Type u) where
  a : V
  b : V
  c : V
  deriving DecidableEq

namespace Leg
variable {V : Type u} {K : Type v}

@[simps] def flip (j : Leg V) : Leg V := ⟨j.c,j.b,j.a⟩

noncomputable def edges (j : Leg V) : Finset (Sym2 V) := {s(j.a,j.b),s(j.b,j.c)}

noncomputable def foot (j : Leg V) : Finset V := {j.a,j.b,j.c}

def Valid (j : Leg V) (G : SimpleGraph V) (S L : Finset V) : Prop :=
  j.a ∈ S ∧ j.b ∈ L ∧ j.c ∈ S ∧ j.a ≠ j.c ∧ G.Adj j.a j.b ∧ G.Adj j.b j.c

@[simp] theorem flip_edges (j : Leg V) : j.flip.edges = j.edges := by
  simp [edges, Sym2.eq_swap (a := j.c) (b := j.b), Sym2.eq_swap (a := j.b) (b := j.a),
    Finset.pair_comm]

@[simp] theorem flip_foot (j : Leg V) : j.flip.foot = j.foot := by
  ext; simp only [foot, flip_a, flip_b, flip_c, mem_insert, mem_singleton]; tauto

theorem Valid.flip {j : Leg V} {G : SimpleGraph V} {S L : Finset V} (h : j.Valid G S L) :
    j.flip.Valid G S L := ⟨h.2.2.1,h.2.1,h.1,h.2.2.2.1.symm,h.2.2.2.2.2.symm,h.2.2.2.2.1.symm⟩

end Leg

/-- A list of legs whose endpoints can be joined label-by-label around a ring. -/
structure Batch (V : Type u) where
  count : ℕ
  pos : 0 < count
  leg : Fin count → Leg V

namespace Batch
variable {V : Type u} {K : Type v}

/-- Cyclic successor. -/
def next (b : Batch V) (i : Fin b.count) : Fin b.count := ⟨(i.val+1)%b.count,Nat.mod_lt _ b.pos⟩

noncomputable def edges (b : Batch V) : Finset (Sym2 V) := univ.biUnion (fun i ↦ (b.leg i).edges)

def Valid (b : Batch V) (G : SimpleGraph V) (S L : Finset V) (tag : V → K) : Prop :=
  (∀ i, (b.leg i).Valid G S L) ∧ Pairwise (fun i j ↦ Disjoint (b.leg i).foot (b.leg j).foot) ∧
    ∀ i, tag (b.leg i).c = tag (b.leg (b.next i)).a

end Batch
end EG.Low
