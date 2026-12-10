import Submission.SeparatorBatches
/-! # Demand loads and compatible batches -/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V J : Type*} {G : SimpleGraph V}

/-- Number of demands for which `v` is a port (ports are distinct). -/
noncomputable def portLoad (P : List (Demand G)) (v : V) : ℕ :=
  P.countP (fun p => decide (p.a = v ∨ p.b = v))

@[simp] theorem portLoad_nil (v : V) : portLoad ([] : List (Demand G)) v = 0 := rfl
@[simp] theorem portLoad_cons (p : Demand G) (P : List (Demand G)) (v : V) :
    portLoad (p::P) v = portLoad P v + if p.a = v ∨ p.b = v then 1 else 0 := by
  simp [portLoad, List.countP_cons]
@[simp] theorem portLoad_append (P Q : List (Demand G)) (v : V) :
    portLoad (P++Q) v = portLoad P v + portLoad Q v := by
  simp [portLoad]

/-- End labels in a batch join cyclically with the successive start labels. -/
def LabelCycle (lab : V → J) (P : List (Demand G)) : Prop :=
  (P ++ P.take 1).IsChain (fun p q => lab p.b = lab q.a)

theorem labelCycle_of_forall {lab : V → J} {P : List (Demand G)} {j : J}
    (h : ∀ p ∈ P, lab p.a = j ∧ lab p.b = j) : LabelCycle lab P := by
  apply List.Pairwise.isChain
  apply List.pairwise_of_forall_mem_list
  intro p hp q hq
  have sub : ∀ p ∈ P ++ P.take 1, p ∈ P := fun p hp => (List.mem_append.mp hp).elim id (List.mem_of_mem_take)
  exact (h _ (sub _ hp)).2.trans (h _ (sub _ hq)).1.symm

/-- Labels of a whole vertex domain, stronger than just `LabelCycle`. -/
def MonoDomain (lab : V → J) (P : List (Demand G)) : Prop := ∃ j : J, ∀ p ∈ P, ∀ v ∈ p.verts, lab v = j

end EG184