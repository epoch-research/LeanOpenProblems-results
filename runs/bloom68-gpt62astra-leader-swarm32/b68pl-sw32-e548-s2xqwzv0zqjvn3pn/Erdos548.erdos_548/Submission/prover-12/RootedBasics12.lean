import Submission.RootCut12

/-! # Native finite rooted trees for tree recursion -/

namespace Erdos548.NativeBank
open SimpleGraph Finset Function Erdos548.RootCut
noncomputable section
universe u v

structure Rooted where
  V : Type u
  [finiteV : Finite V]
  T : SimpleGraph V
  tree : T.IsTree
  root : V
attribute [instance] Rooted.finiteV

namespace Rooted
abbrev nonroot (t : Rooted) := {x : t.V // x ≠ t.root}
def m (t : Rooted) := Nat.card t.nonroot

def other (t : Rooted) : Fin t.m ≃ t.nonroot := by
  letI := Fintype.ofFinite t.nonroot
  exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm

open Classical in
def label (t : Rooted) : Fin (t.m+1) ≃ t.V := (finSuccEquiv _).trans
  ((Equiv.optionCongr t.other).trans (Equiv.optionSubtypeNe t.root))
@[simp] lemma label_zero (t : Rooted) : t.label 0 = t.root := by simp [label]
@[simp] lemma label_succ (t : Rooted) (k : Fin t.m) : t.label k.succ = (t.other k).val := by simp [label]

abbrev B (t : Rooted) := Br t.T t.root

def child (t : Rooted) (j : t.B) : Rooted where
  V := j
  T := j.toSimpleGraph
  tree := isTree_branch t.tree t.root j
  root := gate t.tree t.root j

def slots (t : Rooted) : (Σ j : t.B, Fin ((t.child j).m + 1)) ≃ Fin t.m :=
  (Equiv.sigmaCongrRight fun j => (t.child j).label).trans
    ((Equiv.sigmaFiberEquiv (cut t.T t.root).connectedComponentMk).trans t.other.symm)

@[simp] lemma label_slot (t : Rooted) (j : t.B) (k : Fin ((t.child j).m + 1)) :
    t.label (t.slots ⟨j,k⟩).succ = ((t.child j).label k).val.val := by
  rw [label_succ]
  change (t.other (t.other.symm ((t.child j).label k).val)).val = _
  rw [Equiv.apply_symm_apply]

@[simp] lemma adj_zero_iff (t : Rooted) (j : t.B) (k : Fin ((t.child j).m + 1)) :
    t.T.Adj (t.label 0) (t.label (t.slots ⟨j,k⟩).succ) ↔ k=0 := by
  rw [label_zero,label_slot]
  constructor
  · intro h
    apply (t.child j).label.injective; rw [label_zero]
    exact eq_gate_of_adj t.tree t.root _ h
  · rintro rfl; rw [label_zero]; exact gate_adj t.tree t.root j

lemma same_branch {t : Rooted} {j j' : t.B} {a : Fin ((t.child j).m+1)} {b : Fin ((t.child j').m+1)}
    (he : t.T.Adj (t.label (t.slots ⟨j,a⟩).succ) (t.label (t.slots ⟨j',b⟩).succ)) : j=j' := by
  rw [label_slot,label_slot] at he
  let x : j := (t.child j).label a
  let y : j' := (t.child j').label b
  have he' : (cut t.T t.root).Adj x.val y.val := he
  exact x.prop.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj he').trans y.prop)

lemma child_edge {t : Rooted} {j : t.B} {k l : Fin ((t.child j).m+1)} :
    t.T.Adj (t.label (t.slots ⟨j,k⟩).succ) (t.label (t.slots ⟨j,l⟩).succ) ↔
    (t.child j).T.Adj ((t.child j).label k) ((t.child j).label l) := by
  rw [label_slot,label_slot]; rfl
end Rooted

end
end Erdos548.NativeBank
