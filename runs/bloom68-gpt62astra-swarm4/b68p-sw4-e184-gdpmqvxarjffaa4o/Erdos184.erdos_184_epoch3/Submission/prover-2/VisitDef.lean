import Submission.ReservoirDef
/-! # Planned switches along a cluster route. -/
namespace Erdos184
open SimpleGraph Finset
variable {V K : Type*} {G : SimpleGraph V} {cl : V → K} {col : V → Cell} {n : ℕ}

abbrev FamilyWord (F : MonoFamily G col n) (cl : V → K) :=
  ∀ i, ClusterWord cl (F.p i).src (F.p i).dst
abbrev FamilyBridge (F : MonoFamily G col n) (W : FamilyWord F cl) :=
  ∀ i (j : Fin (W i).len), Bridge G cl col (!(col (F.p i).src).1) ((W i).word j.castSucc) ((W i).word j.succ)

abbrev Visit {F : MonoFamily G col n} (W : FamilyWord F cl) := Σ i, Fin ((W i).len+1)
abbrev Jump {F : MonoFamily G col n} (W : FamilyWord F cl) := Σ i, Fin (W i).len

variable {F : MonoFamily G col n} {W : FamilyWord F cl}

def entry (B : FamilyBridge F W) (p : Fin n × Bool → V) (z : Visit W) : V :=
  if h : z.2.val = 0 then p (z.1,false) else (B z.1 ⟨z.2.val-1,by have := z.2.isLt; omega⟩).v

def exitPt (B : FamilyBridge F W) (p : Fin n × Bool → V) (z : Visit W) : V :=
  if h : z.2.val = (W z.1).len then p (z.1,true) else (B z.1 ⟨z.2.val,by have := z.2.isLt; omega⟩).u

@[simp] theorem entry_first (B : FamilyBridge F W) (p : Fin n × Bool → V) (i) :
    entry B p ⟨i,0⟩ = p (i,false) := by simp [entry]
@[simp] theorem exit_last (B : FamilyBridge F W) (p : Fin n × Bool → V) (i) :
    exitPt B p ⟨i,Fin.last _⟩ = p (i,true) := by simp [exitPt]
@[simp] theorem entry_succ (B : FamilyBridge F W) (p : Fin n × Bool → V) (i) (j : Fin (W i).len) :
    entry B p ⟨i,j.succ⟩ = (B i j).v := by simp [entry,Fin.val_succ]
@[simp] theorem exit_castSucc (B : FamilyBridge F W) (p : Fin n × Bool → V) (i) (j : Fin (W i).len) :
    exitPt B p ⟨i,j.castSucc⟩ = (B i j).u := by simp [exitPt,Nat.ne_of_lt j.isLt]

open scoped Classical in
noncomputable def allSupply [Fintype K] (S : Bool → Sym2 K → Finset (Sym2 V)) : Finset (Sym2 V) :=
  univ.biUnion (fun h ↦ univ.biUnion (S h))

end Erdos184
