import Submission.E571.ConstructPatch

/-! Core marking and exact counts of the private vertices and private edges in a slice. -/
namespace E571.Construct
open Function SimpleGraph

def mark (R : Rooted) (k : ℕ) : R.P.PatchV k → Bool
  | .inl u => R.core u
  | .inr (.inl _) => true
  | .inr (.inr (e,_)) => R.coreEdge e

/-- Mark both pins, the old core, and precisely the interiors above old core-core edges. -/
def subst (R : Rooted) (k : ℕ) : Rooted := ⟨patch R.P k, mark R k⟩

lemma coreEdge_raw (R : Rooted) (k : ℕ) (z : PatchE R.P k) :
    (subst R k).coreEdge z = (mark R k (left R.P k z) && mark R k (right R.P k z)) := by
  cases h : color R.P k (left R.P k z) <;>
    simp [Rooted.coreEdge,subst,patch,orientedA,orientedB,h,Bool.and_comm]

@[simp] lemma coreEdge_spoke (R : Rooted) (k : ℕ) (u : R.P.V) :
    (subst R k).coreEdge (.inl u) = R.core u := by simp [coreEdge_raw,left,right,mark]

@[simp] lemma coreEdge_segment (R : Rooted) (k : ℕ) (e : R.P.E) (j : Fin k) :
    (subst R k).coreEdge (.inr (e,j)) = R.coreEdge e := by
  rw [coreEdge_raw]
  have hj := j.isLt
  simp only [left,right,node,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> try omega
  all_goals cases ha : R.core (R.P.a e) <;> cases hb : R.core (R.P.b e) <;>
    simp [mark,Rooted.coreEdge,ha,hb] <;> contradiction

abbrev FreeV (R : Rooted) := {v : R.P.V // R.core v = false}
abbrev FreeE (R : Rooted) := {e : R.P.E // R.coreEdge e = false}

/-- Private interiors are indexed independently by a private edge and an interior position. -/
def freeVEquiv (R : Rooted) (k : ℕ) : FreeV (subst R k) ≃ FreeV R ⊕ FreeE R × Fin (k-1) where
  toFun
    | ⟨.inl u,h⟩ => .inl ⟨u,h⟩
    | ⟨.inr (.inl _),h⟩ => nomatch h
    | ⟨.inr (.inr (e,j)),h⟩ => .inr (⟨e,h⟩,j)
  invFun
    | .inl ⟨u,h⟩ => ⟨old u,h⟩
    | .inr (⟨e,h⟩,j) => ⟨inner e j,h⟩
  left_inv := by rintro ⟨u|(_|⟨e,j⟩),h⟩ <;> first | rfl | contradiction
  right_inv := by rintro (⟨u,h⟩|⟨⟨e,h⟩,j⟩) <;> rfl

/-- There is one private spoke per free old vertex and a whole path per private old edge. -/
def freeEEquiv (R : Rooted) (k : ℕ) : FreeE (subst R k) ≃ FreeV R ⊕ FreeE R × Fin k where
  toFun
    | ⟨.inl u,h⟩ => .inl ⟨u, (coreEdge_spoke R k u).symm.trans h⟩
    | ⟨.inr (e,j),h⟩ => .inr (⟨e, (coreEdge_segment R k e j).symm.trans h⟩,j)
  invFun
    | .inl ⟨u,h⟩ => ⟨.inl u,(coreEdge_spoke R k u).trans h⟩
    | .inr (⟨e,h⟩,j) => ⟨.inr (e,j),(coreEdge_segment R k e j).trans h⟩
  left_inv := by rintro ⟨u|⟨e,j⟩,h⟩ <;> rfl
  right_inv := by rintro (⟨u,h⟩|⟨⟨e,h⟩,j⟩) <;> rfl

@[simp] theorem subst_a (R : Rooted) (k : ℕ) : (subst R k).a = R.a + (k-1) * R.b := by
  classical
  simpa [Rooted.a,Rooted.b,FreeV,FreeE,Fintype.card_prod,Nat.mul_comm] using
    Fintype.card_congr (freeVEquiv R k)

@[simp] theorem subst_b (R : Rooted) (k : ℕ) : (subst R k).b = k * R.b + R.a := by
  classical
  simpa [Rooted.a,Rooted.b,FreeV,FreeE,Fintype.card_prod,Nat.mul_comm,Nat.add_comm] using
    Fintype.card_congr (freeEEquiv R k)

end E571.Construct
