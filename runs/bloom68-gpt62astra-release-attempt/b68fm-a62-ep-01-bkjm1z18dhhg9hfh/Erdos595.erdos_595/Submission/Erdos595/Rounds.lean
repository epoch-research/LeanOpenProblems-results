import Submission.Erdos595.Rows

/-! Static list transfer using two whole rounds with the same *list table*.
This spends rounds to avoid any compactness or cofinality assumption on rows. -/
namespace CorrelatedRows595
open Set Function
universe u
noncomputable section
variable {T P J C Y : Type u}

def HasTest [LT J] (M : Menu T P) (row : J → P) (f : J → T → C) : Prop :=
  ∃ i j w, i < j ∧ M.root (row j) ∈ M.heads (row i) ∧
    w ∈ M.heads (row i) ∧ w ∈ M.heads (row j) ∧
    f i (M.root (row j)) = f i w ∧ f i w = f j w

structure Bigger (Z : Type u) where
  bits : Set Z

instance {Z : Type u} : Nonempty (Bigger Z) := ⟨⟨∅⟩⟩

theorem bigger {Z : Type u} (f : Bigger Z → Z) : ¬Injective f :=
  fun hf => cantor_injective (fun s => f ⟨s⟩) (fun _ _ eq => congrArg Bigger.bits (hf eq))

abbrev Rounds (T C : Type u) := Bigger (T → T → Set C)

theorem all_rounds [LinearOrder P] [LinearOrder (Rounds T C)] [LinearOrder Y]
    (M : Menu T P) (rich : M.Rich (Set C) Y) (large : ∀ f : Y → C, ¬Injective f)
    (f : (Rounds T C ×ₗ P) → T → C) :
    HasTest M (fun j : Rounds T C ×ₗ P => (ofLex j).2) f := by
  classical
  let L (r : Rounds T C) (v w : T) : Set C :=
    {c | ∃ p, M.root p = v ∧ w ∈ M.heads p ∧ f (toLex (r,p)) w = c}
  obtain ⟨r,s,rs,eq⟩ := ordered_repeat L (bigger L)
  obtain ⟨p,e,d,_,hm,sp,base⟩ := rich (L r)
  obtain ⟨y,z,yz,same⟩ := ordered_repeat (fun y => f (toLex (r,p)) (e y)) (large _)
  let c := f (toLex (r,p)) (e z)
  have mem : c ∈ L r (M.root p) (e z) := ⟨p,rfl,hm z,rfl⟩
  rw [sp z, ← base y z yz, eq] at mem
  obtain ⟨q,root,hz,hc⟩ := mem
  refine ⟨toLex (r,p),toLex (s,q),e z,Prod.Lex.toLex_lt_toLex.mpr (Or.inl rs), ?_,hm z,hz,?_,hc.symm⟩
  · change M.root q ∈ M.heads p
    rw [root]; exact hm y
  · change f (toLex (r,p)) (M.root q) = _
    rw [root]; exact same

end
end CorrelatedRows595
