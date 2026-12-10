import Submission.AbundancePin

/-! Greedy simultaneous insertion at a list of ample **ordered tuples**.
The original observations need not be mutually disjoint. -/
namespace E571.KillTile
open Finset SimpleGraph Abundance
noncomputable section

/-- Avoid every protected label, and every earlier interior, across all
roles. Roots stay at the supplied (possibly varying) observations. -/
theorem fresh_rows {A : Type*} [Fintype A] {T : SimpleGraph A} {n M t : ℕ} {H : Host n}
    {c : A → Bool} {R : Finset A} (obs : Fin t → A → Fin n)
    (amp : ∀ i, Ample T H c R M (labels R (obs i)))
    (Z : Finset (Fin n)) (room : Z.card + t*Fintype.card A < M) :
    ∃ f : Fin t → A → Fin n,
      (∀ i, IsCopy T H c (f i) ∧ (∀ v ∈ R, f i v = obs i v) ∧ ∀ v ∉ R, f i v ∉ Z) ∧
      ∀ i j, i ≠ j → ∀ u ∉ R, ∀ v ∉ R, f i u ≠ f j v := by
  classical
  induction t generalizing Z with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨a,ha,hr,hz⟩ := (amp 0).exists_avoiding Z (by omega)
    let S := univ.image a
    have hS : #S ≤ Fintype.card A := card_image_le.trans card_univ.le
    have room' : #(Z ∪ S) + t*Fintype.card A < M := by
      have := (card_union_le Z S).trans (Nat.add_le_add_left hS _)
      rw [Nat.succ_mul] at room; omega
    obtain ⟨g,hg,disj⟩ := ih (fun i => obs i.succ) (fun i => amp i.succ) (Z ∪ S) room'
    refine ⟨Fin.cons a g,?_,?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨ha,fun v hv => congrFun hr ⟨v,hv⟩,hz⟩
      · exact ⟨(hg j).1,(hg j).2.1,fun v hv hmem => (hg j).2.2 v hv (mem_union_left _ hmem)⟩
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i <;> intro j <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun h => (h rfl).elim
      · intro _ u _ v hv he; apply (hg j').2.2 v hv; apply mem_union_right
        rw [show g j' v = a u from he.symm]; exact mem_image_of_mem a (mem_univ _)
      · intro _ u hu v _ he; apply (hg i').2.2 u hu; apply mem_union_right
        rw [show g i' u = a v from he]; exact mem_image_of_mem a (mem_univ _)
      · exact fun h => disj i' j' (fun eq => h (congrArg Fin.succ eq))

end
end E571.KillTile
