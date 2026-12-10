import Submission.E713.PackCore

/-! # From disjoint port blocks to the role-pin interface

Each block here reserves its partner together with its private vertices. The
pivot belongs to the common pivot embedding, not the block. This convention
allows several blocks at the same pivot in `Gadget.copyOfRolePins`.
-/
namespace E713.Pack.Link
open SimpleGraph Finset Gadget
variable {V : Type*} {G : SimpleGraph V}

abbrev Slot := Role × Fin 4

structure Pieces (G : SimpleGraph V) (pivot : Role ↪ V) where
  partner : Slot → V
  left : ∀ l j, PinAt G (pivot (.inl l)) (partner (.inl l,j))
  right : ∀ r j, PlusAt G (pivot (.inr r)) (partner (.inr r,j))

namespace Pieces
variable {pivot : Role ↪ V} (p : Pieces G pivot)

noncomputable def inner : Slot → Finset V
  | (.inl l,j) => univ.map (p.left l j).inside
  | (.inr r,j) => univ.map (p.right r j).inside

open scoped Classical in
noncomputable def foot (k : Slot) := insert (p.partner k) (p.inner k)

theorem own (k : Slot) : p.partner k ∉ p.inner k := by
  classical
  rcases k with ⟨l|r,j⟩
  · intro h; obtain ⟨z,_,he⟩ := mem_map.mp h; exact ((p.left l j).fresh z).2 he
  · intro h; obtain ⟨⟨i,z⟩,_,he⟩ := mem_map.mp h; exact ((p.right r j).fresh i z).2 he

theorem finish (out : ∀ k, Disjoint (p.foot k) (univ.map pivot))
    (apart : ∀ k k', k ≠ k' → Disjoint (p.foot k) (p.foot k'))
    (matching : ∀ l r, incD l r →
      G.Adj (p.partner (.inl l,leftSlot l r)) (p.partner (.inr r,rightSlot l r))) : H ⊑ G := by
  classical
  have pmem (k : Slot) : p.partner k ∈ p.foot k := mem_insert_self ..
  have imem (k : Slot) : p.inner k ⊆ p.foot k := subset_insert ..
  have miss (k : Slot) (d : Role) : p.partner k ≠ pivot d := fun he =>
    disjoint_left.mp (out k) (pmem k) (he.symm ▸ mem_map_of_mem pivot (mem_univ d))
  have inj : Function.Injective p.partner := by
    intro k k' he; by_contra hn
    exact disjoint_left.mp (apart k k' hn) (pmem k) (he.symm ▸ pmem k')
  let val (d : Role × Fin 5) : V := Fin.cases (pivot d.1) (fun j => p.partner (d.1,j)) d.2
  let ports : Role × Fin 5 ↪ V := ⟨val,by
    rintro ⟨d,i⟩ ⟨d',j⟩ he; cases i using Fin.cases <;> cases j using Fin.cases
    · exact Prod.ext (pivot.injective he) rfl
    · exact (miss _ _ he.symm).elim
    · exact (miss _ _ he).elim
    · rename_i i j
      exact congrArg (fun k : Slot => (k.1,k.2.succ)) (inj (show p.partner (d,i) = p.partner (d',j) from he))⟩
  let L : LeftPins G ports := p.left
  let M : RightPins G ports := p.right
  have ids (k : Slot) : blockSet L M k = p.inner k := by rcases k with ⟨l|r,j⟩ <;> rfl
  refine ⟨copyOfRolePins ports L M ?_ ?_ matching⟩
  · intro k; rw [ids]; refine disjoint_left.mpr ?_
    intro z hz hport; obtain ⟨⟨d,i⟩,_,he⟩ := mem_map.mp hport
    cases i using Fin.cases with
    | zero => exact disjoint_left.mp (out k) (imem k hz) (he ▸ mem_map_of_mem pivot (mem_univ d))
    | succ j =>
      change p.partner (d,j) = z at he
      by_cases eq : (d,j) = k
      · rw [eq] at he; exact p.own k (he.symm ▸ hz)
      · exact disjoint_left.mp (apart k (d,j) (Ne.symm eq)) (imem k hz) (he ▸ pmem (d,j))
  · intro k k' hn; rw [ids,ids]
    exact disjoint_of_subset_left (imem k) (disjoint_of_subset_right (imem k') (apart k k' hn))

end Pieces
end E713.Pack.Link
