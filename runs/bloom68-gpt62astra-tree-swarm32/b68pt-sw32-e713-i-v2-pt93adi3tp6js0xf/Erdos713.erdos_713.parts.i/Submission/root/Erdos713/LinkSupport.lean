import Submission.Erdos713.Link

/-! # Controller-mate selection for the concrete link certificates -/

namespace E713
open Finset SimpleGraph

namespace LinkConfig

variable {V : Type*} {G : SimpleGraph V} {k l : ℕ} {x y : V}

/-- The occupied inner vertices of a link certificate. -/
noncomputable def supportList (e : LinkConfig G k x y) : Finset V := by
  classical exact univ.image e.left ∪ univ.image e.right

@[simp] theorem mem_supportList_iff (e : LinkConfig G k x y) {w : V} :
    w ∈ e.supportList ↔ (∃ i, e.left i = w) ∨ (∃ i, e.right i = w) := by
  classical simp [supportList]

theorem card_supportList (e : LinkConfig G k x y) : e.supportList.card = 2*k := by
  classical
  have hd : Disjoint (univ.image e.left) (univ.image e.right) := by
    simp only [Finset.disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩; exact e.disj i j h.symm
  rw [supportList,card_union_of_disjoint hd,card_image_of_injective _ e.injLeft,
    card_image_of_injective _ e.injRight]
  simp [two_mul]

theorem first_notMem_supportList (e : LinkConfig G k x y) : x ∉ e.supportList := by
  rw [mem_supportList_iff, not_or]; exact ⟨fun ⟨i,h⟩ ↦ (e.ax i).ne h.symm, fun ⟨j,h⟩ ↦ e.notX j h⟩

theorem second_notMem_supportList (e : LinkConfig G k x y) : y ∉ e.supportList := by
  rw [mem_supportList_iff, not_or]; exact ⟨fun ⟨i,h⟩ ↦ e.notY i h, fun ⟨j,h⟩ ↦ (e.ay j).ne h.symm⟩

theorem disjoint_supportList_iff (e : LinkConfig G k x y) (S : Finset V) :
    Disjoint e.supportList S ↔ ∀ i, e.left i ∉ S ∧ e.right i ∉ S := by
  classical
  rw [Finset.disjoint_left]; constructor
  · intro h i
    exact ⟨h (mem_supportList_iff _ |>.mpr (.inl ⟨i,rfl⟩)), h (mem_supportList_iff _ |>.mpr (.inr ⟨i,rfl⟩))⟩
  · intro h w hw
    rcases (mem_supportList_iff _).mp hw with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (h i).1
    · exact (h i).2

/-- Restrict to the first `l` disjoint ears. -/
def pickPrefix (e : LinkConfig G k x y) (h : l ≤ k) : LinkConfig G l x y where
  left := fun i ↦ e.left (Fin.castLE h i)
  right := fun i ↦ e.right (Fin.castLE h i)
  injLeft := e.injLeft.comp (Fin.castLE_injective h)
  injRight := e.injRight.comp (Fin.castLE_injective h)
  disj i j := e.disj (Fin.castLE h i) (Fin.castLE h j)
  ax i := e.ax (Fin.castLE h i)
  ay i := e.ay (Fin.castLE h i)
  edge i := e.edge (Fin.castLE h i)
  notY i := e.notY (Fin.castLE h i)
  notX i := e.notX (Fin.castLE h i)

theorem supportList_pickPrefix_subset (e : LinkConfig G k x y) (h : l ≤ k) :
    (e.pickPrefix h).supportList ⊆ e.supportList := by
  intro w hw; apply (mem_supportList_iff _).mpr
  rcases (mem_supportList_iff _).mp hw with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact .inl ⟨Fin.castLE h i, hi⟩
  · exact .inr ⟨Fin.castLE h i, hi⟩

end LinkConfig
end E713
