import Submission.E713.LinkPackets
import Submission.E713.LinkRolePins
/-! # Scheduling all role pins on a directed pivot rectangle

Complete the incidence-slot lists with dummy entries. There are just 36
requests, one per right slot; every left slot uses one of these requests as
well. Thus real matches use the two halves of a single packet. Unused left
halves of dummy packets are safely discarded.
-/
namespace E713.Pack.Link
open Gadget Finset SimpleGraph
private def dst (l : Fin 7) (j : Fin 4) : Fin 9 :=
  let rows : Vector (Vector (Fin 9) 4) 7 :=
    #v[#v[0,2,4,1],#v[0,3,5,2],#v[1,2,5,3],#v[1,3,4,0],#v[0,1,6,7],#v[2,3,6,8],#v[4,5,7,8]]
  rows[l][j]
private def src (r : Fin 9) (j : Fin 4) : Fin 7 :=
  let rows : Vector (Vector (Fin 7) 4) 9 :=
    #v[#v[0,1,4,3],#v[2,3,4,0],#v[0,2,5,1],#v[1,3,5,2],#v[0,3,6,1],#v[1,2,6,0],#v[4,5,0,1],#v[4,6,0,1],#v[5,6,0,1]]
  rows[r][j]
private abbrev Job := Fin 7 × Fin 9
private def leftJob (k : Fin 7 × Fin 4) : Job := (k.1,dst k.1 k.2)
private def rightJob (k : Fin 9 × Fin 4) : Job := (src k.1 k.2,k.1)
set_option maxRecDepth 4000
private theorem dst_inj : ∀ l j j', dst l j = dst l j' → j = j' := by decide
private theorem src_inj : ∀ r j j', src r j = src r j' → j = j' := by decide
private theorem covered : ∀ l j, ∃ k : Fin 4, rightJob (dst l j,k) = leftJob (l,j) := by decide
private theorem match_job : ∀ l r, incD l r → leftJob (l,leftSlot l r) = rightJob (r,rightSlot l r) := by decide

private theorem left_inj : Function.Injective leftJob := by
  rintro ⟨l,j⟩ ⟨l',j'⟩ h; obtain ⟨rfl,he⟩ := Prod.mk.inj h
  exact Prod.ext rfl (dst_inj _ _ _ he)

private theorem right_inj : Function.Injective rightJob := by
  rintro ⟨r,j⟩ ⟨r',j'⟩ h; obtain ⟨he,rfl⟩ := Prod.mk.inj h
  exact Prod.ext rfl (src_inj _ _ _ he)

private def job : Slot → Job
  | (.inl l,j) => leftJob (l,j)
  | (.inr r,j) => rightJob (r,j)


/-- All required incidences are realized by distinct port blocks, with all 16
pivots reserved before the first request. -/
theorem copy_of_rectangle {V : Type*} {G : SimpleGraph V} (pivot : Role ↪ V)
    (linked : ∀ l r, Linked G (pivot (.inl l)) (pivot (.inr r))) : H ⊑ G := by
  classical
  let I := univ.image rightJob
  let Z := univ.map pivot
  have inside (k : Slot) : job k ∈ I := by
    rcases k with ⟨l|r,j⟩
    · obtain ⟨j',he⟩ := covered l j; exact mem_image.mpr ⟨_,mem_univ _,he⟩
    · exact mem_image_of_mem _ (mem_univ (r,j))
  have nI : I.card ≤ 36 := (card_image_le).trans (by simp [Fintype.card_prod])
  have nZ : Z.card = 16 := by simp [Z,Role,Fintype.card_sum]
  obtain ⟨f,out,sep⟩ := reserve (fun t : Job => pivot (.inl t.1)) (fun t => pivot (.inr t.2))
    (fun t => linked t.1 t.2) Z I (by omega)
  let x (t : Job) := (f t).x
  let v (t : Job) := (f t).v
  let partner : Slot → V
    | k@(.inl _,_) => x (job k)
    | k@(.inr _,_) => v (job k)
  let p : Pieces G pivot := {
    partner := partner
    left := fun l j => (f (leftJob (l,j))).pin
    right := fun r j => (f (rightJob (r,j))).plus }
  let A (t : Job) := (f t).leftSet
  let B (t : Job) := (f t).rightSet
  have sub (k : Slot) : p.foot k ⊆ (f (job k)).foot := by
    rcases k with ⟨l|r,j⟩
    · exact subset_union_left
    · exact subset_union_right
  apply p.finish (fun k => disjoint_of_subset_left (sub k) (out _ (inside k)))
  · intro k k' hn
    by_cases eq : job k = job k'
    · rcases k with ⟨l|r,j⟩ <;> rcases k' with ⟨l'|r',j'⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (left_inj eq); exact (hn rfl).elim
      · change leftJob (l,j) = rightJob (r',j') at eq
        change Disjoint (A (leftJob (l,j))) (B (rightJob (r',j')))
        rw [eq]; exact (f _).separate
      · change rightJob (r,j) = leftJob (l',j') at eq
        change Disjoint (B (rightJob (r,j))) (A (leftJob (l',j')))
        rw [eq]; exact (f _).separate.symm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (right_inj eq); exact (hn rfl).elim
    · exact disjoint_of_subset_left (sub k) (disjoint_of_subset_right (sub k') (sep (inside k) (inside k') eq))
  · intro l r inc
    change G.Adj (x (leftJob (l,leftSlot l r))) (v (rightJob (r,rightSlot l r)))
    rw [match_job l r inc]; exact (f _).edge

end E713.Pack.Link
