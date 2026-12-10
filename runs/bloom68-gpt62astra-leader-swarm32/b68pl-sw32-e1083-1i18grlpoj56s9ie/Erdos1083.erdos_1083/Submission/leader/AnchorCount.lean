import FormalConjecturesUtil

/-! Collision counts for anchored congruence signatures. -/
namespace Erdos1083.AnchorCount
open scoped Finset
open Finset Classical
variable {X A : Type*}
noncomputable def collisions (P : Finset X) (a : X → A) : ℕ := by
  classical exact #{p ∈ P ×ˢ P | a p.1 = a p.2}
theorem collisions_eq_sum {P : Finset X} {a : X → A}
    {S : Finset A} (ha : ∀ x ∈ P, a x ∈ S) :
    collisions P a = ∑ s ∈ S, #{x ∈ P | a x = s} ^ 2 := by
  classical
  let C := (P ×ˢ P).filter (fun p => a p.1 = a p.2)
  change #C = _
  rw [card_eq_sum_card_fiberwise (f := fun p : X × X => a p.1) (t := S)
    (s := C) (fun p hp => ha _ (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro s hs
  let T := P.filter (fun x => a x = s)
  have h : C.filter (fun p => a p.1 = s) = T ×ˢ T := by
    ext ⟨x, y⟩
    simp only [C, T, mem_filter, mem_product]
    aesop
  rw [h, card_product, sq]
theorem card_sq_le_mul_collisions {P : Finset X} {a : X → A}
    {S : Finset A} (ha : ∀ x ∈ P, a x ∈ S) :
    #P ^ 2 ≤ #S * collisions P a := by
  classical
  rw [collisions_eq_sum ha, card_eq_sum_card_fiberwise (s := P) (t := S) (f := a) ha]
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (fun s => #(P.filter (a · = s)))
end Erdos1083.AnchorCount
