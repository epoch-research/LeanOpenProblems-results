import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The combinatorial step from a bound on each scalar projection to a
bound on a disjoint family. The tags distinguish vertices on opposite sides. -/

namespace TuranLower
open Finset Fintype

/-- An injective tagged list whose distinct `t`-sublists all obey an
observation constraint cannot be long if that constraint bounds every
scalar grid. -/
theorem bound_tagged_packing {K Tag I : Type*} [Fintype Tag] [Fintype I] {b t B : ℕ}
    (tag : I → Tag) (v : I → Fin b → K) (hv : Function.Injective (fun i ↦ (tag i, v i)))
    (Obs : (Fin t → K) → Prop)
    (hgrid : ∀ S : Finset K, (∀ z : Fin t → K, (∀ i, z i ∈ S) → Function.Injective z → Obs z) →
      S.card ≤ B)
    (hobs : ∀ l : Fin b, ∀ f : Fin t ↪ I, Obs (fun j ↦ v (f j) l)) :
    card I ≤ card Tag * B ^ b := by
  classical
  let S (l : Fin b) := univ.image fun i ↦ v i l
  have hS (l : Fin b) : (S l).card ≤ B := by
    apply hgrid
    intro z hmem hinj
    have hm (j) : ∃ i, v i l = z j := by simpa [S] using hmem j
    choose f hf using hm
    have hfi : Function.Injective f := fun j j' he ↦ hinj ((hf j).symm.trans (he ▸ hf j'))
    convert! hobs l ⟨f, hfi⟩ using 1
    exact (funext hf).symm
  let pick (i : I) : Tag × ((l : Fin b) → S l) :=
    (tag i, fun l ↦ ⟨v i l, mem_image_of_mem _ (mem_univ i)⟩)
  have hp : Function.Injective pick := by
    intro i j hij
    apply hv
    exact congrArg (fun x : Tag × ((l : Fin b) → S l) ↦ (x.1, fun l ↦ (x.2 l).1)) hij
  calc card I ≤ card (Tag × ((l : Fin b) → S l)) := Fintype.card_le_of_injective _ hp
    _ = card Tag * ∏ l, (S l).card := by simp [Fintype.card_pi]
    _ ≤ card Tag * ∏ _l : Fin b, B := Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun l _ ↦ hS l))
    _ = _ := by simp

end TuranLower
