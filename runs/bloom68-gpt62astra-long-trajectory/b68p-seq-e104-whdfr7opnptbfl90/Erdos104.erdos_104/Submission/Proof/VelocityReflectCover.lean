import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite covers with a cardinal budget -/
namespace Audit104.VelocityReflect
open Finset
open scoped Classical

/-- Unlike an `ncard` inequality on its own this implies finiteness. -/
def Cover {α : Type*} (N : ℕ) (p : α → Prop) := ∃ t : Finset α, t.card ≤ N ∧ ∀ x, p x → x ∈ t

namespace Cover
variable {α β : Type*} {m n : ℕ} {p p' : α → Prop} {q : α → β → Prop}

theorem mono (h : Cover m p) (hp : ∀ x, p' x → p x) : Cover m p' := by
  obtain ⟨t,ht,hm⟩ := h; exact ⟨t,ht,fun x hx ↦ hm _ (hp x hx)⟩

theorem finset (t : Finset α) (ht : t.card ≤ n) : Cover n (· ∈ t) := ⟨t,ht,fun _ ↦ id⟩

theorem bind (h : Cover m p) (hq : ∀ x, p x → Cover n (q x)) :
    Cover (m*n) (fun y ↦ ∃ x, p x ∧ q x y) := by
  classical
  obtain ⟨t,ht,hm⟩ := h
  let F (x : α) := if hx : p x then (hq x hx).choose else ∅
  refine ⟨t.biUnion F, (card_biUnion_le_card_mul _ _ n ?_).trans (Nat.mul_le_mul_right n ht), ?_⟩
  · intro x _; by_cases hx : p x
    · simpa only [F, dif_pos hx] using (hq x hx).choose_spec.1
    · simp [F,hx]
  · rintro y ⟨x,hx,hy⟩; apply mem_biUnion.mpr; refine ⟨x,hm x hx,?_⟩
    simpa only [F, dif_pos hx] using (hq x hx).choose_spec.2 y hy

theorem finite_card (h : Cover m p) : {x | p x}.Finite ∧ {x | p x}.ncard ≤ m := by
  obtain ⟨t,ht,hm⟩ := h
  have hh : {x | p x} ⊆ (t : Set α) := fun x hx ↦ hm x hx
  exact ⟨t.finite_toSet.subset hh,(Set.ncard_le_ncard hh t.finite_toSet).trans (by simpa using ht)⟩

end Cover
end Audit104.VelocityReflect
