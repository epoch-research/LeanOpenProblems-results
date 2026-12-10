import FormalConjecturesUtil

/-! ## Swapping two outgoing transitions -/

namespace Erdos184.BipSwap
open Finset Equiv Equiv.Perm
variable {E A B : Type*} [Fintype E] [DecidableEq E] [LinearOrder A] [LinearOrder B]

def desc (a : E → A) (b : E → B) (r : E → Bool) (p : Perm E) : ℕ :=
  (univ.filter fun e => if r e then a (p e) < a e else b (p e) < b e).card

/-- A two-entry transpose can create at most one strict descent. -/
theorem swap_cost {X : Type*} [LinearOrder X] (i j k l : X) :
    ((if l < i then 1 else 0) : ℕ) + (if k < j then 1 else 0) ≤
      (if k < i then 1 else 0) + (if l < j then 1 else 0) + 1 := by
  split_ifs <;> grind

theorem desc_swap (a : E → A) (b : E → B) (r : E → Bool) (p : Perm E)
    {u v : E} (huv : u ≠ v) (hr : r u = r v) :
    desc a b r (p * swap u v) ≤ desc a b r p + 1 := by
  classical
  let c (q : Perm E) (e : E) : ℕ := if (if r e then a (q e) < a e else b (q e) < b e) then 1 else 0
  have hd (q : Perm E) : desc a b r q = ∑ e, c q e := by
    simp only [desc, c, card_filter]
  let T := (univ : Finset E).erase u |>.erase v
  have hsum (q : Perm E) : (∑ e, c q e) = c q u + c q v + ∑ e ∈ T, c q e := by
    have hu : u ∈ (univ : Finset E) := mem_univ _
    have hv : v ∈ (univ : Finset E).erase u := mem_erase.mpr ⟨huv.symm, mem_univ _⟩
    rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hv]
    dsimp [T]; omega
  have heq : ∑ e ∈ T, c (p * swap u v) e = ∑ e ∈ T, c p e := by
    refine sum_congr rfl ?_
    intro e h
    have hn := mem_erase.mp (mem_erase.mp h).2
    simp only [c, mul_apply, swap_apply_of_ne_of_ne hn.1 (mem_erase.mp h).1]
  have hlocal : c (p * swap u v) u + c (p * swap u v) v ≤ c p u + c p v + 1 := by
    cases h : r u
    · have hv := hr.symm.trans h
      simpa [c, h, hv, mul_apply] using swap_cost (b u) (b v) (b (p u)) (b (p v))
    · have hv := hr.symm.trans h
      simpa [c, h, hv, mul_apply] using swap_cost (a u) (a v) (a (p u)) (a (p v))
  rw [hd, hd, hsum, hsum p, heq]; omega
end Erdos184.BipSwap
