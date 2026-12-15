import Submission.ConflictRegularizationCore

/-!
# Bounded blocks for density regularization

A finite set of `m` vertices can be covered by at most `m/a+1` blocks of
size at most `a`, with the product of block count and `a` at most `2m`
when `0 < a ≤ m`.  The partition is built explicitly by quotient and
remainder of an enumeration; no probabilistic or global boundedness
assumption is involved.
-/

open Finset
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite cover by small blocks with a controlled total capacity. -/
theorem exists_bounded_block_cover (S : Finset V) (a : ℕ) (ha : 0 < a)
    (hale : a ≤ S.card) :
    ∃ (r : ℕ) (B : Fin r → Finset V),
      r*a ≤ 2*S.card ∧ (∀ i, (B i).card ≤ a) ∧
        (∀ v ∈ S, ∃ i, v ∈ B i) := by
  classical
  let r := S.card / a + 1
  let e := S.equivFin
  let T (i : Fin r) : Finset S := (univ : Finset S).filter fun x => (e x).val / a = i.val
  let B (i : Fin r) : Finset V := (T i).image Subtype.val
  refine ⟨r,B,?_,?_,?_⟩
  · dsimp only [r]
    have h := Nat.div_mul_le_self S.card a
    nlinarith
  · intro i
    have hT : (T i).card ≤ a := by
      let f (x : S) : Fin a := ⟨(e x).val % a, Nat.mod_lt _ ha⟩
      have hinj : Set.InjOn f (T i) := by
        intro x hx y hy hxy
        have hxq : (e x).val / a = i.val := (Finset.mem_filter.mp hx).2
        have hyq : (e y).val / a = i.val := (Finset.mem_filter.mp hy).2
        have hmod : (e x).val % a = (e y).val % a := congrArg Fin.val hxy
        apply e.injective
        apply Fin.ext
        have hxid := Nat.div_add_mod ((e x).val) a
        have hyid := Nat.div_add_mod ((e y).val) a
        rw [hxq, hmod] at hxid
        rw [hyq] at hyid
        omega
      calc
        (T i).card ≤ (univ : Finset (Fin a)).card :=
          Finset.card_le_card_of_injOn f (by intro x hx; simp) hinj
        _ = a := Finset.card_fin a
    exact (Finset.card_image_le (s := T i)).trans hT
  · intro v hv
    let x : S := ⟨v,hv⟩
    have hq : (e x).val / a < r := by
      dsimp [r]
      have h := Nat.div_le_div_right (Nat.le_of_lt (e x).isLt) (c := a)
      omega
    let i : Fin r := ⟨(e x).val / a, hq⟩
    refine ⟨i, Finset.mem_image.mpr ⟨x, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end E571ConflictRegularization
