import Submission.Merge3

/-! # Transport ordinary scalar fiber bounds to the dependent correction addresses -/
namespace Erdos138.Merge
open Finset

variable {I : Type*} [DecidableEq I] {k R : ℕ}

/-- Plug in `model.card_mod_le_two hh hhk hkp hC p.1 p.2`. -/
theorem card_key_mod (w : Fin k → I) (e : Fin k → Fin R) (q : I → ℕ)
    (p : (i : I) × ZMod (q i))
    (h : (univ.filter (fun t : Fin k ↦ w t = p.1 ∧ ((e t).val : ZMod (q p.1)) = p.2)).card ≤ 2) :
    (univ.filter (fun t : Fin k ↦ key w (fun j ↦ ((e j).val : ZMod (q (w j)))) t = p)).card ≤ 2 := by
  classical
  rcases p with ⟨i,x⟩
  refine (card_le_card ?_).trans h
  intro t ht
  have ht' : (⟨w t, (e t).val⟩ : (i:I) × ZMod (q i)) = ⟨i,x⟩ := (mem_filter.mp ht).2
  obtain ⟨hi,hv⟩ := Sigma.mk.inj_iff.mp ht'
  subst i
  exact mem_filter.mpr ⟨mem_univ _, rfl, eq_of_heq hv⟩

/-- Plug in `model.card_int_le_two hh hC p.1 p.2.val`. -/
theorem card_key_int (w : Fin k → I) (e : Fin k → Fin R) (p : (i : I) × Fin R)
    (h : (univ.filter (fun t : Fin k ↦ w t = p.1 ∧ (e t).val = p.2.val)).card ≤ 2) :
    (univ.filter (fun t : Fin k ↦ key (Z:=fun _:I ↦ Fin R) w e t = p)).card ≤ 2 := by
  classical
  rcases p with ⟨i,x⟩
  refine (card_le_card ?_).trans h
  intro t ht
  have ht' : (⟨w t, e t⟩ : (i:I) × Fin R) = ⟨i,x⟩ := (mem_filter.mp ht).2
  obtain ⟨hi,hv⟩ := Sigma.mk.inj_iff.mp ht'
  exact mem_filter.mpr ⟨mem_univ _, hi, congrArg Fin.val (eq_of_heq hv)⟩
end Erdos138.Merge
#print axioms Erdos138.Merge.card_key_mod
