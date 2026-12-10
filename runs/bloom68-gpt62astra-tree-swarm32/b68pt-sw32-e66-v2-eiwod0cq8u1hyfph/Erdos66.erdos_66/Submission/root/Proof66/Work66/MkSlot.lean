import Submission.Proof66.Work66.Model

/-! # Parabolic slots with an arbitrary finite palette

Canonical conversion from a normalized finite-field hash to an ordinary integer
slot. The slot stores field elements by `ZMod.val` and stores colors by a chosen
bijection of the palette with `Fin _`. No undefined denominator assumption is
needed to define it; the later roots lemmas can specialize to nonzero labels.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
noncomputable section

/-- Build a single slot on the labelled curves `y = x²/(a+u)`. The color is
sampled at the normalized input `x/(a+u)`. -/
noncomputable def mkParabolicSlot (p S a : ℕ) [Fact p.Prime] (hS : 1 < S)
    {Γ : Type*} [Fintype Γ] [Nonempty Γ] (H : ZMod p → Γ) : Slot where
  p := p
  S := S
  C := Fintype.card Γ
  hp := (Fact.out : p.Prime).one_lt
  hS := hS
  hC := Fintype.card_pos
  val u x := ((x : ZMod p)^2 / (↑(a+u) : ZMod p)).val
  col u x := (Fintype.equivFin Γ (H ((x : ZMod p) / (↑(a+u) : ZMod p)))).val
  hval _ _ := ZMod.val_lt _
  hcol _ _ := Fin.isLt _

variable {p S a : ℕ} [Fact p.Prime] {hS : 1 < S}
variable {Γ : Type*} [Fintype Γ] [Nonempty Γ] {H : ZMod p → Γ}

@[simp] theorem mkParabolicSlot_p : (mkParabolicSlot p S a hS H).p = p := rfl
@[simp] theorem mkParabolicSlot_S : (mkParabolicSlot p S a hS H).S = S := rfl
@[simp] theorem mkParabolicSlot_C : (mkParabolicSlot p S a hS H).C = Fintype.card Γ := rfl

theorem mkParabolicSlot_val (u x : ℕ) : (mkParabolicSlot p S a hS H).val u x =
    ((x : ZMod p)^2 / (↑(a+u) : ZMod p)).val := rfl

@[simp] theorem mkParabolicSlot_cast_val (u x : ℕ) : ((mkParabolicSlot p S a hS H).val u x : ZMod p) =
    (x : ZMod p)^2 / (↑(a+u) : ZMod p) := ZMod.natCast_zmod_val _

theorem mkParabolicSlot_col (u x : ℕ) : (mkParabolicSlot p S a hS H).col u x =
    (Fintype.equivFin Γ (H ((x : ZMod p) / (↑(a+u) : ZMod p)))).val := rfl

@[simp] theorem mkParabolicSlot_col_eq_iff (u x v y : ℕ) :
    (mkParabolicSlot p S a hS H).col u x = (mkParabolicSlot p S a hS H).col v y ↔
      H ((x : ZMod p)/ (↑(a+u) : ZMod p)) = H ((y : ZMod p)/(↑(a+v) : ZMod p)) := by
  exact Fin.val_injective.eq_iff.trans (Fintype.equivFin Γ).injective.eq_iff

end
end E66
