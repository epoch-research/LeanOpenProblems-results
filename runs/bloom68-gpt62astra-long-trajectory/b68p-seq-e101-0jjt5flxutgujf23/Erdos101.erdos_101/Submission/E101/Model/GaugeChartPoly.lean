import Submission.E101.Field.GaugePoly
import Submission.E101.Topology.RadialSubspace

/-! # The deterministic translation representation on the actual symbol space

We use the six coefficients directly, with the same (positive) origin-change
convention as `QPoly.translate`. Both unit differences cube to zero; their
common fixed space is exactly the constants, for any physical code support.
-/
namespace E101.Model.GaugePoly
open E101.Gauge E101.Radial
noncomputable section
variable {b : ℕ} (C : Set (ℝ × Vec b))

abbrev Space := QPoly.symbolSpace C

private theorem six (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide +revert

private theorem tr0 (P : QPoly b) (g : Plane) : P.translate g 0 = P.eval g := rfl
private theorem tr1 (P : QPoly b) (g : Plane) : P.translate g 1 = P 1 + (2*g.1) • P 3 + g.2 • P 4 := rfl
private theorem tr2 (P : QPoly b) (g : Plane) : P.translate g 2 = P 2 + g.1 • P 4 + (2*g.2) • P 5 := rfl
private theorem tr3 (P : QPoly b) (g : Plane) : P.translate g 3 = P 3 := rfl
private theorem tr4 (P : QPoly b) (g : Plane) : P.translate g 4 = P 4 := rfl
private theorem tr5 (P : QPoly b) (g : Plane) : P.translate g 5 = P 5 := rfl

local macro "coeffs" : tactic => `(tactic| simp only [tr0,tr1,tr2,tr3,tr4,tr5,QPoly.eval,QPoly.quad,
  Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Submodule.coe_add,Submodule.coe_smul_of_tower,
  Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul])

private theorem translate_add (P : QPoly b) (g h : Plane) :
    (P.translate g).translate h = P.translate (g+h) := by
  funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> coeffs <;> ring

private theorem translate_zero (P : QPoly b) : P.translate 0 = P := by
  funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> coeffs <;> ring

/-- Exact polynomial chart change, restricted to the deterministic test space. -/
def shift (g : Plane) : Space C ≃ₗ[ℝ] Space C where
  toFun P := ⟨P.val.translate g,P.property⟩
  invFun P := ⟨P.val.translate (-g),P.property⟩
  left_inv P := Subtype.ext (by change (P.val.translate g).translate (-g) = P.val; rw [translate_add,add_neg_cancel,translate_zero])
  right_inv P := Subtype.ext (by change (P.val.translate (-g)).translate g = P.val; rw [translate_add,neg_add_cancel,translate_zero])
  map_add' P Q := by
    apply Subtype.ext; change (P.val+Q.val).translate g = P.val.translate g + Q.val.translate g
    funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> coeffs <;> ring
  map_smul' a P := by
    apply Subtype.ext; change (a • P.val).translate g = a • P.val.translate g
    funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> coeffs <;> ring

@[simp] theorem shift_val (g : Plane) (P : Space C) : (shift C g P).val = P.val.translate g := rfl

/-- Constant vectors give elements of every symbol space, including the zero-dimensional case. -/
def constMap : Vec b →ₗ[ℝ] Space C where
  toFun c := ⟨QPoly.mk c 0 0 0 0 0,by intro u _; simp [QPoly.symbol,QPoly.mk]⟩
  map_add' c d := by apply Subtype.ext; funext k; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [QPoly.mk]
  map_smul' a c := by apply Subtype.ext; funext k; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [QPoly.mk]

@[simp] theorem constMap_val (v : Vec b) : (constMap C v).val = QPoly.mk v 0 0 0 0 0 := rfl

theorem constMap_injective : Function.Injective (constMap C) := fun _ _ h => congrArg (fun P : Space C => P.val 0) h

/-- Total degree drops at every difference; this is on the subspace itself. -/
theorem shift_nilpotent (g : Plane) : IsNilpotent (delta (shift C g)) := by
  refine ⟨3,LinearMap.ext fun v => Subtype.ext ?_⟩
  simp only [pow_succ',pow_zero,mul_one,Module.End.mul_apply,delta_apply,Submodule.coe_sub,shift_val,
    LinearMap.zero_apply,Submodule.coe_zero]
  funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> coeffs <;> ring

/-- No one-generator ergodicity is needed: intersection of the two fixed spaces. -/
theorem const_of_fixed {P : Space C} (ht : shift C (1,0) P = P) (hy : shift C (0,1) P = P) :
    constMap C (P.val 0) = P := by
  have t (k : Fin 6) (j : Fin b) := congrArg (fun Q : Space C => Q.val k j) ht
  have y (k : Fin 6) (j : Fin b) := congrArg (fun Q : Space C => Q.val k j) hy
  apply Subtype.ext; funext k j
  have hh := t 1 j; have hm := t 2 j; have hv := y 2 j; have h₁ := t 0 j; have h₂ := y 0 j
  simp only [shift_val,tr0,tr1,tr2,QPoly.eval,QPoly.quad,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hh hm hv h₁ h₂
  change QPoly.mk (P.val 0) 0 0 0 0 0 k j = P.val k j
  rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (change 0 = _; linarith only [hh,hm,hv,h₁,h₂])

end
end E101.Model.GaugePoly
