import FormalConjecturesUtil
/-! Two-chart finite-field sum counts for the Cilleruelo–Ruzsa–Vinuesa construction. -/

namespace Erdos66.CRV
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- CRV's count on a pair of parabola charts with non-opposite, nonzero inverse slopes. -/
theorem card_sum_two_parabolas (hchar : ringChar F ≠ 2) (u v a b : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : u+v ≠ 0) :
    ((univ.filter (fun x : F => x^2 / u + (a-x)^2 / v = b)).card : ℤ) =
      1 + quadraticChar F u * quadraticChar F v * quadraticChar F ((u+v)*b-a^2) := by
  let e : F ≃ F := {
    toFun := fun x => (u+v)*x - u*a
    invFun := fun z => (z + u*a) / (u+v)
    left_inv := by intro x; field_simp; ring
    right_inv := by intro z; field_simp; ring }
  have hcnt : (univ.filter (fun x : F => x^2 / u + (a-x)^2 / v = b)).card =
      (univ.filter (fun z : F => z^2 = u*v*((u+v)*b-a^2))).card := by
    apply card_equiv e
    intro x
    simp only [mem_filter_univ]
    change _ ↔ ((u+v)*x-u*a)^2 = _
    field_simp [hu,hv]
    constructor
    · intro h; linear_combination (u+v)*h
    · intro h
      apply mul_left_cancel₀ hs
      linear_combination h
  rw [hcnt]
  calc
    _ = quadraticChar F (u*v*((u+v)*b-a^2)) + 1 := by
      simpa only [Set.toFinset_ofPred] using (quadraticChar_card_sqrts hchar (u*v*((u+v)*b-a^2)))
    _ = _ := by
      change quadraticCharFun F _ + 1 = 1 + quadraticCharFun F u * quadraticCharFun F v * quadraticCharFun F _
      rw [quadraticCharFun_mul (u*v), quadraticCharFun_mul u v]
      exact add_comm ..

end Erdos66.CRV

