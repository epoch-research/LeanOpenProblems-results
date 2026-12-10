import Submission.FF.FFHeight
import Submission.HeightMix9

/-! Finite-height capture. -/

namespace Erdos104.HeightPullback15

open FFHeight HeightMix TauCeti

variable {B C K : Type*} [Field B] [Field C] [Field K] [Algebra C K]

noncomputable def scalarHeight (C : Type*) [Field C] [Algebra C K] (ι : B →+* K) (x : B) : ℕ :=
  height C (ι x)

theorem scalarHeight_control [IsAlgClosed C] (hK : IsFunctionField C K) (ι : B →+* K) :
    HeightControl (scalarHeight C ι) := by
  apply HeightControl.of_subadditive
  · intro x y; simpa only [scalarHeight, map_add] using height_add_le hK (ι x) (ι y)
  · intro x y; simpa only [scalarHeight, map_mul] using height_mul_le hK (ι x) (ι y)
  · intro x; simpa only [scalarHeight, map_inv₀] using (height_inv hK (ι x)).le

abbrev changeBound (H : ℕ) : ℕ := 2 * H

private theorem scale_le (hK : IsFunctionField C K) (c : C) (a : K) :
    height C (algebraMap C K c * a) ≤ height C a := by
  simpa only [height_const, zero_add] using height_mul_le hK (algebraMap C K c) a

theorem split_le_sum (hK : IsFunctionField C K) (d : C) (x y : K) :
    height C (x + algebraMap C K d * y) ≤ height C x + height C y ∧
    height C (x - algebraMap C K d * y) ≤ height C x + height C y := by
  have h := Nat.add_le_add_left (scale_le hK d y) (height C x)
  exact ⟨(height_add_le hK _ _).trans h, (height_sub_le hK _ _).trans h⟩

theorem cart_le_sum (hK : IsFunctionField C K) {d : C} (hd : d ≠ 0) (htwo : (2 : K) ≠ 0)
    {x y z w : K} (hz : z = x + algebraMap C K d * y) (hw : w = x - algebraMap C K d * y) :
    max (height C x) (height C y) ≤ height C z + height C w := by
  have hd' : algebraMap C K d ≠ 0 := (map_ne_zero _).2 hd
  have rx : algebraMap C K (2 : C)⁻¹ * (z + w) = x := by
    rw [hz, hw, map_inv₀, map_ofNat]
    field_simp [htwo]
    ring
  have ry : algebraMap C K (2 * d)⁻¹ * (z - w) = y := by
    rw [hz, hw, map_inv₀, map_mul, map_ofNat]
    field_simp [htwo, hd']
    ring
  apply max_le
  · calc
      height C x = _ := congrArg (height C) rx.symm
      _ ≤ _ := scale_le hK _ _
      _ ≤ _ := height_add_le hK _ _
  · calc
      height C y = _ := congrArg (height C) ry.symm
      _ ≤ _ := scale_le hK _ _
      _ ≤ _ := height_sub_le hK _ _

end Erdos104.HeightPullback15
