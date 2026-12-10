import Submission.Hexagon.Geometry

/-! Truth-table exclusion for the rank-two Grassmann--Plücker relation at a pivot. -/
set_option autoImplicit true

namespace Hexshort

/-- The signs of `a*b, -c*d, e*f` would all agree. -/
def forbidden (v : Nat → Bool) : Prop :=
  (v 0 == v 1) = !(v 2 == v 3) ∧ !(v 2 == v 3) = (v 4 == v 5)
instance (v : Nat → Bool) : Decidable (forbidden v) := inferInstanceAs (Decidable (_ ∧ _))

private theorem product_sign {a b : ℝ} {u v : Bool} (an : a ≠ 0) (bn : b ≠ 0)
    (au : 0 < a ↔ u = true) (bv : 0 < b ↔ v = true) : (0 < a*b ↔ (u == v) = true) := by
  rcases lt_or_gt_of_ne an with a'|a' <;> rcases lt_or_gt_of_ne bn with b'|b' <;>
    cases u <;> cases v <;> simp_all [mul_pos_iff]

/-- A forbidden six-bit mask cannot be the sign pattern of these six determinants. -/
theorem exclude_mask {a b c d e f : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (sum : a*b-c*d+e*f=0) (v : Nat → Bool) (hv : forbidden v)
    (pa : 0 < a ↔ v 0 = true) (pb : 0 < b ↔ v 1 = true)
    (pc : 0 < c ↔ v 2 = true) (pd : 0 < d ↔ v 3 = true)
    (pe : 0 < e ↔ v 4 = true) (pf : 0 < f ↔ v 5 = true) : False := by
  have ab := product_sign ha hb pa pb
  have cd := product_sign hc hd pc pd
  have ef := product_sign he hf pe pf
  have hn := mul_ne_zero ha hb
  have hn' := mul_ne_zero hc hd
  have hn'' := mul_ne_zero he hf
  cases h : (v 2 == v 3) <;> simp [forbidden,h] at hv <;>
    rcases hv with ⟨h₁,h₂⟩ <;> simp_all <;> linarith

end Hexshort
