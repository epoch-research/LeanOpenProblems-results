import FormalConjecturesUtil
/-! # Exact counts for the sum map on two finite-field parabolas -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.Quadratic

variable {F : Type*} [Field F]

/-- Completing the square gives a linear change of variable, provided the sum of the two
nonzero denominators does not vanish. -/
theorem conic_eq_iff {d e : F} (hd : d ≠ 0) (he : e ≠ 0) (hs : d+e ≠ 0) (sx sy x : F) :
    x^2/d + (sx-x)^2/e = sy ↔ ((d+e)*x - d*sx)^2 = d*e*((d+e)*sy-sx^2) := by
  have h : ((d+e)*x - d*sx)^2 - d*e*((d+e)*sy-sx^2) =
      (d+e) * (x^2*e + (sx-x)^2*d - sy*d*e) := by ring
  rw [← sub_eq_zero (a := ((d+e)*x - d*sx)^2), h, mul_eq_zero, or_iff_right hs, sub_eq_zero]
  field_simp

variable [Fintype F] [DecidableEq F]

/-- The exact first-coordinate root count. The equation for the two ordered summands is
`x+y=sx` and `x²/d+y²/e=sy`; the second coordinate is determined by the first. -/
theorem card_conic (h2 : ringChar F ≠ 2) {d e sx sy : F} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d+e ≠ 0) : ((univ.filter (fun x : F => x^2/d + (sx-x)^2/e=sy)).card : ℤ) =
      1 + quadraticChar F (d*e) * quadraticChar F ((d+e)*sy-sx^2) := by
  let Φ : F ≃ F := {
    toFun := fun x => (d+e)*x-d*sx
    invFun := fun z => (z+d*sx)/(d+e)
    left_inv := by intro x; field_simp; ring
    right_inv := by intro x; field_simp; ring }
  have hcard : (univ.filter (fun x : F => x^2/d + (sx-x)^2/e=sy)).card =
      (univ.filter (fun z : F => z^2=d*e*((d+e)*sy-sx^2))).card := by
    apply Finset.card_equiv Φ
    intro x
    simpa only [mem_filter, mem_univ, true_and, Φ, Equiv.coe_fn_mk] using conic_eq_iff hd he hde sx sy x
  rw [hcard, ← Set.toFinset_ofPred, quadraticChar_card_sqrts h2, map_mul]
  ring

theorem card_conic_pairs (h2 : ringChar F ≠ 2) {d e sx sy : F} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d+e ≠ 0) : ((univ.filter (fun z : F×F => z.1+z.2=sx ∧ z.1^2/d+z.2^2/e=sy)).card : ℤ) =
      1 + quadraticChar F (d*e) * quadraticChar F ((d+e)*sy-sx^2) := by
  rw [← card_conic h2 hd he hde]
  congr 1
  apply card_nbij' Prod.fst (fun x : F => (x,sx-x))
  · rintro ⟨x,y⟩ hy
    simp only [mem_coe,mem_filter,mem_univ,true_and] at *
    rw [← hy.1, add_sub_cancel_left]
    exact hy.2
  · intro x hx
    simpa using hx
  · rintro ⟨x,y⟩ h
    simp only [mem_coe,mem_filter,mem_univ,true_and] at h
    simp [← h.1]
  · intro _ _; rfl

/-- Ordered natural-index pair count. Noncanonical targets are reduced automatically. -/
theorem card_range_pair_conic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (sx sy : ℕ)
    (d e : ZMod p) (hd : d ≠ 0) (he : e ≠ 0) (hde : d+e ≠ 0) (v w : ℕ → ℕ)
    (hv : ∀ x < p, (v x : ZMod p) = (x : ZMod p)^2/d)
    (hw : ∀ y < p, (w y : ZMod p) = (y : ZMod p)^2/e) :
    ((((range p) ×ˢ (range p)).filter (fun z : ℕ×ℕ =>
      (z.1+z.2)%p = sx%p ∧ (v z.1+w z.2)%p = sy%p)).card : ℤ) =
      1 + quadraticChar (ZMod p) (d*e) * quadraticChar (ZMod p) ((d+e)*sy-(sx:ZMod p)^2) := by
  rw [← card_conic_pairs (h2 := (ZMod.ringChar_zmod_n p).trans_ne hp) hd he hde]
  congr 1
  apply card_nbij' (fun z : ℕ×ℕ => ((z.1 : ZMod p),(z.2 : ZMod p)))
    (fun z : (ZMod p)×(ZMod p) => (z.1.val,z.2.val))
  · rintro ⟨x,y⟩ hxy
    simp only [mem_coe, mem_filter, mem_product, mem_range, mem_univ, true_and] at *
    rcases hxy with ⟨⟨hx,hy⟩,hs,ht⟩
    constructor
    · simpa only [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff' (x+y) sx p).mpr hs
    · rw [← hv x hx, ← hw y hy]
      simpa only [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff' (v x+w y) sy p).mpr ht
  · rintro ⟨x,y⟩ hxy
    simp only [mem_coe, mem_filter, mem_product, mem_range, mem_univ, true_and] at *
    refine ⟨⟨x.val_lt,y.val_lt⟩,?_,?_⟩
    · exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using hxy.1)
    · apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      simpa only [Nat.cast_add, hv _ x.val_lt,hw _ y.val_lt, ZMod.natCast_zmod_val] using hxy.2
  · rintro ⟨x,y⟩ hxy
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hxy
    simp [ZMod.val_natCast_of_lt hxy.1.1, ZMod.val_natCast_of_lt hxy.1.2]
  · rintro ⟨x,y⟩ _; simp

end E66.Quadratic
