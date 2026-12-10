import Submission.E713.GroupCount

/-! A finite group with more than three quarters of its elements squaring to one
has power-of-two order. -/
open scoped Classical
namespace E713.Latin.GroupRounding
open RoundCount
noncomputable section

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private theorem involutions_commute {x y : G} (hx : x^2 = 1) (hy : y^2 = 1)
    (hxy : (x*y)^2 = 1) : Commute x y := by
  have h {a : G} (ha : a^2 = 1) : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
  calc
    x*y = (x*y)⁻¹ := (h hxy).symm
    _ = y*x := by rw [mul_inv_rev, h hy, h hx]

theorem card_pow_two_of_many_squares
    (hd : 3*(Fintype.card G : ℝ) < 4*mass (fun x : G => x^2 = 1)) :
    ∃ k : ℕ, Fintype.card G = 2^k := by
  let I (x : G) := x^2 = 1
  let P (x y : G) := I y ∧ I (x*y)
  have hP (x : G) : (Fintype.card G : ℝ)/2 < mass (P x) := by
    have hm := and_lower I (fun y => I (Equiv.mulLeft x y))
    rw [perm] at hm
    change 3*(Fintype.card G : ℝ) < 4*mass I at hd
    change mass I + mass I - Fintype.card G ≤ mass (P x) at hm
    linarith
  -- For an involution x, the centralizer contains every y in P x. For each z,
  -- two translates of P x overlap, giving both y and y*z in P x.
  have central (x : G) (hx : I x) (z : G) : Commute x z := by
    have hm := and_lower (P x) (fun y => P x (Equiv.mulRight z y))
    rw [perm] at hm
    have hp := hP x
    obtain ⟨y,⟨hy,hxy⟩,hyz,hxyz⟩ := exists_of_pos (lt_of_lt_of_le (by linarith only [hp]) hm)
    have c₁ := involutions_commute hx hy hxy
    have c₂ : Commute x (y*z) := involutions_commute hx hyz hxyz
    simpa using c₁.inv_right.mul_right c₂
  have hz (z : G) : z^2 = 1 := by
    have h0 : (0 : ℝ) ≤ (Fintype.card G : ℝ)/2 := by positivity
    obtain ⟨y,hy,hzy⟩ := exists_of_pos (h0.trans_lt (hP z))
    have hm := (central y hy z).symm.mul_pow 2
    change y^2 = 1 at hy
    change (z*y)^2 = 1 at hzy
    rw [hy, hzy, mul_one] at hm
    exact hm.symm
  have h2 : IsPGroup 2 G := fun z => ⟨1, by simpa using hz z⟩
  simpa only [Nat.card_eq_fintype_card] using h2.exists_card_eq

end
end E713.Latin.GroupRounding
