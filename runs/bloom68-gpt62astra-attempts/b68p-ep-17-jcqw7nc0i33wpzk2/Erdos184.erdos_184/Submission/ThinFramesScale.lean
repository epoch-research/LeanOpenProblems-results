import Submission.ThinFramesBatches

/-! # Integral price estimates for the thin-edge ledger -/

set_option exponentiation.threshold 10000

namespace EG184.ThinFrames

variable (g : Region)

theorem two_le_D : 2 ≤ g.D := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  apply (Nat.le_div_iff_mul_le (pow_pos hp0 16)).mpr
  calc
    2*g.p^16 ≤ g.p*g.p^16 := Nat.mul_le_mul_right _ (by omega)
    _ = g.p^17 := by ring
    _ ≤ g.p^10000 := Nat.pow_le_pow_right hp0 (by decide)
    _ ≤ _ := g.core.p_upper

/-- Even paying the color overhead for `h²` pairs only costs `O(s)`. -/
theorem pair_budget : g.us.card^2 * g.D ≤ g.s := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  apply le_trans _ g.core.W_card
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*g.p)).mpr
  calc
    _ ≤ ((g.p^7)^2 * g.D) * (g.p*g.p) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g.cls.class_count 2)) (Nat.mul_le_mul_right _ (by omega))
    _ = g.D*g.p^16 := by ring
    _ ≤ _ := Nat.div_mul_le_self ..

/-- Account for both floors: `D = m / p^16`, and the actual full-batch
size is the even number `2*(D/2)`. -/
theorem edge_budget {n : ℕ} (hn : n ≤ g.m^2 / g.p^34) : n / width g ≤ g.s := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hm0 : 0 < g.m := (pow_pos hp0 10000).trans_le g.core.p_upper
  have h16 : g.p^16 ≤ g.m := (Nat.pow_le_pow_right hp0 (by decide : 16 ≤ 10000)).trans g.core.p_upper
  have hD := two_le_D g
  have cover : g.m ≤ 4*g.p^16*width g := calc
    _ ≤ 2*g.p^16*g.D := Classes.floor_cover (pow_pos hp0 16) h16
    _ ≤ (2*g.p^16)*(2*width g) := Nat.mul_le_mul_left _ (by unfold width; omega)
    _ = _ := by ring
  have coef : 8*g.p^17 ≤ g.p^34 := calc
    _ ≤ g.p*g.p^17 := Nat.mul_le_mul_right _ (by omega)
    _ = g.p^18 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp0 (by decide)
  have room : (2*g.p)*g.m ≤ width g*g.p^34 := calc
    _ ≤ (2*g.p)*(4*g.p^16*width g) := Nat.mul_le_mul_left _ cover
    _ = width g*(8*g.p^17) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ coef
  apply le_trans _ g.core.W_card
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*g.p)).mpr
  apply Nat.le_of_mul_le_mul_right (c := g.m) _ hm0
  calc
    _ = (n/width g)*((2*g.p)*g.m) := Nat.mul_assoc ..
    _ ≤ (n/width g)*(width g*g.p^34) := Nat.mul_le_mul_left _ room
    _ = ((n/width g)*width g)*g.p^34 := (Nat.mul_assoc ..).symm
    _ ≤ n*g.p^34 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ ≤ g.m^2 := (Nat.le_div_iff_mul_le (pow_pos hp0 34)).mp hn
    _ = _ := pow_two _

end EG184.ThinFrames
