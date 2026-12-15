import Submission.Shot

/-! # Rank bounds for pairs of shots and trials -/

namespace Erdos1083

section
variable {a b p q i j : ℕ}

theorem shot_arith (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hi : i+1 ≤ a+b) (hj : j+1 ≤ a+b) (h : (a-1)*p*j + (b-1)*q*i < i*j) :
    p = 1 ∧ q = 1 ∧ (i+1 = a+b ∨ j+1 = a+b) := by
  -- Bound both terms below using the smaller of the two ranks.
  have lt : (a-1)*p + (b-1)*q < max i j := by
    apply Nat.lt_of_mul_lt_mul_right (a := min i j)
    rw [add_mul, max_mul_min]
    exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul_left _ (min_le_right i j))
      (Nat.mul_le_mul_left _ (min_le_left i j))) h
  have hp' := Nat.le_mul_of_pos_right (a-1) hp
  have hq' := Nat.le_mul_of_pos_right (b-1) hq
  have hp2 : p < 2 := Nat.lt_of_mul_lt_mul_left (a := a-1) (by omega)
  have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left (a := b-1) (by omega)
  omega

theorem shot_arith' (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hi : i+1 ≤ a+b) (hj : j+1 ≤ a+b) (h : (a-1)*p*j + (b-1)*q*i < i*j)
    (hab : a ≤ b) : j+2 ≥ a+b := by
  obtain ⟨rfl, rfl, e⟩ := shot_arith ha hb hp hq hi hj h
  by_contra! hj'
  have h' := Nat.mul_le_mul_left b (show j+2 ≤ i by omega)
  rw [mul_add] at h'
  rw [mul_one, mul_one, Nat.sub_mul b, one_mul] at h
  conv_rhs at h => rw [show i = a-1 + b by omega, add_mul]
  omega

end

variable {K : Type} [Field K] {I : Type} [Fintype I] {F : Subfield K}
  {B : LinearMap.BilinForm K (I → K)} {X Y : Plane I K} {x y : Finset K} {d a b : ℕ}

theorem Trial.ranks (h : Trial F B X Y x y d a b) (hf : ¬Free F x y) :
    a < rk F x ∧ b < rk F y :=
  ⟨lt_of_not_ge fun hr => h.ban.small_left (Nat.le_of_succ_le h.hb) hr hf,
   lt_of_not_ge fun hr => h.ban.swap.small_left (Nat.le_of_succ_le h.ha) hr (fun e => hf e.symm)⟩

theorem Trial.not_def (h : Trial F B X Y x y d a b) : ¬DefOver F X := by
  intro hx
  have hy : Perp B (hull F Y) X := hull_le (hx.ann h.form) (h.edge.swap h.sym)
  exact h.no ((hy.swap h.sym).sub (hull_le hx le_rfl) le_rfl)

end Erdos1083
