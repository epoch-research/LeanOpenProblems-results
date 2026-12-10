import Submission.Common

/-! Density threshold for the projected graph. -/

namespace E571.Sparse

/-- A graph on at most `2*K*d` vertices with at least `d^(k+2)/(B*n)`
edges beats the old threshold as soon as `d ≥ U*n^(1/(k+1-x))`.
We use a strict margin in choosing `U`; no division by `K`, `B` or a
cardinality of a projected vertex or edge set is needed. -/
theorem density_threshold (k K B : ℕ) {x C : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hC : 0 < C) :
    ∃ U : ℝ, 0 < U ∧ ∀ n d w e : ℕ, 0 < n → 1 ≤ d →
      U*(n : ℝ)^(1/((k : ℝ)+1-x)) ≤ d → w ≤ 2*K*d → d^(k+2) ≤ B*n*e →
      C*(w : ℝ)^(1+x) < e := by
  let t := (k : ℝ)+1-x
  let J := 2*(K : ℝ)
  let Z := (B : ℝ)*C*J^(1+x)
  have ht : 0 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hZ : 0 < Z+1 := by dsimp [Z]; positivity
  let U := (Z+1)^t⁻¹
  have hU : 0 < U := Real.rpow_pos_of_pos hZ _
  refine ⟨U,hU,?_⟩
  intro n d w e hn hd hscale hw he
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : 0 ≤ 1+x := by linarith
  have hp : (Z+1)*(n : ℝ) ≤ (d : ℝ)^t := calc
    _ = (U*(n : ℝ)^(1/t))^t := by
      rw [Real.mul_rpow hU.le (Real.rpow_nonneg hn'.le _), one_div,
        Real.rpow_inv_rpow hn'.le ht.ne']
      dsimp only [U]; rw [Real.rpow_inv_rpow hZ.le ht.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale ht.le
  have hfactor : (d : ℝ)^t * (d : ℝ)^(1+x) = (d : ℝ)^(k+2) := by
    rw [← Real.rpow_add hd', show t+(1+x) = ((k+2 : ℕ) : ℝ) by dsimp [t]; push_cast; ring,
      Real.rpow_natCast]
  have hvertices : (w : ℝ)^(1+x) ≤ J^(1+x)*(d : ℝ)^(1+x) := calc
    _ ≤ (J*(d : ℝ))^(1+x) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [J]; exact_mod_cast hw) hr
    _ = _ := Real.mul_rpow hJ hd'.le
  by_contra! hfree
  have hlt : (d : ℝ)^(k+2) < (d : ℝ)^(k+2) := calc
    _ ≤ (B : ℝ)*n*e := by exact_mod_cast he
    _ ≤ (B : ℝ)*n*(C*(J^(1+x)*(d : ℝ)^(1+x))) := mul_le_mul_of_nonneg_left
      (hfree.trans (mul_le_mul_of_nonneg_left hvertices hC.le)) (by positivity)
    _ = Z*n*(d : ℝ)^(1+x) := by dsimp only [Z]; ring
    _ < (Z+1)*n*(d : ℝ)^(1+x) := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (lt_add_one Z) hn') (Real.rpow_pos_of_pos hd' _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hd'.le _)).trans_eq hfactor
  exact hlt.false

end E571.Sparse
