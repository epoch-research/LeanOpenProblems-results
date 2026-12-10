import Submission.EG184.Defs

/-! # The bulk oracle budget, including rounding of the interior cap -/

namespace EG184.Bulk

/-- `a` saturated vertices have already consumed at least `a*T` interior uses.
After scaling by `R³`, each of the heavy, saturated, and local-plus-degree terms
costs at most `n`. In particular we can afford all three simultaneously. -/
theorem oracle_budget {n R T M N d a f u : ℕ}
    (hR : 100 ≤ R) (hn : R^200 ≤ n) (hT : T = n / R^10) (hM : M = 4*R^2)
    (hd : d*R^70 ≤ 2*n) (hN : N*R^80 ≤ 2*n^2) (ha : a*T ≤ N*M)
    (hf : f ≤ d + a + (2*T + T*M)) (hu : u ≤ 4*T) :
    ((f + u : ℕ) : ℝ) ≤ (n : ℝ) / (2*(R : ℝ)^2) := by
  have pos : 0 < R := by omega
  have powle {i j : ℕ} (h : i ≤ j) : R^i ≤ R^j := Nat.pow_le_pow_right pos h
  have absorb {c i j : ℕ} (hc : c ≤ R) (h : i+1 ≤ j) : c*R^i ≤ R^j := calc
    c*R^i ≤ R*R^i := Nat.mul_le_mul_right _ hc
    _ = R^(i+1) := (pow_succ' ..).symm
    _ ≤ R^j := powle h
  have h₁₀ : R^10 ≤ n := (powle (by decide : 10 ≤ 200)).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (pow_pos pos 10) h₁₀
  have hTpos : 0 < T := hT ▸ Nat.div_pos h₁₀ (pow_pos pos 10)
  have floor_lo : n ≤ 2*T*R^10 := calc
    n ≤ R^10*(T+1) := hT ▸ (Nat.lt_mul_div_succ n (pow_pos pos 10)).le
    _ ≤ R^10*(T+T) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have floor_hi : T*R^10 ≤ n := hT ▸ Nat.div_mul_le_self ..
  have heavy : d*R^3 ≤ n := by
    have h := (Nat.mul_le_mul_left d (absorb (by omega : 2 ≤ R) (by decide : 3+1 ≤ 70))).trans hd
    apply Nat.le_of_mul_le_mul_right (c := 2) _ (by decide)
    calc d*R^3*2 = d*(2*R^3) := by ring
         _ ≤ 2*n := h
         _ = _ := Nat.mul_comm ..
  have sat : a*R^3 ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := n*R^80) _ (by positivity)
    calc
      a*R^3*(n*R^80) = (a*R^3*R^80)*n := by ring
      _ ≤ (a*R^3*R^80)*(2*T*R^10) := Nat.mul_le_mul_left _ floor_lo
      _ = (a*T)*(2*R^13*R^80) := by ring
      _ ≤ (N*M)*(2*R^13*R^80) := Nat.mul_le_mul_right _ ha
      _ = (N*R^80)*(8*R^15) := by rw [hM]; ring
      _ ≤ (2*n^2)*(8*R^15) := Nat.mul_le_mul_right _ hN
      _ = n^2*(16*R^15) := by ring
      _ ≤ n^2*R^80 := Nat.mul_le_mul_left _ (absorb (by omega) (by decide))
      _ = _ := by ring
  have loc : ((2*T + T*M) + 4*T)*R^3 ≤ n := calc
    _ = T*(6*R^3+4*R^5) := by rw [hM]; ring
    _ ≤ T*(6*R^5+4*R^5) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (powle (by decide : 3 ≤ 5))) _)
    _ = T*(10*R^5) := by ring
    _ ≤ T*R^10 := Nat.mul_le_mul_left _ (absorb (by omega) (by decide))
    _ ≤ n := floor_hi
  have total : (f+u)*R^3 ≤ 3*n := calc
    _ ≤ (d+a+((2*T+T*M)+4*T))*R^3 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 3*n := by simp only [Nat.add_mul] at loc ⊢; omega
  have hsmall : (f+u)*(2*R^2) ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := 3) _ (by decide)
    calc (f+u)*(2*R^2)*3 = (f+u)*(6*R^2) := by ring
         _ ≤ (f+u)*R^3 := Nat.mul_le_mul_left _ (absorb (by omega) (by decide))
         _ ≤ 3*n := total
         _ = _ := Nat.mul_comm ..
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hsmall)

end EG184.Bulk
