import Submission.Nine
import Submission.Labels

/-! The cubic character for `y² = x³ + 9`. -/

namespace Erdos672.Cubic.Nine

variable {x y u v a b : ℚ} {A B D X : ℤ}

private theorem labels36 (hp : A ≠ 0) (hq : B ≠ 0) (he : A*B = X^3)
    (hc : IsCoprime A D) (hd : B-A = 6*D^3) : label 3 A.natAbs ∣ 36 := by
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  have ha := Int.natAbs_pos.mpr hp
  rw [← Nat.factorization_le_iff_dvd (label_pos _ _).ne' (by decide : 36 ≠ 0)]
  intro p
  by_cases hpr : p.Prime
  · by_cases hv : p ∣ label 3 A.natAbs
    · have hb := label_dvd_other ha (Int.natAbs_pos.mpr hq) h hpr hv
      have hau : (p:ℤ) ∣ A := Int.natAbs_dvd_natAbs.mp (by simpa using hv.trans (label_dvd 3 ha))
      have hbu : (p:ℤ) ∣ B := Int.natAbs_dvd_natAbs.mp (by simpa using hb)
      have h6 := ((hc.of_isCoprime_of_dvd_left hau).pow_right (n := 3)).dvd_of_dvd_mul_right
        (show (p:ℤ) ∣ 6*D^3 by rw [← hd]; exact dvd_sub hbu hau)
      have h6' : p ∣ 6 := by exact_mod_cast h6
      have hh : p^2 ∣ 36 := pow_dvd_pow_of_dvd h6' 2
      have hm := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpr.ne_zero) (by decide)).mpr hh p
      rw [hpr.factorization_pow, Finsupp.single_eq_same] at hm
      change (label 3 A.natAbs).factorization p ≤ _
      rw [label_val]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hv]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _

theorem unit_class (h : y^2 = x^3 + 9) (hx : x ≠ 0) :
    ∃ m : ℕ, m ∣ 36 ∧ ∃ s : ℚ, y-3 = m*s^3 := by
  obtain ⟨X,Y,D,hp⟩ := rep_exists (x := x) (y := y) 9 (by push_cast; exact h)
  let A := Y-3*D^3
  let B := Y+3*D^3
  have he : A*B = X^3 := by unfold A B; linarith [hp.eqn]
  have hx' : X ≠ 0 := by intro hn; apply hx; rw [hp.fx,hn]; simp
  have hab : A ≠ 0 ∧ B ≠ 0 := mul_ne_zero_iff.mp (he ▸ (pow_ne_zero 3 hx'))
  have hc : IsCoprime A D := co_congr hp.cy ⟨-3*D^2, by unfold A; ring⟩
  have hD := hp.pos
  have hd : (D:ℚ) ≠ 0 := by positivity
  refine ⟨_, labels36 hab.1 hab.2 he hc (by unfold B A; ring), ?_⟩
  obtain ⟨r,hr⟩ := label_spec 3 (Int.natAbs_pos.mpr hab.1)
  have hf : y-3 = (A:ℚ)/D^3 := by rw [hp.fy]; unfold A; push_cast; field_simp
  rw [hf]
  rcases Int.natAbs_eq A with ha | ha
  · refine ⟨r/D, ?_⟩
    conv_lhs => rw [ha,hr]
    push_cast; ring
  · refine ⟨-(r:ℚ)/D, ?_⟩
    conv_lhs => rw [ha,hr]
    push_cast; ring

theorem class_move (h : y^2 = x^3+9) (h' : v^2 = u^3+9)
    (hx : x ≠ u) (ha : b^2 = a^3 + 9) (hn : a ≠ 0)
    (hX : a = ((y-v)/(x-u))^2 - x - u) (hY : b = -((y-v)/(x-u))*(a-x)-y)
    (hh : (∃ t : ℚ, t ≠ 0 ∧ (y-3)*(v-3) = t^3) ∨ (∃ t : ℚ, t ≠ 0 ∧ (y+3)*(v+3) = t^3)) :
    ∃ w : ℚ, b-3 = w^3 := by
  rcases hh with ⟨t,ht',ht⟩ | ⟨t,ht',ht⟩
  · obtain ⟨l,hl⟩ := line h h' hx (by norm_num : (3:ℚ)^2 = 9) hX hY
    rw [ht] at hl
    have he : l ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 3 ≠ 0), mul_eq_zero] at hl
      have he := hl.resolve_left (pow_ne_zero _ ht')
      exact pow_ne_zero 3 hn (by nlinarith)
    refine ⟨-a*t/l, ?_⟩
    rw [div_pow,mul_pow,eq_div_iff (pow_ne_zero 3 he),← hl]
    linear_combination -t^3 * ha
  · obtain ⟨l,hl⟩ := line h h' hx (by norm_num : (-3:ℚ)^2 = 9) hX hY
    simp only [sub_neg_eq_add] at hl
    rw [ht] at hl
    refine ⟨-l/t, ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero 3 ht'),show (-l)^3 = -(l^3) by ring,← hl]
    ring

end Erdos672.Cubic.Nine
