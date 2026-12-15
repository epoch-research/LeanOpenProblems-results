import Submission.Nine

/-! Strict log-convexity of a height along the sequence of multiples. -/

namespace Erdos672.Cubic.Nine

variable {A B C X Z : ℤ} {x y u v : ℚ}

private theorem prod_bound (ha : 0 < A) (h1 : IsCoprime A B)
    (hs : u + v = ((4*B:ℤ):ℚ) / A) (hp : u*v = (C:ℚ) / A) :
    max (9*A) C ≤ 4 * (ht u * ht v) := by
  let U := u.num
  let V := v.num
  let S : ℤ := u.den
  let T : ℤ := v.den
  have hu : u = (U:ℚ)/S := u.num_div_den.symm
  have hv : v = (V:ℚ)/T := v.num_div_den.symm
  have hs' : 0 < S := by unfold S; positivity
  have ht' : 0 < T := by unfold T; positivity
  have h2 : A*(U*T+V*S) = 4*B*(S*T) := by
    have he : (A:ℚ)*(U*(T:ℚ)+V*(S:ℚ)) = 4*B*((S:ℚ)*T) := by
      rw [hu,hv] at hs
      push_cast at hs; field_simp at hs; linarith
    exact_mod_cast he
  have h3 : A*(U*V) = C*(S*T) := by
    have he : (A:ℚ)*(U*(V:ℚ)) = C*((S:ℚ)*T) := by
      rw [hu,hv] at hp
      field_simp at hp; linarith
    exact_mod_cast he
  have hd : A ∣ 4*(S*T) := h1.dvd_of_dvd_mul_left ⟨U*T+V*S, by rw [h2]; ring⟩
  have hle := Int.le_of_dvd (show 0 < 4*(S*T) by positivity) hd
  have hl : 3*S*(3*T) ≤ ht u * ht v := mul_le_mul (le_max_right ..) (le_max_right ..)
    (by positivity) (ht_pos u).le
  have hl' : U*V ≤ ht u * ht v := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (le_max_left ..) (le_max_left ..) (abs_nonneg _) (ht_pos u).le)
  apply max_le (by linarith)
  apply (mul_le_mul_iff_right₀ (show 0 < S*T by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left hl' ha.le,
    mul_le_mul_of_nonneg_right hle (mul_pos (ht_pos u) (ht_pos v)).le]

private theorem strictly (hz : 0 < Z) :
    4 * (max |X| (3*Z))^2 < max (9*(X+2*Z)^2) (4*X^2-36*X*Z+72*Z^2) := by
  by_cases hx : Z ≤ X
  · apply lt_max_of_lt_left
    rw [abs_of_pos (hz.trans_le hx)]
    rcases le_total X (3*Z) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  apply lt_max_of_lt_right
  rcases le_total |X| (3*Z) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h, sq_abs]; nlinarith

private theorem bound_both (hx : x ≠ -2) (hy : y^2 = x^3+9)
    (hu : u = ((y-(-1))/(x-(-2)))^2-x-(-2))
    (hv : v = ((y-1)/(x-(-2)))^2-x-(-2)) : ht x ^ 2 < ht u * ht v := by
  let X := x.num
  let Z : ℤ := x.den
  have hZ : 0 < Z := by unfold Z; positivity
  have he : x = (X:ℚ)/Z := x.num_div_den.symm
  have hi : X+2*Z ≠ 0 := by
    intro h; apply hx
    rw [he, div_eq_iff (by positivity)]
    have he' : (X:ℚ)+2*Z = 0 := by exact_mod_cast h
    linarith
  have hq : (X:ℚ)+2*Z ≠ 0 := by exact_mod_cast hi
  have ha : IsCoprime (X+2*Z) Z := by simpa using reduced x
  have hc : IsCoprime (-X^2+2*X*Z+9*Z^2) (X+2*Z) := by
    apply co_congr (ha.symm.pow_left (m := 2))
    exact ⟨-X+4*Z, by ring⟩
  have hh : x-(-2) ≠ 0 := sub_ne_zero.mpr hx
  have hs : u+v = ((4*(-X^2+2*X*Z+9*Z^2):ℤ):ℚ)/(((X+2*Z)^2:ℤ):ℚ) := by
    calc
      _ = (-4*x^2+8*x+36)/(x-(-2))^2 := by
        rw [hu, hv]; field_simp; linear_combination 2*hy
      _ = _ := by rw [he]; push_cast; field_simp; ring
  have hp : u*v = ((4*X^2-36*X*Z+72*Z^2:ℤ):ℚ)/(((X+2*Z)^2:ℤ):ℚ) := by
    calc
      _ = (4*x^2-36*x+72)/(x-(-2))^2 := by
        rw [hu, hv, plus_x hy (by norm_num : (-1:ℚ)^2 = (-2:ℚ)^3+9) hx,
          plus_x hy (by norm_num : (1:ℚ)^2 = (-2:ℚ)^3+9) hx]
        field_simp; linear_combination -4*hy
      _ = _ := by rw [he]; push_cast; field_simp; ring
  have h := (strictly (X := X) hZ).trans_le (prod_bound (sq_pos_of_ne_zero hi) hc.symm.pow_left hs hp)
  exact (mul_lt_mul_iff_right₀ (show (0:ℤ) < 4 by decide)).mp h

private theorem hg : H G = 3 := by decide
private theorem h2g : H (G+G) = 40 := by rw [double_G, H_pt]; decide

private theorem convex (P : Pt) : H P ^ 2 < H (P+G) * H (P-G) := by
  rcases pt_cases P with h | ⟨x,y,h,rfl⟩
  · simp [h, hg]
  by_cases he : x = -2
  · rcases (pt_x (h := h) (v := -1) (u := -2) (h' := by norm_num)).mp he with h1 | h1
    · change pt x y h = G at h1
      rw [h1, sub_self, H_zero, hg, h2g]; decide
    · change pt x y h = -G at h1
      rw [h1, H_neg, neg_add_cancel, H_zero, show (-G)-G = -(G+G) by abel, H_neg, hg, h2g]; decide
  obtain ⟨u,a,ha,hu,hU,_⟩ := plus h (by norm_num : (-1:ℚ)^2 = (-2:ℚ)^3+9) he
  obtain ⟨v,b,hb,hv,hV,_⟩ := plus h (by norm_num : (1:ℚ)^2 = (-2:ℚ)^3+9) he
  have hn : -G = pt (-2) 1 (by norm_num) := by
    unfold G; rw [neg_pt]; norm_num
  rw [sub_eq_add_neg, hn, hv, show pt x y h+G = _ from hu]
  exact bound_both he h hU hV

private theorem growth (k : ℕ) : 3 * H (k • G) ≤ H ((k+1) • G) := by
  induction k with
  | zero => simp [hg]
  | succ k ih =>
    have hc := convex ((k+1) • G)
    rw [← succ_nsmul, succ_nsmul G k, add_sub_cancel_right] at hc
    rw [← succ_nsmul] at hc
    have hp := H_pos (k • G)
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [mul_le_mul_of_nonneg_right ih (H_pos ((k+1) • G)).le]

private theorem diff (j k : ℕ) (hj : j < k) : 3 * H (j • G) ≤ H (k • G) := by
  have le : Monotone fun i : ℕ => H (i • G) := by
    apply monotone_nat_of_le_succ
    intro i
    linarith [growth i, H_pos (i • G)]
  exact (growth j).trans (le hj)

private theorem unsigned (m : ℤ) : m • G = m.natAbs • G ∨ m • G = -(m.natAbs • G) := by
  rcases Int.natAbs_eq m with hm | hm
  · left; exact (congrArg (fun n : ℤ => n • G) hm).trans (natCast_zsmul G _)
  · right; exact (congrArg (fun n : ℤ => n • G) hm).trans (by rw [neg_zsmul, natCast_zsmul])

theorem gap {P Q : Pt} (hp : ∃ m : ℤ, P = m • G) (hq : ∃ m : ℤ, Q = m • G)
    (hl : H P < 3 * H Q) (hr : H Q < 3 * H P) : P = Q ∨ P = -Q := by
  obtain ⟨m,rfl⟩ := hp
  obtain ⟨n,rfl⟩ := hq
  have he (i : ℤ) : H (i • G) = H (i.natAbs • G) := by
    rcases unsigned i with h | h <;> rw [h] ; simp
  rw [he m, he n] at hl hr
  have hm : m.natAbs = n.natAbs := le_antisymm
    (not_lt.mp fun h => hl.not_ge (diff _ _ h)) (not_lt.mp fun h => hr.not_ge (diff _ _ h))
  rcases unsigned m with h | h <;> rcases unsigned n with h' | h' <;> rw [h,h',hm] <;> simp

end Erdos672.Cubic.Nine
