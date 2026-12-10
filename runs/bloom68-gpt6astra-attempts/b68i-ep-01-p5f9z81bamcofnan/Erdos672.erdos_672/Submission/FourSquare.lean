/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# Euler's four-factor arithmetic-progression theorem

`Erdos672FourSquare.four_factors_ne_square` proves that
`n * (n + d) * (n + 2 * d) * (n + 3 * d)` is not a square for positive natural
numbers `n` and `d`, without a coprimality assumption. The rational version is
`Erdos672FourSquare.four_factors_ne_square_rat`.

This is only the length-four, exponent-two base case, not the full Erdős 672 problem.

## Proof

We use an explicit elementary 2-descent on `y² = x(x - 1)(x - 9)`, which is
2-isogenous to `y² = x(x + 1)(x + 4)`.

* Squarefree extraction shows that a positive `x` has squareclass 1 or 3.
  A calculation modulo 9 excludes squareclass 3.
* For `0 < x < 1`, the two negative root differences have common squareclass
  -1 or -2. One of `9 / x` and `(9 - x) / (1 - x)` therefore has all three
  root differences square and is greater than 9.
* Clearing these squares gives `Good a b c d`: `a² = b² + c² = d² + 9c²`,
  with `c,d > 0`. From such a solution, the point with
  `x = (a + d)/(a + b)` and `y = (a + d)(b - d)/((a + b)c)` lies on the curve
  with `0 < x < 1`. Normalizing it gives a new solution with `a'² < 18a`.
  A kernel-checked finite calculation excludes `a ≤ 18`, so `a' < a`.
  Strong induction on `a` completes the infinite descent.
* A square four-factor product gives a point on this curve with
  `x = 9(n + d)(n + 2d)/(n(n + 3d)) > 9`, which the descent excludes.

The finite calculations use kernel reduction. The global result comes from
`good_descent` and `Nat.strong_induction_on`, not from a bounded search.
-/

namespace Erdos672FourSquare

lemma positive_rat_repr {x : ℚ} (hx : 0 < x) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ x = (m : ℚ) / n := by
  refine ⟨x.num.natAbs, x.den, ?_, x.den_pos, x.reduced, ?_⟩
  · exact Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hx))
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr hx)]
    exact x.num_div_den.symm

lemma square_cancel_rat {u z : ℚ} (hu : u ≠ 0) (h : IsSquare (u ^ 2 * z)) :
    IsSquare z := by
  have he : u ^ 2 * z / u ^ 2 = z := by field_simp
  simpa only [he] using h.div (IsSquare.sq u)

lemma square_cancel_int {u z : ℤ} (hu : u ≠ 0) (h : IsSquare (u ^ 2 * z)) :
    IsSquare z := by
  apply Rat.isSquare_intCast_iff.mp
  apply square_cancel_rat (u := (u : ℚ)) (by exact_mod_cast hu)
  exact_mod_cast h

lemma squarefree_dvd_other {s z : ℤ} (hs : Squarefree s) (h : IsSquare (s * z)) :
    s ∣ z := by
  obtain ⟨r, hr⟩ := h.exists_sq
  have hd : s ∣ r := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (hr ▸ dvd_mul_right s z)
  obtain ⟨t, rfl⟩ := hd
  by_cases hzero : s = 0
  · subst s
    exact False.elim (not_squarefree_zero hs)
  · refine ⟨t ^ 2, ?_⟩
    apply mul_left_cancel₀ hzero
    linear_combination hr

/-- The squarefree part of a positive curve coordinate is supported on 3. -/
lemma sqclass_support {m n s u : ℕ} (hmn : m.Coprime n)
    (hs : Squarefree s) (hu0 : u ≠ 0) (hu : u ^ 2 * s = m * n)
    (h : IsSquare ((m : ℤ) * n * ((m : ℤ) - n) * ((m : ℤ) - 9 * n))) : s ∣ 9 := by
  have hmnI : IsCoprime (m : ℤ) (n : ℤ) := hmn.isCoprime
  have hnc1 : IsCoprime (n : ℤ) ((m : ℤ) - n) := by
    convert hmnI.symm.add_mul_right_right (-1) using 2 <;> first | rfl | ring
  have hnc9 : IsCoprime (n : ℤ) ((m : ℤ) - 9 * n) := by
    convert hmnI.symm.add_mul_right_right (-9) using 2 <;> rfl
  have hsq : IsSquare ((s : ℤ) * (((m : ℤ) - n) * ((m : ℤ) - 9 * n))) := by
    apply square_cancel_int (u := (u : ℤ)) (by exact_mod_cast hu0)
    convert! h using 1
    have huI : (u : ℤ) ^ 2 * s = (m : ℤ) * n := by exact_mod_cast hu
    linear_combination (((m : ℤ) - n) * ((m : ℤ) - 9 * n)) * huI
  have hsd : (s : ℤ) ∣ ((m : ℤ) - n) * ((m : ℤ) - 9 * n) :=
    squarefree_dvd_other (Int.squarefree_natCast.mpr hs) hsq
  have hsn : IsCoprime (s : ℤ) (n : ℤ) :=
    (hnc1.mul_right hnc9).symm.of_isCoprime_of_dvd_left hsd
  have hsmn : (s : ℤ) ∣ (m : ℤ) * n := by
    refine ⟨(u : ℤ) ^ 2, ?_⟩
    have := congrArg (fun k : ℕ => (k : ℤ)) hu
    push_cast at this
    nlinarith
  have hsm : (s : ℤ) ∣ (m : ℤ) := hsn.dvd_of_dvd_mul_right hsmn
  have hsc : IsCoprime (s : ℤ) ((m : ℤ) - n) := by
    have hc : IsCoprime (m : ℤ) ((m : ℤ) - n) := by
      convert hmnI.neg_right.add_mul_right_right 1 using 2 <;> first | rfl | ring
    exact hc.of_isCoprime_of_dvd_left hsm
  have hsm9 := hsc.dvd_of_dvd_mul_left hsd
  have hs9n : (s : ℤ) ∣ 9 * (n : ℤ) := by
    convert dvd_sub hsm hsm9 using 2 <;> first | rfl | ring
  exact_mod_cast hsn.dvd_of_dvd_mul_right hs9n

/-- Before the local obstruction at 3, the only possible positive squareclasses are 1 and 3. -/
lemma curve_sqclass {x y : ℚ} (hx : 0 < x)
    (h : y ^ 2 = x * (x - 1) * (x - 9)) :
    ∃ s : ℕ, (s = 1 ∨ s = 3) ∧ ∃ r : ℚ, r ≠ 0 ∧ x = s * r ^ 2 := by
  obtain ⟨m, n, hm, hn, hmn, rfl⟩ := positive_rat_repr hx
  obtain ⟨s, u, hs0, hu0, hu, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hm hn)
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  have hclear : IsSquare ((m : ℤ) * n * ((m : ℤ) - n) * ((m : ℤ) - 9 * n)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y * (n : ℚ) ^ 2, ?_⟩
    push_cast
    field_simp at h
    linear_combination -(n : ℚ) * h
  have hsd : s ∣ 9 := sqclass_support hmn hs (ne_of_gt hu0) hu hclear
  have hsc : s = 1 ∨ s = 3 := by
    have hle : s ≤ 9 := Nat.le_of_dvd (by decide) hsd
    interval_cases s <;> norm_num at *
    have hh := hs 3 (by decide : 3 * 3 ∣ (9 : ℕ))
    norm_num at hh
  refine ⟨s, hsc, (u : ℚ) / n, div_ne_zero (by positivity) hnQ, ?_⟩
  have huQ : (u : ℚ) ^ 2 * s = (m : ℚ) * n := by exact_mod_cast hu
  field_simp
  linear_combination -huQ

/-- The finite local obstruction used to eliminate squareclass 3. -/
lemma quartic_mod_nine (a b c : ZMod 9)
    (h : c ^ 2 = 3 * a ^ 4 - 10 * a ^ 2 * b ^ 2 + 3 * b ^ 4) :
    a ^ 2 = 0 ∧ b ^ 2 = 0 := by
  have hf : ∀ a b c : ZMod 9,
      c ^ 2 = 3 * a ^ 4 - 10 * a ^ 2 * b ^ 2 + 3 * b ^ 4 →
      a ^ 2 = 0 ∧ b ^ 2 = 0 := by decide
  exact hf a b c h

/-- The squareclass-3 covering has no rational point, by reduction modulo 9. -/
lemma no_three_quartic (r t : ℚ) : t ^ 2 ≠ 3 * r ^ 4 - 10 * r ^ 2 + 3 := by
  intro h
  have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hclear : IsSquare (3 * r.num ^ 4 - 10 * r.num ^ 2 * (r.den : ℤ) ^ 2 +
      3 * (r.den : ℤ) ^ 4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨t * (r.den : ℚ) ^ 2, ?_⟩
    push_cast
    rw [← r.num_div_den] at h
    field_simp at h
    linear_combination -h
  obtain ⟨w, hw⟩ := hclear.exists_sq
  have hmod : (w : ZMod 9) ^ 2 = 3 * (r.num : ZMod 9) ^ 4 -
      10 * (r.num : ZMod 9) ^ 2 * (r.den : ZMod 9) ^ 2 + 3 * (r.den : ZMod 9) ^ 4 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) hw.symm
    push_cast at hh
    exact hh
  obtain ⟨ha, hb⟩ := quartic_mod_nine _ _ _ hmod
  have hd9a : (9 : ℤ) ∣ r.num ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact ha
  have hd9b : (9 : ℤ) ∣ (r.den : ℤ) ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hb
  have hd3a : (3 : ℤ) ∣ r.num := Int.Prime.dvd_pow' (by decide : Nat.Prime 3)
    ((by decide : (3 : ℤ) ∣ 9).trans hd9a)
  have hd3b : (3 : ℤ) ∣ (r.den : ℤ) := Int.Prime.dvd_pow' (by decide : Nat.Prime 3)
    ((by decide : (3 : ℤ) ∣ 9).trans hd9b)
  have hu := r.isCoprime_num_den.isUnit_of_dvd' hd3a hd3b
  norm_num [Int.isUnit_iff] at hu

/-- Every positive rational x-coordinate on the isogenous curve is a square. -/
lemma curve_x_square {x y : ℚ} (hx : 0 < x)
    (h : y ^ 2 = x * (x - 1) * (x - 9)) : IsSquare x := by
  obtain ⟨s, hs, r, hr, he⟩ := curve_sqclass hx h
  rcases hs with rfl | rfl
  · simpa [he] using IsSquare.sq r
  · exfalso
    apply no_three_quartic r (y / (3 * r))
    rw [he] at h
    field_simp
    linear_combination h

lemma gap_eight_sqclass_nat {m n : ℕ} (hm : 0 < m)
    (hmn : m.Coprime n) (hnsq : IsSquare n)
    (h : IsSquare (m * (m + 8 * n))) :
    IsSquare ((m : ℚ) / n) ∨ IsSquare (2 * ((m : ℚ) / n)) := by
  obtain ⟨s, u, hs0, hu0, hu, hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  have huI : (u : ℤ) ^ 2 * s = (m : ℤ) := by exact_mod_cast hu
  have hsq : IsSquare ((s : ℤ) * ((m : ℤ) + 8 * n)) := by
    apply square_cancel_int (u := (u : ℤ)) (by exact_mod_cast ne_of_gt hu0)
    have hh : IsSquare ((m : ℤ) * ((m : ℤ) + 8 * n)) := by exact_mod_cast h
    convert! hh using 1
    linear_combination ((m : ℤ) + 8 * n) * huI
  have hsd := squarefree_dvd_other (Int.squarefree_natCast.mpr hs) hsq
  have hsm : (s : ℤ) ∣ (m : ℤ) := ⟨(u : ℤ) ^ 2, by nlinarith [huI]⟩
  have hsn : IsCoprime (s : ℤ) (n : ℤ) := hmn.isCoprime.of_isCoprime_of_dvd_left hsm
  have hs8 : s ∣ 8 := by
    have hsd8 : (s : ℤ) ∣ 8 * (n : ℤ) := by
      convert dvd_sub hsd hsm using 2 <;> first | rfl | ring
    exact_mod_cast hsn.dvd_of_dvd_mul_right hsd8
  have hsc : s = 1 ∨ s = 2 := by
    have hle : s ≤ 8 := Nat.le_of_dvd (by decide) hs8
    interval_cases s <;> norm_num at *
    · have hh := hs 2 (by decide : 2 * 2 ∣ (4 : ℕ))
      norm_num at hh
    · have hh := hs 2 (by decide : 2 * 2 ∣ (8 : ℕ))
      norm_num at hh
  have hnsqQ := Rat.isSquare_natCast_iff.mpr hnsq
  rcases hsc with rfl | rfl
  · left
    apply IsSquare.div _ hnsqQ
    refine ⟨(u : ℚ), ?_⟩
    have hq : (u : ℚ) ^ 2 * 1 = (m : ℚ) := by exact_mod_cast hu
    nlinarith
  · right
    have hsquare : IsSquare ((2 * m : ℕ) : ℚ) := by
      refine ⟨(2 * u : ℕ), ?_⟩
      push_cast
      have hq : (u : ℚ) ^ 2 * 2 = (m : ℚ) := by exact_mod_cast hu
      nlinarith
    convert! hsquare.div hnsqQ using 1
    push_cast
    ring

lemma gap_eight_sqclass {a : ℚ} (ha : 0 < a) (hden : IsSquare a.den)
    (h : IsSquare (a * (a + 8))) : IsSquare a ∨ IsSquare (2 * a) := by
  have hm : 0 < a.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr ha))
  have he : a = (a.num.natAbs : ℚ) / a.den := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr ha)]
    exact a.num_div_den.symm
  have hs : IsSquare (a.num.natAbs * (a.num.natAbs + 8 * a.den)) := by
    apply Rat.isSquare_natCast_iff.mp
    have hh := h.mul (IsSquare.sq (a.den : ℚ))
    convert! hh using 1
    push_cast
    conv_rhs => lhs; rw [he]
    have hn : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    field_simp
  simpa only [← he] using gap_eight_sqclass_nat hm a.reduced hden hs

/-- Normalize a point in the bounded real component using one of two 2-torsion translations. -/
lemma low_curve_normalize {x y : ℚ} (hx : 0 < x) (hx1 : x < 1)
    (h : y ^ 2 = x * (x - 1) * (x - 9)) :
    (IsSquare (9 / x) ∧ IsSquare (9 / x - 1) ∧ IsSquare (9 / x - 9)) ∨
    (IsSquare ((9 - x) / (1 - x)) ∧ IsSquare ((9 - x) / (1 - x) - 1) ∧
      IsSquare ((9 - x) / (1 - x) - 9)) := by
  have hxsq := curve_x_square hx h
  have hx0 : x ≠ 0 := ne_of_gt hx
  have ha0 : 1 - x ≠ 0 := by linarith
  have hproduct : IsSquare ((1 - x) * (9 - x)) := by
    convert! (IsSquare.sq y).div hxsq using 1
    field_simp
    linear_combination -h
  have hden : IsSquare (1 - x).den := by
    simpa using (Rat.isSquare_iff.mp hxsq).2
  have hgap : IsSquare ((1 - x) * ((1 - x) + 8)) := by
    convert! hproduct using 1
    ring
  rcases gap_eight_sqclass (by linarith : 0 < 1 - x) hden hgap with hs1 | hs2
  · have hs9 : IsSquare (9 - x) := by
      convert! hproduct.div hs1 using 1
      field_simp
    left
    refine ⟨(by convert! (IsSquare.sq (3 : ℚ)).div hxsq using 1), ?_, ?_⟩
    · convert! hs9.div hxsq using 1
      field_simp
    · convert! ((IsSquare.sq (3 : ℚ)).mul hs1).div hxsq using 1
      field_simp
      ring
  · have hs9 : IsSquare (2 * (9 - x)) := by
      convert! ((IsSquare.sq (2 : ℚ)).mul hproduct).div hs2 using 1
      field_simp
    right
    refine ⟨?_, ?_, ?_⟩
    · convert! hs9.div hs2 using 1
      field_simp
    · convert! (IsSquare.sq (4 : ℚ)).div hs2 using 1
      field_simp
      ring
    · convert! ((IsSquare.sq (4 : ℚ)).mul hxsq).div hs2 using 1
      field_simp
      ring

/-- Positive integral coordinates of a point with all three root differences square. -/
def Good (a b c d : ℕ) : Prop :=
  0 < c ∧ 0 < d ∧ a ^ 2 = b ^ 2 + c ^ 2 ∧ a ^ 2 = d ^ 2 + 9 * c ^ 2

/-- Clear the three rational squares, keeping the reduced numerator as the height squared. -/
lemma good_of_fullsq {z : ℚ} (hz : 9 < z) (hs : IsSquare z)
    (hs1 : IsSquare (z - 1)) (hs9 : IsSquare (z - 9)) :
    ∃ a b c d : ℕ, Good a b c d ∧ (a : ℤ) ^ 2 = z.num := by
  obtain ⟨A, hA⟩ := (Rat.isSquare_iff.mp hs).1.exists_sq
  obtain ⟨c, hc⟩ := (Rat.isSquare_iff.mp hs).2.exists_sq
  have hc0 : 0 < c := by
    have := z.den_pos
    rw [hc] at this
    nlinarith
  have hdenQ : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hnum : (z.num : ℚ) = z * z.den := by
    have hh := z.num_div_den
    field_simp at hh
    simpa only [mul_comm] using hh
  have hsB : IsSquare (z.num - (z.den : ℤ)) := by
    apply Rat.isSquare_intCast_iff.mp
    convert! hs1.mul (Rat.isSquare_natCast_iff.mpr (Rat.isSquare_iff.mp hs).2) using 1
    push_cast
    linear_combination hnum
  have hsD : IsSquare (z.num - 9 * (z.den : ℤ)) := by
    apply Rat.isSquare_intCast_iff.mp
    convert! hs9.mul (Rat.isSquare_natCast_iff.mpr (Rat.isSquare_iff.mp hs).2) using 1
    push_cast
    linear_combination hnum
  obtain ⟨B, hB⟩ := hsB.exists_sq
  obtain ⟨D, hD⟩ := hsD.exists_sq
  have ha : (A.natAbs : ℤ) ^ 2 = z.num := by
    rw [Int.natCast_natAbs, sq_abs, ← hA]
  have hb : (B.natAbs : ℤ) ^ 2 = z.num - (z.den : ℤ) := by
    rw [Int.natCast_natAbs, sq_abs, ← hB]
  have hd : (D.natAbs : ℤ) ^ 2 = z.num - 9 * (z.den : ℤ) := by
    rw [Int.natCast_natAbs, sq_abs, ← hD]
  have hd0 : 0 < D.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hzero
    have hDq : (z.num : ℚ) - 9 * z.den = (D : ℚ) ^ 2 := by exact_mod_cast hD
    norm_num [hzero] at hDq
    have : 0 < (z.den : ℚ) := by exact_mod_cast z.den_pos
    nlinarith [mul_pos (sub_pos.mpr hz) this]
  have hcI : (z.den : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast hc
  refine ⟨A.natAbs, B.natAbs, c, D.natAbs, ⟨hc0, hd0, ?_, ?_⟩, ha⟩
  · have he : (A.natAbs : ℤ) ^ 2 = (B.natAbs : ℤ) ^ 2 + (c : ℤ) ^ 2 := by
      linarith
    exact_mod_cast he
  · have he : (A.natAbs : ℤ) ^ 2 = (D.natAbs : ℤ) ^ 2 + 9 * (c : ℤ) ^ 2 := by
      linarith
    exact_mod_cast he

/-- A displayed positive numerator bounds the square of the new integral height. -/
lemma good_of_fullsq_ratio {z : ℚ} {N D : ℤ} (hN : 0 < N) (hD : D ≠ 0)
    (he : z = (N : ℚ) / D) (hz : 9 < z) (hs : IsSquare z)
    (hs1 : IsSquare (z - 1)) (hs9 : IsSquare (z - 9)) :
    ∃ a b c d : ℕ, Good a b c d ∧ (a : ℤ) ^ 2 ≤ N := by
  obtain ⟨a, b, c, d, hg, ha⟩ := good_of_fullsq hz hs hs1 hs9
  refine ⟨a, b, c, d, hg, ?_⟩
  rw [ha]
  apply Int.le_of_dvd hN
  rw [he, ← Rat.divInt_eq_div]
  exact Rat.num_dvd _ hD

set_option maxRecDepth 4096 in
/-- The finite tail of the descent: there is no integral solution with height at most 18. -/
lemma good_large {a b c d : ℕ} (hg : Good a b c d) : 18 < a := by
  obtain ⟨hc, hd, h1, h9⟩ := hg
  by_contra! ha
  have hca : c ≤ a := by nlinarith
  have hf : ∀ a c : Fin 19, 0 < c.val → 9 * c.val ^ 2 < a.val ^ 2 →
      IsSquare ((a.val : ℤ) ^ 2 - (c.val : ℤ) ^ 2) →
      IsSquare ((a.val : ℤ) ^ 2 - 9 * (c.val : ℤ) ^ 2) → False := by decide +kernel
  apply hf ⟨a, by omega⟩ ⟨c, by omega⟩ hc (by dsimp; nlinarith)
  · refine ⟨(b : ℤ), ?_⟩
    have he : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by exact_mod_cast h1
    dsimp
    nlinarith
  · refine ⟨(d : ℤ), ?_⟩
    have he : (a : ℤ) ^ 2 = (d : ℤ) ^ 2 + 9 * (c : ℤ) ^ 2 := by exact_mod_cast h9
    dsimp
    nlinarith

/-- The global step: construct another solution with strictly smaller natural height `a`. -/
lemma good_descent {a b c d : ℕ} (hg : Good a b c d) :
    ∃ a' b' c' d' : ℕ, Good a' b' c' d' ∧ a' < a := by
  have hlarge := good_large hg
  obtain ⟨hc, hd, h1, h9⟩ := hg
  have hba : b < a := by nlinarith
  have hdb : d < b := by nlinarith
  have haQ : 0 < (a : ℚ) := by positivity
  have hbQ : 0 < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have hcQ : 0 < (c : ℚ) := by exact_mod_cast hc
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have hdbQ : (d : ℚ) < b := by exact_mod_cast hdb
  have h1Q : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 + (c : ℚ) ^ 2 := by exact_mod_cast h1
  have h9Q : (a : ℚ) ^ 2 = (d : ℚ) ^ 2 + 9 * (c : ℚ) ^ 2 := by exact_mod_cast h9
  have hs0 : (a : ℚ) + b ≠ 0 := by positivity
  have hc0 : (c : ℚ) ≠ 0 := ne_of_gt hcQ
  let x : ℚ := ((a : ℚ) + d) / (a + b)
  let y : ℚ := ((a : ℚ) + d) * (b - d) / ((a + b) * c)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp [x]
    apply (div_lt_one (by positivity : 0 < (a : ℚ) + b)).mpr
    linarith
  have hid : ((a : ℚ) + b) * (a + d) * (b - d) =
      (c : ℚ) ^ 2 * (8 * a + 9 * b - d) := by
    linear_combination ((a : ℚ) + b) * h9Q - ((a : ℚ) + d) * h1Q
  have hcurve : y ^ 2 = x * (x - 1) * (x - 9) := by
    dsimp [x, y]
    field_simp
    linear_combination ((b : ℚ) - d) * hid
  rcases low_curve_normalize hx hx1 hcurve with ⟨hs, hs1, hs9⟩ | ⟨hs, hs1, hs9⟩
  · have hz : 9 < 9 / x := (lt_div_iff₀ hx).mpr (by linarith)
    have hrep : 9 / x = ((9 * ((a : ℤ) + b) : ℤ) : ℚ) / (((a : ℤ) + d : ℤ) : ℚ) := by
      dsimp [x]
      push_cast
      field_simp
    obtain ⟨a', b', c', d', hg', hbound⟩ := good_of_fullsq_ratio
      (by positivity : 0 < 9 * ((a : ℤ) + b))
      (by positivity : (a : ℤ) + d ≠ 0) hrep hz hs hs1 hs9
    refine ⟨a', b', c', d', hg', ?_⟩
    have hboundN : a' ^ 2 ≤ 9 * (a + b) := by exact_mod_cast hbound
    nlinarith
  · have hz : 9 < (9 - x) / (1 - x) :=
      (lt_div_iff₀ (by linarith : 0 < 1 - x)).mpr (by linarith)
    have hrep : (9 - x) / (1 - x) =
        ((8 * (a : ℤ) + 9 * b - d : ℤ) : ℚ) / (((b : ℤ) - d : ℤ) : ℚ) := by
      dsimp [x]
      push_cast
      have hbd0 : (b : ℚ) - d ≠ 0 := by linarith
      field_simp [hbd0]
      ring
    have hN : 0 < 8 * (a : ℤ) + 9 * b - d := by omega
    have hD : (b : ℤ) - d ≠ 0 := by omega
    obtain ⟨a', b', c', d', hg', hbound⟩ := good_of_fullsq_ratio hN hD hrep hz hs hs1 hs9
    refine ⟨a', b', c', d', hg', ?_⟩
    have hboundI : (a' : ℤ) ^ 2 ≤ 8 * a + 9 * b := by omega
    have hboundN : a' ^ 2 ≤ 8 * a + 9 * b := by exact_mod_cast hboundI
    nlinarith

/-- Infinite descent excludes simultaneous rational-square root differences. -/
theorem not_good (a b c d : ℕ) : ¬ Good a b c d := by
  induction a using Nat.strong_induction_on generalizing b c d with
  | h a ih =>
    intro hg
    obtain ⟨a', b', c', d', hg', hlt⟩ := good_descent hg
    exact ih a' hlt b' c' d' hg'

lemma low_curve_impossible {x y : ℚ} (hx : 0 < x) (hx1 : x < 1)
    (h : y ^ 2 = x * (x - 1) * (x - 9)) : False := by
  rcases low_curve_normalize hx hx1 h with ⟨hs, hs1, hs9⟩ | ⟨hs, hs1, hs9⟩
  · have hz : 9 < 9 / x := (lt_div_iff₀ hx).mpr (by linarith)
    obtain ⟨a, b, c, d, hg, _⟩ := good_of_fullsq hz hs hs1 hs9
    exact not_good a b c d hg
  · have hz : 9 < (9 - x) / (1 - x) :=
      (lt_div_iff₀ (by linarith : 0 < 1 - x)).mpr (by linarith)
    obtain ⟨a, b, c, d, hg, _⟩ := good_of_fullsq hz hs hs1 hs9
    exact not_good a b c d hg

/-- The positive unbounded real component has no non-2-torsion rational points. -/
theorem curve_not_gt_nine {x y : ℚ} (hx : 9 < x)
    (h : y ^ 2 = x * (x - 1) * (x - 9)) : False := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hu : 0 < 9 / x := by positivity
  have hu1 : 9 / x < 1 := (div_lt_one hx0).mpr hx
  apply low_curve_impossible hu hu1 (y := 9 * y / x ^ 2)
  field_simp
  nlinarith only [h]

/-- Euler's four-factor theorem, in a homogeneous rational form. -/
theorem four_factors_ne_square_rat (n d q : ℚ) (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hnd : 0 < n + 3 * d := by positivity
  have hnd0 : n + 3 * d ≠ 0 := ne_of_gt hnd
  let x : ℚ := 9 * (n + d) * (n + 2 * d) / (n * (n + 3 * d))
  let y : ℚ := 18 * q * d * (2 * n + 3 * d) / (n * (n + 3 * d)) ^ 2
  have hx : 9 < x := by
    dsimp [x]
    apply (lt_div_iff₀ (mul_pos hn hnd)).mpr
    nlinarith [sq_pos_of_pos hd]
  apply curve_not_gt_nine hx (y := y)
  dsimp [x, y]
  field_simp
  linear_combination -324 * d ^ 2 * (2 * n + 3 * d) ^ 2 * h

/-- The classical square base case for four terms of a positive arithmetic progression.
No coprimality hypothesis is needed. -/
theorem four_factors_ne_square (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  apply four_factors_ne_square_rat (n : ℚ) d q (by exact_mod_cast hn) (by exact_mod_cast hd)
  exact_mod_cast h

end Erdos672FourSquare

#print axioms Erdos672FourSquare.curve_x_square
#print axioms Erdos672FourSquare.good_large
#print axioms Erdos672FourSquare.good_descent
#print axioms Erdos672FourSquare.not_good
#print axioms Erdos672FourSquare.curve_not_gt_nine
#print axioms Erdos672FourSquare.four_factors_ne_square_rat
#print axioms Erdos672FourSquare.four_factors_ne_square
