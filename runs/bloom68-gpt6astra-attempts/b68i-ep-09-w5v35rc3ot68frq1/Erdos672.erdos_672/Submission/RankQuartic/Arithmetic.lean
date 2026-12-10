import Mathlib

/-!
# Elementary arithmetic for the split descent on `y² = x(x+5)(x+32)`

Squarefree parts are extracted in `ℕ`. All local exclusions are proved by
integer congruences; no point-search or rank computation is used.
-/

namespace RankQuartic

/-- A positive rational number as a reduced ratio of positive natural numbers. -/
lemma positive_ratio {x : ℚ} (hx : 0 < x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ x = (a : ℚ) / b := by
  refine ⟨x.num.natAbs, x.den, ?_, x.den_pos, x.reduced, ?_⟩
  · exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx.ne')
  · have hn : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx.le))
    rw [hn]
    exact (Rat.num_div_den x).symm

/-- A squarefree factor of one factor of a square product divides the other
factor, after removing the square part. -/
lemma squarefree_complement {s r A B : ℕ} (hs : Squarefree s) (hr : 0 < r)
    (hA : A = s * r ^ 2) (hAB : IsSquare (A * B)) :
    ∃ t : ℕ, B = s * t ^ 2 := by
  obtain ⟨k, hk⟩ := hAB
  have hrk : r ∣ k := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨s * B, by rw [← sq] at hk; rw [← hk, hA]; ring⟩
  obtain ⟨l, rfl⟩ := hrk
  have hsl : s * B = l ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hr 2)
    rw [hA] at hk
    nlinarith only [hk]
  have hsd : s ∣ l := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨B, hsl.symm⟩
  obtain ⟨t, rfl⟩ := hsd
  refine ⟨t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero)
  nlinarith only [hsl]

lemma squarefree_dvd_complement {s r A B : ℕ} (hs : Squarefree s) (hr : 0 < r)
    (hA : A = s * r ^ 2) (hAB : IsSquare (A * B)) : s ∣ B := by
  obtain ⟨t, ht⟩ := squarefree_complement hs hr hA hAB
  exact ⟨t ^ 2, ht⟩

/-- The first squareclass is supported on 2 and 5. -/
lemma positive_first_squareclass {x y : ℚ} (hx : 0 < x)
    (heq : y ^ 2 = x * (x + 5) * (x + 32)) :
    ∃ (s : ℕ) (c : ℚ), (s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 10) ∧
      c ≠ 0 ∧ x = s * c ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hxab⟩ := positive_ratio hx
  have hbQ : (b : ℚ) ≠ 0 := by positivity
  have hprodQ : IsSquare ((a * b * ((a + 5 * b) * (a + 32 * b)) : ℕ) : ℚ) := by
    refine ⟨y * (b : ℚ) ^ 2, ?_⟩
    push_cast
    rw [hxab] at heq
    field_simp at heq
    nlinarith only [heq]
  have hprod := Rat.isSquare_natCast_iff.mp hprodQ
  obtain ⟨s, r, hsr, hs⟩ := Nat.sq_mul_squarefree (a * b)
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at hsr
    omega
  have hsr' : a * b = s * r ^ 2 := by nlinarith only [hsr]
  have hsAB : s ∣ a * b := ⟨r ^ 2, hsr'⟩
  have hsF : s ∣ (a + 5 * b) * (a + 32 * b) :=
    squarefree_dvd_complement hs hr hsr' hprod
  have hFb : ((a + 5 * b) * (a + 32 * b)).Coprime b :=
    ((Nat.coprime_add_mul_right_left a b 5).mpr hab).mul_left
      ((Nat.coprime_add_mul_right_left a b 32).mpr hab)
  have hsb : s.Coprime b := hFb.of_dvd_left hsF
  have hsa : s ∣ a := hsb.dvd_of_dvd_mul_right hsAB
  have hs160b : s ∣ 160 * b ^ 2 := by
    have he : (a + 5 * b) * (a + 32 * b) = a * (a + 37 * b) + 160 * b ^ 2 := by ring
    rw [he] at hsF
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hsa (a + 37 * b))).mpr hsF
  have hs160 : s ∣ 160 := (hsb.pow_right 2).dvd_of_dvd_mul_right hs160b
  have hs10 : s ∣ 10 := (hs.dvd_pow_iff_dvd (by decide : 5 ≠ 0)).mp
    (dvd_trans hs160 (by norm_num : 160 ∣ 10 ^ 5))
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 10 := by
    have hsle := Nat.le_of_dvd (by decide : 0 < 10) hs10
    interval_cases s <;> norm_num at *
  refine ⟨s, (r : ℚ) / b, hs_cases, div_ne_zero (by positivity) hbQ, ?_⟩
  rw [hxab]
  have hsrQ : (a : ℚ) * b = s * (r : ℚ) ^ 2 := by exact_mod_cast hsr'
  field_simp
  nlinarith only [hsrQ]

/-- The local obstruction at 3 used for both excluded first squareclasses. -/
lemma quartic_mod_three {a b M N Z : ℤ} (ha : a % 3 = 2) (hb : b % 3 = 2)
    (h : Z ^ 2 = a * M ^ 4 + 37 * M ^ 2 * N ^ 2 + b * N ^ 4) :
    3 ∣ M ∧ 3 ∣ N := by
  have hm := congrArg (fun t : ℤ => t % 3) h
  have hM₀ := Int.emod_nonneg M (by decide : (3 : ℤ) ≠ 0)
  have hM₁ := Int.emod_lt_of_pos M (by decide : (0 : ℤ) < 3)
  have hN₀ := Int.emod_nonneg N (by decide : (3 : ℤ) ≠ 0)
  have hN₁ := Int.emod_lt_of_pos N (by decide : (0 : ℤ) < 3)
  have hZ₀ := Int.emod_nonneg Z (by decide : (3 : ℤ) ≠ 0)
  have hZ₁ := Int.emod_lt_of_pos Z (by decide : (0 : ℤ) < 3)
  have hh : M % 3 = 0 ∧ N % 3 = 0 := by
    interval_cases hM : M % 3 <;> interval_cases hN : N % 3 <;>
      interval_cases hZ : Z % 3 <;>
      norm_num [Int.add_emod, Int.mul_emod, pow_succ, hM, hN, hZ, ha, hb] at hm
    all_goals simp_all
  exact ⟨Int.dvd_of_emod_eq_zero hh.1, Int.dvd_of_emod_eq_zero hh.2⟩

/-- Clearing denominators in the usual 2-isogeny quartic is used only as an
arithmetic identity, not as a formal isogeny or a rank formula. -/
lemma first_class_quartic {s t : ℤ} {c y : ℚ} (hc : c ≠ 0) (hs : s ≠ 0)
    (hst : s * t = 160)
    (heq : y ^ 2 = s * c ^ 2 * (s * c ^ 2 + 5) * (s * c ^ 2 + 32)) :
    IsSquare (s * c.num ^ 4 + 37 * c.num ^ 2 * (c.den : ℤ) ^ 2 + t * (c.den : ℤ) ^ 4) := by
  apply Rat.isSquare_intCast_iff.mp
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have hstQ : (s : ℚ) * t = 160 := by exact_mod_cast hst
  have hnum : (c.num : ℚ) = c * c.den := by
    have hd : (c.den : ℚ) ≠ 0 := by positivity
    exact (div_eq_iff hd).mp (Rat.num_div_den c)
  refine ⟨y * (c.den : ℚ) ^ 2 / (s * c), ?_⟩
  push_cast
  rw [hnum]
  field_simp
  linear_combination -heq + s * c ^ 2 * hstQ

lemma no_first_class_two_or_five {s : ℤ} {c y : ℚ} (hs : s = 2 ∨ s = 5)
    (hc : c ≠ 0)
    (heq : y ^ 2 = s * c ^ 2 * (s * c ^ 2 + 5) * (s * c ^ 2 + 32)) : False := by
  have hh : (3 : ℤ) ∣ c.num ∧ (3 : ℤ) ∣ (c.den : ℤ) := by
    rcases hs with rfl | rfl
    · obtain ⟨z, hz⟩ := first_class_quartic hc (by norm_num) (by norm_num : (2 : ℤ) * 80 = 160) heq
      exact quartic_mod_three (a := 2) (b := 80) (Z := z) (by norm_num) (by norm_num) (by nlinarith only [hz])
    · obtain ⟨z, hz⟩ := first_class_quartic hc (by norm_num) (by norm_num : (5 : ℤ) * 32 = 160) heq
      exact quartic_mod_three (a := 5) (b := 32) (Z := z) (by norm_num) (by norm_num) (by nlinarith only [hz])
  have hM : 3 ∣ c.num.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hh.1)
  have hN : 3 ∣ c.den := by exact_mod_cast hh.2
  have hd : 3 ∣ 1 := by simpa [c.reduced.gcd_eq_one] using Nat.dvd_gcd hM hN
  norm_num at hd

/-- The two positive first-component classes surviving the local test at 3. -/
lemma positive_first_descent {x y : ℚ} (hx : 0 < x)
    (heq : y ^ 2 = x * (x + 5) * (x + 32)) :
    IsSquare x ∨ ∃ c : ℚ, c ≠ 0 ∧ x = 10 * c ^ 2 := by
  obtain ⟨s, c, hs, hc, hxc⟩ := positive_first_squareclass hx heq
  rcases hs with rfl | rfl | rfl | rfl
  · left; exact ⟨c, by simpa [sq] using hxc⟩
  · exfalso
    exact no_first_class_two_or_five (s := 2) (Or.inl rfl) hc (by simpa [hxc] using heq)
  · exfalso
    exact no_first_class_two_or_five (s := 5) (Or.inr rfl) hc (by simpa [hxc] using heq)
  · exact Or.inr ⟨c, hc, by simpa using hxc⟩

lemma square_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have ha := Nat.mod_lt a (by decide : 0 < 8)
  rw [Nat.pow_mod a]
  interval_cases h : a % 8 <;> norm_num

/-- The simultaneous class `(1,3,3)` is impossible at 2. -/
lemma no_primitive_three_pair {U N V W : ℕ} (hcop : U.Coprime N)
    (hV : U ^ 2 + 5 * N ^ 2 = 3 * V ^ 2)
    (hW : U ^ 2 + 32 * N ^ 2 = 3 * W ^ 2) : False := by
  have hVm := congrArg (fun t : ℕ => t % 8) hV
  have hWm := congrArg (fun t : ℕ => t % 8) hW
  norm_num [Nat.add_mod, Nat.mul_mod] at hVm hWm
  have hU := square_mod_eight U
  have hN := square_mod_eight N
  have hV' := square_mod_eight V
  have hW' := square_mod_eight W
  have hm : U ^ 2 % 2 = 0 ∧ N ^ 2 % 2 = 0 := by omega
  have hdU : 2 ∣ U := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hm.1)
  have hdN : 2 ∣ N := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hm.2)
  have hd : 2 ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hdU hdN
  norm_num at hd

/-- Once the first factor is a square, the other two factors are squares too. -/
lemma positive_square_descent {x y : ℚ} (hx : 0 < x)
    (heq : y ^ 2 = x * (x + 5) * (x + 32)) (hxs : IsSquare x) :
    IsSquare (x + 5) ∧ IsSquare (x + 32) := by
  obtain ⟨c, hxc⟩ := hxs
  have hc : c ≠ 0 := by intro h; simp [h] at hxc; linarith
  obtain ⟨U, N, hU, hN, hUN, hcUN⟩ := positive_ratio (abs_pos.mpr hc)
  have hNQ : (N : ℚ) ≠ 0 := by positivity
  have hxc' : x = (U : ℚ) ^ 2 / (N : ℚ) ^ 2 := by
    calc x = c ^ 2 := by simpa [sq] using hxc
         _ = |c| ^ 2 := (sq_abs c).symm
         _ = _ := by rw [hcUN, div_pow]
  have hpair : IsSquare ((x + 5) * (x + 32)) := by
    refine ⟨y / c, ?_⟩
    rw [hxc] at heq ⊢
    field_simp
    nlinarith only [heq]
  have hprodQ : IsSquare (((U ^ 2 + 5 * N ^ 2) * (U ^ 2 + 32 * N ^ 2) : ℕ) : ℚ) := by
    convert hpair.mul (IsSquare.sq ((N : ℚ) ^ 2)) using 1 <;> try rfl
    push_cast
    rw [hxc']
    field_simp
  have hprod := Rat.isSquare_natCast_iff.mp hprodQ
  obtain ⟨s, V, hspos, hVpos, hsv, hs⟩ :=
    Nat.sq_mul_squarefree_of_pos (show 0 < U ^ 2 + 5 * N ^ 2 by positivity)
  have hA : U ^ 2 + 5 * N ^ 2 = s * V ^ 2 := by nlinarith only [hsv]
  obtain ⟨W, hB⟩ := squarefree_complement hs hVpos hA hprod
  have hsA : s ∣ U ^ 2 + 5 * N ^ 2 := ⟨V ^ 2, hA⟩
  have hsB : s ∣ U ^ 2 + 32 * N ^ 2 := ⟨W ^ 2, hB⟩
  have hAN : (U ^ 2 + 5 * N ^ 2).Coprime N := by
    simpa [sq, mul_assoc] using
      (Nat.coprime_add_mul_right_left (U ^ 2) N (5 * N)).mpr (hUN.pow_left 2)
  have hsN : s.Coprime N := hAN.of_dvd_left hsA
  have hs27N : s ∣ 27 * N ^ 2 := by
    apply (Nat.dvd_add_iff_right hsA).mpr
    convert hsB using 1
    ring
  have hs27 : s ∣ 27 := (hsN.pow_right 2).dvd_of_dvd_mul_right hs27N
  have hs3 : s ∣ 3 := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (by norm_num; exact hs27)
  have hscases : s = 1 ∨ s = 3 := by
    have hsle := Nat.le_of_dvd (by decide : 0 < 3) hs3
    interval_cases s <;> norm_num at *
  rcases hscases with rfl | rfl
  · constructor
    · refine ⟨(V : ℚ) / N, ?_⟩
      have hAQ : (U : ℚ) ^ 2 + 5 * (N : ℚ) ^ 2 = (V : ℚ) ^ 2 := by
        exact_mod_cast (by simpa using hA)
      rw [hxc']
      field_simp
      nlinarith only [hAQ]
    · refine ⟨(W : ℚ) / N, ?_⟩
      have hBQ : (U : ℚ) ^ 2 + 32 * (N : ℚ) ^ 2 = (W : ℚ) ^ 2 := by
        exact_mod_cast (by simpa using hB)
      rw [hxc']
      field_simp
      nlinarith only [hBQ]
  · exact (no_primitive_three_pair hUN hA hB).elim

end RankQuartic
