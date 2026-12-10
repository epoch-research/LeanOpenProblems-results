import FormalConjecturesUtil

/-! Squareclasses for the two rational cubic curves in the 2-isogeny descent. -/

namespace Erdos672.CubicDescent

private lemma signed_squarefree (t : ℤ) (ht : t ≠ 0) :
    ∃ d r : ℤ, Squarefree d ∧ d ≠ 0 ∧ r ≠ 0 ∧ t = d * r ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr ht)
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases (Int.natAbs_eq_iff.mp hab.symm) with h | h
  · refine ⟨a, b, Int.squarefree_natCast.mpr hsf, by positivity, hb', ?_⟩
    push_cast at h
    nlinarith [h]
  · refine ⟨-(a : ℤ), b, ?_, neg_ne_zero.mpr (by exact_mod_cast ha.ne'), hb', ?_⟩
    · apply Int.squarefree_natAbs.mp
      simpa using hsf
    · push_cast at h
      nlinarith [h]

private lemma squarefree_of_square_product {d P : ℤ} (hd : Squarefree d)
    (h : IsSquare (d * P)) : d ∣ P := by
  obtain ⟨w, hw⟩ := h
  have hdw : d ∣ w := hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0) |>.mp
    (by rw [pow_two, ← hw]; exact dvd_mul_right _ _)
  obtain ⟨k, rfl⟩ := hdw
  refine ⟨k ^ 2, ?_⟩
  apply mul_left_cancel₀ hd.ne_zero
  calc
    d * P = (d * k) * (d * k) := hw
    _ = d * (d * k ^ 2) := by ring

private lemma kernel_divides_three {n e A B d : ℤ}
    (hc : IsCoprime n e) (hB : B = 27 ∨ B = -27)
    (hd : Squarefree d) (ht : d ∣ n * e)
    (hP : d ∣ n ^ 2 + A * n * e + B * e ^ 2) : d.natAbs = 1 ∨ d.natAbs = 3 := by
  have hpr : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p = 3 := by
    intro p hp hpd
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpd' : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
    have hpP := hpd'.trans hP
    have hpne := hp'.dvd_or_dvd (hpd'.trans ht)
    have hpn : (p : ℤ) ∣ n := by
      rcases hpne with hn | he
      · exact hn
      · apply hp'.dvd_of_dvd_pow (n := 2)
        have hlast : (p : ℤ) ∣ B * e ^ 2 :=
          (he.pow (by decide : 2 ≠ 0)).mul_left B
        exact (dvd_add_left (he.mul_left (A * n))).mp ((dvd_add_left hlast).mp hpP)
    have hpe : ¬ (p : ℤ) ∣ e := by
      intro he
      exact hp'.not_isUnit (hc.isUnit_of_dvd' hpn he)
    have hpB : (p : ℤ) ∣ B := by
      have hsum : (p : ℤ) ∣ n ^ 2 + A * n * e :=
        dvd_add (hpn.pow (by decide : 2 ≠ 0)) ((hpn.mul_left A).mul_right e)
      have := (dvd_add_right hsum).mp hpP
      exact (hp'.dvd_or_dvd this).resolve_right (fun h => hpe (hp'.dvd_of_dvd_pow h))
    have hp27 : p ∣ 3 ^ 3 := by
      rcases hB with rfl | rfl <;> norm_num [Int.natCast_dvd] at hpB ⊢ <;> exact hpB
    exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp
      (hp.dvd_of_dvd_pow hp27) |>.resolve_left hp.ne_one
  have hsf : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hd
  have hd3 : d.natAbs ∣ 3 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply (Nat.prod_primeFactors_dvd_iff (by decide : 3 ≠ 0)).mpr
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have : p = 3 := hpr p hmem.1 hmem.2.1
    subst p
    simp
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ hd3)

/-- The common squarefree-kernel step for either sign of the constant coefficient. -/
private lemma four_squareclasses (A B : ℤ) (hB : B = 27 ∨ B = -27)
    (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + (A : ℚ) * u + B)) :
    ∃ d : ℤ, (d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3) ∧
      ∃ s : ℚ, u = d * s ^ 2 := by
  let n : ℤ := u.num
  let e : ℤ := u.den
  have he : e ≠ 0 := by dsimp [e]; exact_mod_cast u.den_ne_zero
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he
  have hn : (n : ℚ) = u * e := by
    have := u.num_div_den
    dsimp [n, e]
    exact (div_eq_iff (by exact_mod_cast u.den_ne_zero)).mp this
  have hne : n * e ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hu) he
  obtain ⟨d, r, hd, hd0, hr, htr⟩ := signed_squarefree (n * e) hne
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  let P : ℤ := n ^ 2 + A * n * e + B * e ^ 2
  have hQ : (v * (e : ℚ) ^ 2) ^ 2 = ((n * e : ℤ) : ℚ) * (P : ℚ) := by
    dsimp [P]
    push_cast
    rw [hn]
    linear_combination (e : ℚ) ^ 4 * h
  have htrq : ((n * e : ℤ) : ℚ) = (d : ℚ) * (r : ℚ) ^ 2 := by
    exact_mod_cast htr
  have hs : IsSquare ((d * P : ℤ) : ℚ) := by
    refine ⟨v * (e : ℚ) ^ 2 / r, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hrq)]
    push_cast
    calc
      (d : ℚ) * P * (r : ℚ) ^ 2 = ((n * e : ℤ) : ℚ) * P := by rw [htrq]; ring
      _ = (v * (e : ℚ) ^ 2) ^ 2 := hQ.symm
  have hP : d ∣ P := squarefree_of_square_product hd (Rat.isSquare_intCast_iff.mp hs)
  have hc : IsCoprime n e := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa [n, e] using u.reduced)
  have hdabs := kernel_divides_three hc hB hd ⟨r ^ 2, htr⟩ hP
  have hdval : d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3 := by
    rcases hdabs with h | h <;> rcases Int.natAbs_eq_iff.mp h with h | h <;>
      norm_num at h <;> omega
  refine ⟨d, hdval, r / e, ?_⟩
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 heq)]
  calc
    u * (e : ℚ) ^ 2 = ((n * e : ℤ) : ℚ) := by push_cast; rw [hn]; ring
    _ = (d : ℚ) * (r : ℚ) ^ 2 := htrq

/-- Squareclasses on `v² = u(u² + 9u + 27)`. -/
theorem squareclasses_positive (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) :
    (∃ s : ℚ, u = s ^ 2) ∨ (∃ s : ℚ, u = 3 * s ^ 2) := by
  have hpos : 0 < u := by
    have hquad : 0 < u ^ 2 + 9 * u + 27 := by nlinarith [sq_nonneg (2 * u + 9)]
    have : 0 ≤ u := nonneg_of_mul_nonneg_left (h ▸ sq_nonneg v) hquad
    exact lt_of_le_of_ne this (Ne.symm hu)
  obtain ⟨d, hd, s, hs⟩ := four_squareclasses 9 27 (Or.inl rfl) u v hu (by simpa using h)
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨s, by simpa using hs⟩
  · norm_num at hs
    nlinarith [sq_nonneg s]
  · exact Or.inr ⟨s, by simpa using hs⟩
  · norm_num at hs
    nlinarith [sq_nonneg s]

private lemma quartic_of_squareclass (A B C d : ℤ) (hd : d ≠ 0) (hBC : B = d * C)
    (u v s : ℚ) (hu : u ≠ 0) (hs : u = d * s ^ 2)
    (h : v ^ 2 = u * (u ^ 2 + (A : ℚ) * u + B)) :
    ∃ M e N : ℤ, IsCoprime M e ∧
      N ^ 2 = d * M ^ 4 + A * M ^ 2 * e ^ 2 + C * e ^ 4 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs; exact hu hs
  have hq : (v / ((d : ℚ) * s)) ^ 2 = d * s ^ 4 + A * s ^ 2 + C := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hdq hs0))]
    rw [hs, hBC] at h
    push_cast at h
    linear_combination h
  let M : ℤ := s.num
  let e : ℤ := s.den
  have he : (e : ℚ) ≠ 0 := by dsimp [e]; exact_mod_cast s.den_ne_zero
  have hM : (M : ℚ) = s * e := by
    exact (div_eq_iff he).mp s.num_div_den
  have hsq : IsSquare ((d * M ^ 4 + A * M ^ 2 * e ^ 2 + C * e ^ 4 : ℤ) : ℚ) := by
    refine ⟨v / ((d : ℚ) * s) * (e : ℚ) ^ 2, ?_⟩
    rw [← pow_two, mul_pow, hq]
    push_cast
    rw [hM]
    ring
  obtain ⟨N, hN⟩ := Rat.isSquare_intCast_iff.mp hsq
  refine ⟨M, e, N, ?_, by simpa [pow_two] using hN.symm⟩
  apply Int.isCoprime_iff_nat_coprime.mpr
  simpa [M, e] using s.reduced

private lemma three_dvd_of_square_sum (x y : ℤ) (h : (3 : ℤ) ∣ x ^ 2 + y ^ 2) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have hx0 := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  have hy0 := Int.emod_nonneg y (by decide : (3 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 3)
  simp only [Int.dvd_iff_emod_eq_zero] at h ⊢
  simp only [pow_two] at h
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y] at h
  interval_cases hx : x % 3 <;> interval_cases hy : y % 3 <;> simp_all

private lemma no_minus_one_quartic (M e N : ℤ) (hc : IsCoprime M e)
    (h : N ^ 2 = -M ^ 4 - 18 * M ^ 2 * e ^ 2 + 27 * e ^ 4) : False := by
  have hsum : (3 : ℤ) ∣ N ^ 2 + (M ^ 2) ^ 2 := by
    use -6 * M ^ 2 * e ^ 2 + 9 * e ^ 4
    nlinarith [h]
  obtain ⟨hN, hM2⟩ := three_dvd_of_square_sum N (M ^ 2) hsum
  have hp : Prime (3 : ℤ) := by norm_num
  have hM : (3 : ℤ) ∣ M := hp.dvd_of_dvd_pow hM2
  obtain ⟨m, hm⟩ := hM
  obtain ⟨n, hn⟩ := hN
  have h1 : n ^ 2 = -9 * m ^ 4 - 18 * m ^ 2 * e ^ 2 + 3 * e ^ 4 := by
    rw [hm, hn] at h
    nlinarith [h]
  have hn3 : (3 : ℤ) ∣ n := hp.dvd_of_dvd_pow (n := 2) (by
    use -3 * m ^ 4 - 6 * m ^ 2 * e ^ 2 + e ^ 4
    nlinarith [h1])
  obtain ⟨k, hk⟩ := hn3
  have he4 : (3 : ℤ) ∣ e ^ 4 := by
    use k ^ 2 + m ^ 4 + 2 * m ^ 2 * e ^ 2
    rw [hk] at h1
    nlinarith [h1]
  exact hp.not_isUnit (hc.isUnit_of_dvd' ⟨m, hm⟩ (hp.dvd_of_dvd_pow he4))

private lemma no_three_quartic (M e N : ℤ) (hc : IsCoprime M e)
    (h : N ^ 2 = 3 * M ^ 4 - 18 * M ^ 2 * e ^ 2 - 9 * e ^ 4) : False := by
  have hp : Prime (3 : ℤ) := by norm_num
  have hN : (3 : ℤ) ∣ N := hp.dvd_of_dvd_pow (n := 2) (by
    use M ^ 4 - 6 * M ^ 2 * e ^ 2 - 3 * e ^ 4
    nlinarith [h])
  obtain ⟨n, hn⟩ := hN
  have hM4 : (3 : ℤ) ∣ M ^ 4 := by
    use n ^ 2 + 2 * M ^ 2 * e ^ 2 + e ^ 4
    rw [hn] at h
    nlinarith [h]
  have hM : (3 : ℤ) ∣ M := hp.dvd_of_dvd_pow hM4
  obtain ⟨m, hm⟩ := hM
  have hsum : (3 : ℤ) ∣ n ^ 2 + (e ^ 2) ^ 2 := by
    use 9 * m ^ 4 - 6 * m ^ 2 * e ^ 2
    rw [hm, hn] at h
    nlinarith [h]
  have he := (three_dvd_of_square_sum n (e ^ 2) hsum).2
  exact hp.not_isUnit (hc.isUnit_of_dvd' ⟨m, hm⟩ (hp.dvd_of_dvd_pow he))

/-- Squareclasses on `v² = u(u² - 18u - 27)`. -/
theorem squareclasses_negative (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 - 18 * u - 27)) :
    (∃ s : ℚ, u = s ^ 2) ∨ (∃ s : ℚ, u = (-3) * s ^ 2) := by
  have h' : v ^ 2 = u * (u ^ 2 + ((-18 : ℤ) : ℚ) * u + ((-27 : ℤ) : ℚ)) := by
    simpa [sub_eq_add_neg] using h
  obtain ⟨d, hd, s, hs⟩ := four_squareclasses (-18) (-27) (Or.inr rfl) u v hu h'
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨s, by simpa using hs⟩
  · obtain ⟨M, e, N, hc, hN⟩ := quartic_of_squareclass (-18) (-27) 27 (-1)
      (by norm_num) (by norm_num) u v s hu hs h'
    exact (no_minus_one_quartic M e N hc (by nlinarith [hN])).elim
  · obtain ⟨M, e, N, hc, hN⟩ := quartic_of_squareclass (-18) (-27) (-9) 3
      (by norm_num) (by norm_num) u v s hu hs h'
    exact (no_three_quartic M e N hc (by nlinarith [hN])).elim
  · exact Or.inr ⟨s, by simpa using hs⟩

end Erdos672.CubicDescent

