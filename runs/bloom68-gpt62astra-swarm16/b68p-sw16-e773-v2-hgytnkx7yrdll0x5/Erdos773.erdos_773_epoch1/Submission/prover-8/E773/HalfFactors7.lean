import Mathlib

/-! # Primitive half-factors of two odd axes

The factors `a`, `b`, `c` are natural numbers. The third signed coefficient
`z` is an integer: it is **negative** when the first axis is larger. Division
in the source formulas is exact; the clear-by-two identities below let a
caller do all subsequent polynomial arithmetic without division.
-/

namespace E773.HalfFactors7

abbrev a (m n : ℕ) : ℕ := m * n
abbrev b (m n : ℕ) : ℕ := (m ^ 2 + n ^ 2) / 2
abbrev c (m n : ℕ) : ℕ := ((m : ℤ) ^ 2 - (n : ℤ) ^ 2).natAbs / 2
abbrev z (m n : ℕ) : ℤ := if n < m then -(c m n : ℤ) else (c m n : ℤ)

variable {m n : ℕ}

private theorem even_diff (hm : Odd m) (hn : Odd n) : Even ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) :=
  ((Int.odd_coe_nat _).mpr hm).pow.sub_odd ((Int.odd_coe_nat _).mpr hn).pow

theorem two_mul_b (hm : Odd m) (hn : Odd n) : 2 * b m n = m ^ 2 + n ^ 2 :=
  Nat.mul_div_cancel' (hm.pow.add_odd hn.pow).two_dvd

theorem two_mul_c (hm : Odd m) (hn : Odd n) :
    2 * c m n = ((m : ℤ) ^ 2 - (n : ℤ) ^ 2).natAbs :=
  Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr (even_diff hm hn).two_dvd)

theorem cast_b (m n : ℕ) : (b m n : ℤ) = ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) / 2 := by
  simp only [b, Int.natCast_div, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

theorem two_mul_b_int (hm : Odd m) (hn : Odd n) :
    2 * (b m n : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by exact_mod_cast two_mul_b hm hn

theorem two_mul_c_int (hm : Odd m) (hn : Odd n) :
    2 * (c m n : ℤ) = |(m : ℤ) ^ 2 - (n : ℤ) ^ 2| := by
  rw [← Int.natCast_natAbs]; exact_mod_cast two_mul_c hm hn

/-- The strict comparison also gives the correct value on the diagonal (zero). -/
theorem signed_c_eq (hm : Odd m) (hn : Odd n) :
    z m n = -(((m : ℤ) ^ 2 - (n : ℤ) ^ 2) / 2) := by
  have h := two_mul_c_int hm hn
  have hd := Int.mul_ediv_cancel' (even_diff hm hn).two_dvd
  by_cases hnm : n < m
  · have hs : (n : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hnm.le 2
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h
    rw [z, if_pos hnm]; omega
  · have hs : (m : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (le_of_not_gt hnm) 2
    rw [abs_of_nonpos (sub_nonpos.mpr hs)] at h
    rw [z, if_neg hnm]; omega

theorem two_mul_z (hm : Odd m) (hn : Odd n) :
    2 * z m n = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
  rw [signed_c_eq hm hn, mul_neg, Int.mul_ediv_cancel' (even_diff hm hn).two_dvd, neg_sub]

theorem natAbs_sub_eq_dist (m n : ℕ) : ((m : ℤ) - n).natAbs = Nat.dist m n := by
  rcases le_total m n with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

theorem two_mul_c_factor (hm : Odd m) (hn : Odd n) :
    2 * c m n = Nat.dist m n * (m + n) := by
  rw [two_mul_c hm hn, sq_sub_sq, Int.natAbs_mul, natAbs_sub_eq_dist,
    ← Nat.cast_add m n, Int.natAbs_natCast, Nat.mul_comm]

theorem b_odd (hm : Odd m) (hn : Odd n) : Odd (b m n) := by
  have h := two_mul_b hm hn
  obtain ⟨r, hr⟩ := hm
  obtain ⟨s, hs⟩ := hn
  refine ⟨r ^ 2 + r + s ^ 2 + s, ?_⟩
  nlinarith only [h, congrArg (fun t : ℕ => t ^ 2) hr, congrArg (fun t : ℕ => t ^ 2) hs]

/-- This squared identity is sign-independent, unlike the linear identity `two_mul_z`. -/
theorem sq_relation (hm : Odd m) (hn : Odd n) : a m n ^ 2 + c m n ^ 2 = b m n ^ 2 := by
  have hp := congrArg (fun t : ℤ => t ^ 2) (two_mul_b_int hm hn)
  have hd := congrArg (fun t : ℤ => t ^ 2) (two_mul_c_int hm hn)
  rw [sq_abs] at hd
  have H : ((m : ℤ) * n) ^ 2 + (c m n : ℤ) ^ 2 = (b m n : ℤ) ^ 2 := by
    nlinarith only [hp, hd]
  exact_mod_cast H

/-- All six chart witnesses actually need only coprime, distinct odd inputs. -/
theorem coprime_triple (hcp : m.Coprime n) (hne : m ≠ n) (hm : Odd m) (hn : Odd n) :
    0 < a m n ∧ 0 < b m n ∧ 0 < c m n ∧
      (a m n).Coprime (b m n) ∧ (a m n).Coprime (c m n) ∧ (b m n).Coprime (c m n) := by
  have hc₂ : 0 < 2 * c m n := (two_mul_c_factor hm hn).symm ▸
    Nat.mul_pos (Nat.dist_pos_of_ne hne) (by have := hm.pos; omega)
  have hpow := hcp.pow 2 2
  have hab : (a m n).Coprime (b m n) := by
    apply Nat.Coprime.of_dvd (a₂ := m ^ 2 * n ^ 2) (b₂ := m ^ 2 + n ^ 2)
    · rw [← mul_pow]; exact dvd_pow_self _ (by decide)
    · rw [← two_mul_b hm hn]; exact Nat.dvd_mul_left _ _
    · exact Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_self_add_right.mpr hpow, Nat.coprime_add_self_right.mpr hpow.symm⟩
  have hab₂ := hab.pow 2 2
  rw [← sq_relation hm hn] at hab₂
  have hac₂ := Nat.coprime_self_add_right.mp hab₂
  have hbc₂ : (b m n ^ 2).Coprime (c m n ^ 2) := by
    rw [← sq_relation hm hn]; exact Nat.coprime_add_self_left.mpr hac₂
  exact ⟨Nat.mul_pos hm.pos hn.pos, (b_odd hm hn).pos, by omega, hab,
    hac₂.of_dvd (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide)),
    hbc₂.of_dvd (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))⟩

/-- The six witnesses for `a = mn`, `b = (m²+n²)/2`, `c = |m²−n²|/2`, in chart order. -/
theorem prime_triple (hm : m.Prime) (hn : n.Prime) (hne : m ≠ n) (hom : Odd m) (hon : Odd n) :
    0 < a m n ∧ 0 < b m n ∧ 0 < c m n ∧
      (a m n).Coprime (b m n) ∧ (a m n).Coprime (c m n) ∧ (b m n).Coprime (c m n) :=
  coprime_triple ((Nat.coprime_primes hm hn).2 hne) hne hom hon

/-- Recover the two squares in their original order from the signed coefficient. -/
theorem signed_powers (hm : Odd m) (hn : Odd n) :
    (b m n : ℤ) - z m n = (m : ℤ) ^ 2 ∧ (b m n : ℤ) + z m n = (n : ℤ) ^ 2 := by
  have hb := two_mul_b_int hm hn
  have hz := two_mul_z hm hn
  constructor <;> omega

theorem z_neg_iff (hm : Odd m) (hn : Odd n) : z m n < 0 ↔ n < m := by
  have hz := two_mul_z hm hn
  have h : z m n < 0 ↔ (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by omega
  rw [h]; exact_mod_cast (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0) : n ^ 2 < m ^ 2 ↔ n < m)

/-- The real halves, not casts of inexact quotients. -/
theorem real_halves (hm : Odd m) (hn : Odd n) :
    (b m n : ℝ) = ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / 2 ∧
    (z m n : ℝ) = -(((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / 2) := by
  have hb : 2 * (b m n : ℝ) = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by exact_mod_cast two_mul_b hm hn
  have hz : 2 * (z m n : ℝ) = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by exact_mod_cast two_mul_z hm hn
  constructor <;> linarith only [hb, hz]

abbrev P (m n : ℕ) : ℕ := a m n * b m n * c m n
abbrev q (m n : ℕ) : Fin 3 → ℕ := ![b m n * c m n, a m n * c m n, a m n * b m n]

variable {Y K N : ℕ}

/-- The height caps do not require oddness, distinctness, or lower dyadic bounds. -/
theorem factors_le_sq (hm : m ≤ Y) (hn : n ≤ Y) :
    a m n ≤ Y ^ 2 ∧ b m n ≤ Y ^ 2 ∧ c m n ≤ Y ^ 2 := by
  have hm₂ := Nat.pow_le_pow_left hm 2
  have hn₂ := Nat.pow_le_pow_left hn 2
  have hc : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2).natAbs ≤ Y ^ 2 := by
    simpa only [Nat.cast_pow] using Int.natAbs_coe_sub_coe_le_of_le hm₂ hn₂
  exact ⟨by simpa only [a, pow_two] using Nat.mul_le_mul hm hn,
    Nat.div_le_of_le_mul (by omega), (Nat.div_le_self _ _).trans hc⟩

theorem q_le (hm : m ≤ Y) (hn : n ≤ Y) (i : Fin 3) : q m n i ≤ Y ^ 4 := by
  obtain ⟨ha, hb, hc⟩ := factors_le_sq hm hn
  have bound {x y : ℕ} (hx : x ≤ Y ^ 2) (hy : y ≤ Y ^ 2) : x * y ≤ Y ^ 4 := by
    calc x * y ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul hx hy
         _ = Y ^ 4 := by ring
  fin_cases i
  · exact bound hb hc
  · exact bound ha hc
  · exact bound ha hb

theorem q_le_N (hm : m ≤ Y) (hn : n ≤ Y) (hN : Y ^ 4 ≤ N) (i : Fin 3) : q m n i ≤ N :=
  (q_le hm hn i).trans hN

/-- Specialization to the chart cutoff `N = Y^100`, including `Y = 0`. -/
theorem q_bounds (hm : m ≤ Y) (hn : n ≤ Y) (i : Fin 3) :
    q m n i ≤ Y ^ 4 ∧ Y ^ 4 ≤ Y ^ 100 := by
  refine ⟨q_le hm hn i, ?_⟩
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · decide
  · exact Nat.pow_le_pow_right hY (by decide)

theorem P_le (hm : m ≤ Y) (hn : n ≤ Y) : P m n ≤ Y ^ 6 := by
  obtain ⟨ha, hb, hc⟩ := factors_le_sq hm hn
  calc P m n ≤ Y ^ 2 * Y ^ 2 * Y ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
       _ = Y ^ 6 := by ring

/-- The three lower bounds before multiplication. `Nat.dist` retains both orientations. -/
theorem factors_lower (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2 * m) (hln : Y ≤ 2 * n) :
    Y ^ 2 ≤ 4 * a m n ∧ Y ^ 2 ≤ 4 * b m n ∧ Y * Nat.dist m n ≤ 2 * c m n := by
  refine ⟨?_, ?_, ?_⟩
  · calc Y ^ 2 = Y * Y := pow_two _
         _ ≤ (2 * m) * (2 * n) := Nat.mul_le_mul hlm hln
         _ = 4 * a m n := by unfold a; ring
  · nlinarith only [Nat.pow_le_pow_left hlm 2, Nat.pow_le_pow_left hln 2, two_mul_b hm hn]
  · rw [two_mul_c_factor hm hn, Nat.mul_comm (Nat.dist m n)]
    exact Nat.mul_le_mul_right _ (by omega)

/-- No separation assumption yet: this is the bound on the entire dyad. -/
theorem product_dist (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2 * m) (hln : Y ≤ 2 * n) :
    Y ^ 5 * Nat.dist m n ≤ 32 * P m n := by
  obtain ⟨ha, hb, hc⟩ := factors_lower hm hn hlm hln
  calc Y ^ 5 * Nat.dist m n = Y ^ 2 * Y ^ 2 * (Y * Nat.dist m n) := by ring
       _ ≤ (4 * a m n) * (4 * b m n) * (2 * c m n) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
       _ = 32 * P m n := by unfold P; ring

/-- Cross-multiplying the separation hypothesis avoids loss from truncated division. -/
theorem product_lower (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2 * m) (hln : Y ≤ 2 * n)
    (hsep : Y ≤ K * Nat.dist m n) : Y ^ 6 ≤ 32 * K * P m n := by
  calc Y ^ 6 = Y ^ 5 * Y := by ring
       _ ≤ Y ^ 5 * (K * Nat.dist m n) := Nat.mul_le_mul_left _ hsep
       _ = K * (Y ^ 5 * Nat.dist m n) := by ring
       _ ≤ K * (32 * P m n) := Nat.mul_le_mul_left _ (product_dist hm hn hlm hln)
       _ = 32 * K * P m n := by ring

theorem product_lower_div (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2 * m) (hln : Y ≤ 2 * n)
    (hsep : Y ≤ K * Nat.dist m n) : Y ^ 6 / (32 * K) ≤ P m n :=
  Nat.div_le_of_le_mul (product_lower hm hn hlm hln hsep)

/-- With real separation there is no integrality restriction on the loss `L`. -/
theorem product_lower_real {L : ℝ} (hm : Odd m) (hn : Odd n) (hlm : Y ≤ 2 * m)
    (hln : Y ≤ 2 * n) (hL : 0 < L) (hsep : (Y : ℝ) / L ≤ |(m : ℝ) - (n : ℝ)|) :
    (Y : ℝ) ^ 6 / (32 * L) ≤ (P m n : ℝ) := by
  have hd : (Nat.dist m n : ℝ) = |(m : ℝ) - (n : ℝ)| := by
    rw [← natAbs_sub_eq_dist, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hP : (Y : ℝ) ^ 5 * (Nat.dist m n : ℝ) ≤ 32 * (P m n : ℝ) := by
    exact_mod_cast product_dist hm hn hlm hln
  rw [← hd, div_le_iff₀ hL] at hsep
  apply (div_le_iff₀ (by positivity : 0 < 32 * L)).mpr
  calc (Y : ℝ) ^ 6 = (Y : ℝ) ^ 5 * Y := by ring
       _ ≤ (Y : ℝ) ^ 5 * ((Nat.dist m n : ℝ) * L) := mul_le_mul_of_nonneg_left hsep (by positivity)
       _ = ((Y : ℝ) ^ 5 * (Nat.dist m n : ℝ)) * L := by ring
       _ ≤ (32 * (P m n : ℝ)) * L := mul_le_mul_of_nonneg_right hP hL.le
       _ = (P m n : ℝ) * (32 * L) := by ring

end E773.HalfFactors7
