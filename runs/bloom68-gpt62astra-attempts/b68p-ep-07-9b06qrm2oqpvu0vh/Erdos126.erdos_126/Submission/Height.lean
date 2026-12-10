import FormalConjecturesUtil

/-!
# Height of a ratio of natural numbers

The height is the logarithm of the larger entry after cancelling the gcd.
-/

namespace Erdos126

noncomputable def ht (a b : ℕ) : ℝ :=
  Real.log ((max (a / a.gcd b) (b / a.gcd b) : ℕ) : ℝ)

private def redNum (a b : ℕ) : ℕ := a / a.gcd b

private def heightBase (a b : ℕ) : ℕ := max (redNum a b) (redNum b a)

private theorem ht_eq_log (a b : ℕ) : ht a b = Real.log (heightBase a b) := by
  simp only [ht, heightBase, redNum, Nat.gcd_comm b a]

private theorem redNum_pos {a : ℕ} (b : ℕ) (ha : 0 < a) : 0 < redNum a b :=
  Nat.div_gcd_pos_of_pos_left b ha

private theorem heightBase_pos {a : ℕ} (b : ℕ) (ha : 0 < a) : 0 < heightBase a b :=
  (redNum_pos b ha).trans_le (le_max_left _ _)

private theorem redNum_cross (a b : ℕ) : a * redNum b a = b * redNum a b := by
  simp only [redNum, Nat.gcd_comm b a]
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b),
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left a b), Nat.mul_comm a b]

/-- The reduced numerator divides the numerator of any other representation. -/
private theorem redNum_dvd_of_cross {a b n d : ℕ} (ha : 0 < a) (h : a * d = b * n) :
    redNum a b ∣ n :=
  (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_pos_of_pos_left b ha)).2
    (Nat.dvd_gcd_mul_iff_dvd_mul.mpr ⟨d, h.symm⟩)

private theorem log_nat_mono {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log x ≤ Real.log y :=
  Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)

private theorem log_nat_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Real.log ((x * y : ℕ) : ℝ) = Real.log x + Real.log y := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hx.ne') (Nat.cast_ne_zero.mpr hy.ne')]

theorem ht_comm (a b : ℕ) : ht a b = ht b a := by
  simp only [ht_eq_log, heightBase, max_comm]

theorem ht_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a c ≤ ht a b + ht b c := by
  -- Multiply the two representations of a/b and b/c before reducing a/c.
  have h : a * (redNum b a * redNum c b) = c * (redNum a b * redNum b c) := calc
    a * (redNum b a * redNum c b) = (a * redNum b a) * redNum c b := (mul_assoc ..).symm
    _ = (b * redNum c b) * redNum a b := by rw [redNum_cross a b]; ac_rfl
    _ = _ := by rw [redNum_cross b c]; ac_rfl
  have hbase : heightBase a c ≤ heightBase a b * heightBase b c := by
    apply max_le
    · exact (Nat.le_of_dvd (Nat.mul_pos (redNum_pos b ha) (redNum_pos c hb))
        (redNum_dvd_of_cross ha h)).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    · exact (Nat.le_of_dvd (Nat.mul_pos (redNum_pos a hb) (redNum_pos b hc))
        (redNum_dvd_of_cross hc h.symm)).trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
  rw [ht_eq_log a c, ht_eq_log a b, ht_eq_log b c,
    ← log_nat_mul (heightBase_pos b ha) (heightBase_pos c hb)]
  exact log_nat_mono (heightBase_pos c ha) hbase

theorem ht_self {a : ℕ} (ha : 0 < a) : ht a a = 0 := by
  simp [ht, Nat.div_self ha]

theorem log_two_le_ht {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ ht a b := by
  have hbase : 2 ≤ heightBase a b := by
    by_contra! h
    have hn := (le_max_left (redNum a b) (redNum b a)).trans_lt h
    have hd := (le_max_right (redNum a b) (redNum b a)).trans_lt h
    have h₁ : redNum a b = 1 := by have := redNum_pos b ha; omega
    have h₂ : redNum b a = 1 := by have := redNum_pos a hb; omega
    exact hab (by simpa [h₁, h₂] using redNum_cross a b)
  rw [ht_eq_log]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hbase)

theorem excess_le_height {a u v p : ℕ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (hp : p.Prime) (H : ℝ) (hH : Real.log 2 ≤ H) (huH : ht u a ≤ H) (hvH : ht v a ≤ H) :
    ((((u + v).factorization p - (2 * a).factorization p : ℕ) : ℝ) * Real.log p) ≤ 3 * H := by
  let r := redNum u a
  let d := redNum a u
  let t := redNum v a
  let e := redNum a v
  let n := r * e + t * d
  have hur : u * d = a * r := redNum_cross u a
  have hvt : v * e = a * t := redNum_cross v a
  have hn : 0 < n := Nat.add_pos_left (Nat.mul_pos (redNum_pos a hu) (redNum_pos v ha)) _
  -- Clearing the two denominators shows that u+v divides a*n.
  have hdvd : u + v ∣ a * n := by
    refine ⟨d * e, ?_⟩
    calc
      a * n = (a * r) * e + (a * t) * d := by dsimp only [n]; ring
      _ = (u + v) * (d * e) := by rw [← hur, ← hvt]; ring
  have hexcess : (u + v).factorization p - (2 * a).factorization p ≤ n.factorization p := by
    have hle := (Nat.factorization_le_iff_dvd (Nat.add_pos_left hu v).ne'
      (Nat.mul_pos ha hn).ne').2 hdvd p
    rw [Nat.factorization_mul ha.ne' hn.ne', Finsupp.add_apply] at hle
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) ha.ne', Finsupp.add_apply]
    omega
  have hsize : n ≤ 2 * (heightBase u a * heightBase v a) := by
    change r * e + t * d ≤ _
    rw [two_mul, mul_comm t d]
    exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
      (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
  have hbu := heightBase_pos a hu
  have hbv := heightBase_pos a hv
  calc
    _ ≤ (n.factorization p : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hexcess) (Real.log_natCast_nonneg p)
    _ = Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log n := log_nat_mono (pow_pos hp.pos _) (Nat.ordProj_le p hn.ne')
    _ ≤ Real.log ((2 * (heightBase u a * heightBase v a) : ℕ) : ℝ) := log_nat_mono hn hsize
    _ = Real.log 2 + (ht u a + ht v a) := by
      rw [log_nat_mul (by decide : 0 < 2) (Nat.mul_pos hbu hbv), log_nat_mul hbu hbv,
        ht_eq_log u a, ht_eq_log v a, Nat.cast_ofNat]
    _ ≤ 3 * H := by linarith only [hH, huH, hvH]

end Erdos126
