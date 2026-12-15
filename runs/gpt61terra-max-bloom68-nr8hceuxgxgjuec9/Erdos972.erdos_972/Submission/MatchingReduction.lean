import Submission.Progress

/-!
# Moving rational-strip and determinant-one/two prime-pair reductions

This file checks the elementary transfer from a prime pair in a rational
approximant strip to the one-sided Beatty interval. It does not establish the
required prime pairs or invoke either admitted declaration in `Submission.Spec`.
-/

namespace Erdos972.MatchingReduction

/-- A lower rational approximant with error less than `b⁻²` transfers a
prime pair satisfying `a*p - b*q = r`, for `1 ≤ r ≤ 2`, provided `p ≤ b²/2`.
The statement is purely real arithmetic and does not use irrationality. -/
theorem determinant_gap (α : ℝ) (a b p q r : ℕ)
    (hb : 5 ≤ b) (hr : 0 < r) (hr2 : r ≤ 2)
    (hdet : a * p = b * q + r)
    (hδpos : 0 < α - (a : ℝ) / (b : ℝ))
    (hδsmall : α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2)
    (hpbound : 2 * (p : ℝ) ≤ (b : ℝ) ^ 2) :
    0 < α * (p : ℝ) - q ∧ α * (p : ℝ) - q < 1 := by
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2R : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
  have hpR : (0 : ℝ) ≤ p := by positivity
  have hdetR : (a : ℝ) * p = (b : ℝ) * q + r := by exact_mod_cast hdet
  have hδb : (α - (a : ℝ) / (b : ℝ)) * (b : ℝ) ^ 2 < 1 := by
    exact (lt_div_iff₀ hb2).mp hδsmall
  have hδp : (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) < 1 / 2 := by
    have hmul := mul_nonneg hδpos.le (sub_nonneg.mpr hpbound)
    nlinarith
  have hrat : (a : ℝ) / (b : ℝ) * (p : ℝ) - q = (r : ℝ) / b := by
    apply (eq_div_iff hbpos.ne').2
    field_simp
    nlinarith
  have hrfrac : (r : ℝ) / b < 1 / 2 := by
    apply (div_lt_iff₀ hbpos).2
    nlinarith
  have hrfracpos : (0 : ℝ) < (r : ℝ) / b := div_pos hrR hbpos
  have hδpnonneg : 0 ≤ (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) :=
    mul_nonneg hδpos.le hpR
  constructor <;> nlinarith

/-- A wider rational strip also suffices: the determinant may vary through
all integers `1 ≤ r ≤ b/4`, instead of being fixed to 1 or 2. -/
theorem determinant_strip_gap (α : ℝ) (a b p q r : ℕ)
    (hb : 0 < b) (hr : 0 < r) (hrquarter : 4 * r ≤ b)
    (hdet : a * p = b * q + r)
    (hδpos : 0 < α - (a : ℝ) / (b : ℝ))
    (hδsmall : α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2)
    (hpbound : 2 * (p : ℝ) ≤ (b : ℝ) ^ 2) :
    0 < α * (p : ℝ) - q ∧ α * (p : ℝ) - q < 1 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrquarterR : (4 : ℝ) * r ≤ b := by exact_mod_cast hrquarter
  have hpR : (0 : ℝ) ≤ p := by positivity
  have hdetR : (a : ℝ) * p = (b : ℝ) * q + r := by exact_mod_cast hdet
  have hδb : (α - (a : ℝ) / (b : ℝ)) * (b : ℝ) ^ 2 < 1 := by
    exact (lt_div_iff₀ hb2).mp hδsmall
  have hδp : (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) < 1 / 2 := by
    have hmul := mul_nonneg hδpos.le (sub_nonneg.mpr hpbound)
    nlinarith
  have hrat : (a : ℝ) / (b : ℝ) * (p : ℝ) - q = (r : ℝ) / b := by
    apply (eq_div_iff hbpos.ne').2
    field_simp
    nlinarith
  have hrfrac : (r : ℝ) / b ≤ 1 / 4 := by
    apply (div_le_iff₀ hbpos).2
    linarith
  have hrfracpos : (0 : ℝ) < (r : ℝ) / b := div_pos hrR hbpos
  have hδpnonneg : 0 ≤ (α - (a : ℝ) / (b : ℝ)) * (p : ℝ) :=
    mul_nonneg hδpos.le hpR
  constructor <;> nlinarith



/-- The parameter range `1 ≤ t ≤ b/4` and `u < b` imply the prime-size bound
used by `determinant_gap`. -/
theorem parameter_size (b u t : ℕ) (hb : 4 ≤ b) (hu : u < b)
    (ht : 4 * t ≤ b) :
    2 * ((b * t + u : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by
  have hbR : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have huR : (u : ℝ) ≤ b := by exact_mod_cast hu.le
  have htR : 4 * (t : ℝ) ≤ b := by exact_mod_cast ht
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hmul : 0 ≤ (b : ℝ) * ((b : ℝ) - 4 * (t : ℝ)) :=
    mul_nonneg hb0 (sub_nonneg.mpr htR)
  have hbsq : 4 * (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  push_cast
  nlinarith

/-- The determinant identity persists along the two affine forms. -/
theorem affine_determinant (a b u v r t : ℕ) (hbase : a * u = b * v + r) :
    a * (b * t + u) = b * (a * t + v) + r := by
  nlinarith

/-- The corresponding prime input lies in the specified prime set. -/
theorem prime_pair_mem (α : ℝ) (a b p q r : ℕ)
    (hα : 1 < α) (hi : Irrational α) (hp : p.Prime) (hq : q.Prime)
    (hb : 5 ≤ b) (hr : 0 < r) (hr2 : r ≤ 2)
    (hdet : a * p = b * q + r)
    (hδpos : 0 < α - (a : ℝ) / (b : ℝ))
    (hδsmall : α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2)
    (hpbound : 2 * (p : ℝ) ≤ (b : ℝ) ^ 2) : p ∈ primeSet α := by
  have hgap := determinant_gap α a b p q r hb hr hr2 hdet hδpos hδsmall hpbound
  exact (member_iff_prime_gap hα hi p).2 ⟨q, hp, hq, hgap⟩

/-- If such admissible prime pairs occur at arbitrarily large denominators
with `b ≤ p`, then the Erdős 972 conclusion holds for this slope. The
hypothesis is an explicit prime-pair statement; it is not proved here. -/
theorem infinite_of_moving_pairs (α : ℝ) (hα : 1 < α) (hi : Irrational α)
    (h : ∀ N : ℕ, ∃ a b p q r : ℕ,
      N < b ∧ b ≤ p ∧ p.Prime ∧ q.Prime ∧
      5 ≤ b ∧ 0 < r ∧ r ≤ 2 ∧ a * p = b * q + r ∧
      0 < α - (a : ℝ) / (b : ℝ) ∧
      α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2 ∧
      2 * (p : ℝ) ≤ (b : ℝ) ^ 2) : (primeSet α).Infinite := by
  apply Set.infinite_iff_exists_gt.2
  intro N
  obtain ⟨a, b, p, q, r, hbN, hbp, hp, hq, hb, hr, hr2, hdet, hδ, hδs, hpb⟩ := h N
  exact ⟨p, prime_pair_mem α a b p q r hα hi hp hq hb hr hr2 hdet hδ hδs hpb,
    lt_of_lt_of_le hbN hbp⟩


/-- A prime pair in a moving rational strip for arbitrarily large denominators
is sufficient. This is weaker than fixing a single determinant line; the
existence of such prime pairs remains an explicit hypothesis. -/
theorem infinite_of_moving_strip_pairs (α : ℝ) (hα : 1 < α) (hi : Irrational α)
    (h : ∀ N : ℕ, ∃ a b p q r : ℕ,
      N < b ∧ b ≤ p ∧ p.Prime ∧ q.Prime ∧
      0 < r ∧ 4 * r ≤ b ∧ a * p = b * q + r ∧
      0 < α - (a : ℝ) / (b : ℝ) ∧
      α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2 ∧
      2 * (p : ℝ) ≤ (b : ℝ) ^ 2) : (primeSet α).Infinite := by
  apply Set.infinite_iff_exists_gt.2
  intro N
  obtain ⟨a, b, p, q, r, hbN, hbp, hp, hq, hr, hrquarter, hdet, hδ, hδs, hpb⟩ := h N
  have hb : 0 < b := by omega
  have hgap := determinant_strip_gap α a b p q r hb hr hrquarter hdet hδ hδs hpb
  exact ⟨p, (member_iff_prime_gap hα hi p).2 ⟨q, hp, hq, hgap⟩,
    lt_of_lt_of_le hbN hbp⟩


/-- A family of early simultaneous primes in the affine determinant forms
suffices for infinitely many prime Beatty pairs. The existence of this family
is a hypothesis, not an established sieve theorem. -/
theorem infinite_of_early_affine_pairs (α : ℝ) (hα : 1 < α) (hi : Irrational α)
    (h : ∀ N : ℕ, ∃ a b u v r t : ℕ,
      N < b ∧ 5 ≤ b ∧ u < b ∧ 1 ≤ t ∧ 4 * t ≤ b ∧
      0 < r ∧ r ≤ 2 ∧ a * u = b * v + r ∧
      0 < α - (a : ℝ) / (b : ℝ) ∧
      α - (a : ℝ) / (b : ℝ) < 1 / (b : ℝ) ^ 2 ∧
      (b * t + u).Prime ∧ (a * t + v).Prime) : (primeSet α).Infinite := by
  apply infinite_of_moving_pairs α hα hi
  intro N
  obtain ⟨a, b, u, v, r, t, hbN, hb, hu, htpos, ht, hr, hr2,
    hbase, hδ, hδs, hp, hq⟩ := h N
  have hbp : b ≤ b * t + u := by
    have hm := Nat.mul_le_mul_left b htpos
    nlinarith
  refine ⟨a, b, b * t + u, a * t + v, r, hbN, hbp, hp, hq,
    hb, hr, hr2, affine_determinant a b u v r t hbase, hδ, hδs, ?_⟩
  exact parameter_size b u t (by omega) hu ht

end Erdos972.MatchingReduction
