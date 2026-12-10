import FormalConjecturesUtil

/-! # Rational coverage by anchored-subdivision exponent transformations

The transformations `x ↦ 1 / (ℓ + 1 - x)`, for positive integers `ℓ`, generate every
rational in `[0,1)` from zero. This is the arithmetic step in the anchored-subdivision
approach to rational Turán exponents; no graph-theoretic closure is assumed without
an explicit hypothesis.
-/

namespace Erdos571

/-- Negative continued fractions generate every rational in `[0,1)` from zero. -/
theorem rational_unit_interval_of_anchored_closures
    (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℚ, 0 ≤ x → x < 1 → P x →
      P (1 / ((ℓ : ℚ) + 1 - x))) :
    ∀ x : ℚ, 0 ≤ x → x < 1 → P x := by
  have hfractions : ∀ q : ℕ, ∀ p : ℕ, p < q → P ((p : ℚ) / (q : ℚ)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hpq
      by_cases hp : p = 0
      · subst p
        simpa using hzero
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      have hq_pos : 0 < q := lt_trans hp_pos hpq
      let ℓ : ℕ := (q - 1) / p
      let r : ℕ := p * (ℓ + 1) - q
      have hℓ : 1 ≤ ℓ := by
        dsimp [ℓ]
        apply (Nat.le_div_iff_mul_le hp_pos).mpr
        omega
      have hdiv : p * ℓ ≤ q - 1 := Nat.mul_div_le (q - 1) p
      have hq_bound : q ≤ p * (ℓ + 1) := by
        have h := Nat.lt_mul_div_succ (q - 1) hp_pos
        change q - 1 < p * (ℓ + 1) at h
        omega
      have hrp : r < p := by
        dsimp [r]
        rw [Nat.mul_add, Nat.mul_one] at *
        omega
      have hprev : P ((r : ℚ) / (p : ℚ)) := ih p hpq r hrp
      have hp_rat : (0 : ℚ) < p := by exact_mod_cast hp_pos
      have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
      have hprev_nonneg : (0 : ℚ) ≤ (r : ℚ) / p := by positivity
      have hprev_lt : (r : ℚ) / p < 1 :=
        (div_lt_one hp_rat).mpr (by exact_mod_cast hrp)
      have hnext := hstep ℓ hℓ _ hprev_nonneg hprev_lt hprev
      have hr_cast : (r : ℚ) = (p : ℚ) * ((ℓ : ℚ) + 1) - q := by
        dsimp [r]
        rw [Nat.cast_sub hq_bound, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hident : 1 / ((ℓ : ℚ) + 1 - (r : ℚ) / p) = (p : ℚ) / q := by
        rw [hr_cast]
        field_simp [ne_of_gt hp_rat, ne_of_gt hq_rat]
        <;> ring
      simpa only [hident] using hnext
  intro x hx0 hx1
  have hnum_nonneg : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hnum_cast : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hnum_nonneg)
  have hrepr : (x.num.natAbs : ℚ) / (x.den : ℚ) = x := by
    rw [hnum_cast, Rat.num_div_den]
  have hlt : x.num.natAbs < x.den := by
    have hdiv : (x.num.natAbs : ℚ) / (x.den : ℚ) < 1 := by
      rw [hrepr]
      exact hx1
    have hden : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    exact_mod_cast (div_lt_one hden).mp hdiv
  simpa only [hrepr] using hfractions x.den x.num.natAbs hlt

/-- Arithmetic coverage of `[1,2)` using the anchored-subdivision transformations. -/
theorem rational_exponents_of_anchored_closures
    (P : ℚ → Prop) (hbase : P 1)
    (hstep : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ α : ℚ, 1 ≤ α → α < 2 → P α →
      P (1 + 1 / ((ℓ : ℚ) + 2 - α))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → P α := by
  have hunit := rational_unit_interval_of_anchored_closures
    (fun x => P (1 + x)) (by simpa using hbase) (by
      intro ℓ hℓ x hx0 hx1 hx
      have h := hstep ℓ hℓ (1 + x) (by linarith) (by linarith) hx
      convert h using 1 <;> congr 2 <;> ring)
  intro α hα1 hα2
  have h := hunit (α - 1) (by linarith) (by linarith)
  convert h using 1 <;> ring

end Erdos571

