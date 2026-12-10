import Mathlib

/-!
# Ceiling continued fractions generate all rational numbers in `[0,1)`

The numerator descent is carried out on arbitrary natural fraction presentations;
no coprimality or normalization lemma is needed. For `0 < p < q`, put
`k = (q - 1) / p` and `r = p - 1 - (q - 1) % p`. Then
`k ≥ 1`, `r < p`, and `(k + 1) * p = q + r`.
Thus `p/q = 1 / (k + 1 - r/p)` and strong induction on `p` terminates.
-/

namespace Erdos571Proof.RationalClosure

/-- The integral ceiling-descent step, including its reconstruction equation. -/
theorem ceiling_step {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ k r : ℕ, 1 ≤ k ∧ r < p ∧ (k + 1) * p = q + r := by
  let k := (q - 1) / p
  let r := p - 1 - (q - 1) % p
  have hm : (q - 1) % p < p := Nat.mod_lt _ hp
  have hdiv := Nat.mod_add_div (q - 1) p
  have hk : 1 ≤ k := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    omega
  refine ⟨k, r, hk, ?_, ?_⟩
  · dsimp [r]
    omega
  · dsimp [k, r]
    rw [Nat.add_mul, Nat.one_mul]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),
      Nat.sub_add_cancel (show 1 ≤ q by omega),
      Nat.sub_add_cancel (show (q - 1) % p ≤ p - 1 by omega)]

/-- Pure arithmetic induction principle for the negative/ceiling continued
fraction maps. All assumptions are ordinary theorem parameters. -/
theorem rational_ceiling_induction (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ x : ℚ, 0 ≤ x → x < 1 → ∀ k : ℕ, 1 ≤ k →
      P x → P (1 / ((k : ℚ) + 1 - x))) :
    ∀ x : ℚ, 0 ≤ x → x < 1 → P x := by
  have hfractions : ∀ p q : ℕ, p < q → P ((p : ℚ) / q) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hpq
      by_cases hp0 : p = 0
      · simpa [hp0] using hzero
      have hp : 0 < p := Nat.pos_of_ne_zero hp0
      have hq : 0 < q := hp.trans hpq
      obtain ⟨k, r, hk, hr, he⟩ := ceiling_step hp hpq
      have hy0 : 0 ≤ (r : ℚ) / p := by positivity
      have hy1 : (r : ℚ) / p < 1 := by
        apply (div_lt_one (by exact_mod_cast hp : (0 : ℚ) < p)).mpr
        exact_mod_cast hr
      have hy : P ((r : ℚ) / p) := ih r hr p hr
      have heQ : ((k : ℚ) + 1) * p = q + r := by exact_mod_cast he
      have hden : (k : ℚ) + 1 - (r : ℚ) / p = (q : ℚ) / p := by
        apply (eq_div_iff (by exact_mod_cast hp.ne' : (p : ℚ) ≠ 0)).mpr
        field_simp
        linarith
      have hrec : (1 : ℚ) / ((k : ℚ) + 1 - (r : ℚ) / p) = (p : ℚ) / q := by
        rw [hden]
        field_simp
      rw [← hrec]
      exact hstep _ hy0 hy1 k hk hy
  intro x hx0 hx1
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hrepr : (x.num.toNat : ℚ) / x.den = x := by
    change ((x.num.toNat : ℤ) : ℚ) / x.den = x
    rw [Int.toNat_of_nonneg hnum, x.num_div_den]
  have hlt : x.num.toNat < x.den := by
    have h := (div_lt_one (by exact_mod_cast x.den_pos : (0 : ℚ) < x.den)).mp
      (show (x.num.toNat : ℚ) / x.den < 1 by simpa [hrepr] using hx1)
    exact_mod_cast h
  rw [← hrepr]
  exact hfractions _ _ hlt

end Erdos571Proof.RationalClosure
