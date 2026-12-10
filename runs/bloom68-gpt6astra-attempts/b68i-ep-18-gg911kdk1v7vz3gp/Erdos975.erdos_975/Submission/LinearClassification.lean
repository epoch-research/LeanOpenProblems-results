import FormalConjecturesUtil

/-!
# Classification of eventually positive irreducible linear polynomials

An irreducible integer polynomial of degree one which is eventually positive
has a positive natural-number slope and coprime integer coefficients.
-/

open Filter Polynomial

namespace Erdos975

/-- An eventually positive irreducible polynomial of degree one has the form
`C (a : ℤ) * X + C b`, with `a > 0` and coprime coefficients. -/
theorem exists_pos_coprime_linear_of_natDegree_eq_one
    (f : Polynomial ℤ) (hdegree : f.natDegree = 1)
    (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a : ℕ, ∃ b : ℤ, 0 < a ∧ IsCoprime (a : ℤ) b ∧
      f = C (a : ℤ) * X + C b := by
  obtain ⟨c, hc, b, hf⟩ := Polynomial.natDegree_eq_one.mp hdegree
  have hcpos : 0 < c := by
    have hpos' : ∀ᶠ n : ℤ in atTop, 1 ≤ c * n + b := by
      simpa only [← hf, eval_add, eval_mul, eval_C, eval_X] using hpos
    obtain ⟨n, hn, hn0, hnb⟩ :=
      (hpos'.and ((eventually_ge_atTop (0 : ℤ)).and (eventually_ge_atTop b))).exists
    by_contra hnot
    have hc' : c ≤ -1 := by omega
    have hcn := mul_le_mul_of_nonneg_right hc' hn0
    nlinarith
  have hprimitive : (C c * X + C b).IsPrimitive := by
    rw [hf]
    exact hirr.isPrimitive (by omega)
  have hcop : IsCoprime c b := by
    apply IsRelPrime.isCoprime
    intro d hdc hdb
    apply hprimitive d
    exact dvd_add (dvd_mul_of_dvd_left (map_dvd C hdc) X) (map_dvd C hdb)
  refine ⟨c.toNat, b, ?_, ?_, ?_⟩
  · omega
  · simpa only [Int.toNat_of_nonneg hcpos.le] using hcop
  · simpa only [Int.toNat_of_nonneg hcpos.le] using hf.symm

end Erdos975
