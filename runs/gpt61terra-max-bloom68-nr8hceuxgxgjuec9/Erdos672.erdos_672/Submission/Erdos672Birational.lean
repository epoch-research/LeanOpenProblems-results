import Submission.Erdos672ReductionObstruction

/-!
# Weighted birational charts for AP power-product surfaces

The chart below treats general factorizations `k = k₀*g` and `l = l₀*g`.
When `g = gcd(k,l)` the degrees `k₀,l₀` are coprime, so the weighted Bézout
relation used here exists.  On the nonzero open locus, the surface
`F_k(n,d)=q^l` is described by `y^g=F_k(t,1)` and one free multiplicative
parameter `s`.  This is a field-level birational statement, not a claim that
primitivity or integrality is preserved.
-/

set_option maxHeartbeats 0
open scoped BigOperators

namespace Erdos672Birational
open Erdos672ReductionObstruction

/-- The coprime weighted degrees and Bézout parameters exist for every
positive exponent. -/
theorem gcd_weighted_bezout (k l : ℕ) (hl : 0 < l) :
    ∃ g k₀ l₀ a b, g=k.gcd l ∧ 0 < g ∧
      k=k₀*g ∧ l=l₀*g ∧ k₀.Coprime l₀ ∧ k₀*a+1=l₀*b := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_right k hl
  have hcop : (k/g).Coprime (l/g) := Nat.coprime_div_gcd_div_gcd hg
  have hlg : g ∣ l := Nat.gcd_dvd_right k l
  have hl0 : 0 < l/g := Nat.div_pos (Nat.le_of_dvd hl hlg) hg
  obtain ⟨a,b,hbez⟩ := exists_weighted_bezout hl0 hcop
  refine ⟨g,k/g,l/g,a,b,rfl,hg,?_,?_,hcop,hbez⟩
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left k l)).symm
  · exact (Nat.div_mul_cancel hlg).symm

#print axioms gcd_weighted_bezout


/-- Weighted monomial recovery from nonzero `d,q`; no AP equation is
needed for this algebraic inversion. -/
theorem weighted_monomial_inverse {K : Type*} [Field K]
    (k l a b : ℕ) (hbez : k*a+1=l*b) (d q : K)
    (hd : d ≠ 0) (hq : q ≠ 0) :
    let y := q^l/d^k
    let s := d^b/q^a
    d = s^l*y^a ∧ q = s^k*y^b := by
  dsimp only
  have hdexp : (d^b)^l = (d^k)^a*d := by
    rw [←pow_mul, ←pow_mul, Nat.mul_comm b l, ←hbez, pow_succ]
  have hqexp : (q^l)^b = (q^a)^k*q := by
    rw [←pow_mul, ←pow_mul, ←hbez, Nat.mul_comm a k, pow_succ]
  constructor
  · rw [div_pow, div_pow]
    field_simp
    have hqeq : (q^a)^l=(q^l)^a := by rw [←pow_mul, ←pow_mul, Nat.mul_comm a l]
    rw [hdexp, hqeq]
    ring
  · rw [div_pow, div_pow]
    field_simp
    have hdeq : (d^b)^k=(d^k)^b := by rw [←pow_mul, ←pow_mul, Nat.mul_comm b k]
    rw [hqexp, hdeq]
    ring

/-- The forward weighted monomial relation. -/
theorem weighted_monomial_forward {K : Type*} [Field K]
    (k l a b : ℕ) (hbez : k*a+1=l*b) (s y : K) :
    (s^l*y^a)^k*y=(s^k*y^b)^l := by
  have hexp : a*k+1=b*l := by simpa [Nat.mul_comm] using hbez
  calc
    (s^l*y^a)^k*y = s^(l*k)*y^(a*k+1) := by
      simp only [mul_pow, pow_mul, pow_succ]
      ring
    _ = s^(k*l)*y^(b*l) := by rw [Nat.mul_comm l k, hexp]
    _ = (s^k*y^b)^l := by rw [mul_pow, pow_mul, pow_mul]

/-- A point on the degree-`g` curve and a free scale give a point on the
power-product surface. -/
theorem gcd_chart_to_witness {K : Type*} [Field K]
    (k₀ l₀ g a b : ℕ) (hbez : k₀*a+1=l₀*b)
    (t y s : K) (hcurve : y^g = apProduct (k₀*g) t 1) :
    let d := s^l₀*y^a
    let q := s^k₀*y^b
    apProduct (k₀*g) (t*d) d = q^(l₀*g) := by
  dsimp only
  rw [apProduct_scaled, ←hcurve]
  have hbasic := weighted_monomial_forward k₀ l₀ a b hbez s y
  have hp := congrArg (fun z : K => z^g) hbasic
  simpa only [mul_pow, ←pow_mul, Nat.mul_assoc] using hp

/-- Every surface point on the nonzero open determines the degree-`g`
curve coordinate and is recovered by the weighted monomial formulas. -/
theorem witness_to_gcd_chart {K : Type*} [Field K]
    (k₀ l₀ g a b : ℕ) (hbez : k₀*a+1=l₀*b)
    (n d q : K) (hd : d ≠ 0) (hq : q ≠ 0)
    (hprod : apProduct (k₀*g) n d = q^(l₀*g)) :
    let t := n/d
    let y := q^l₀/d^k₀
    let s := d^b/q^a
    y^g = apProduct (k₀*g) t 1 ∧
      d = s^l₀*y^a ∧ q = s^k₀*y^b ∧ n=t*d := by
  dsimp only
  have hscaled : d^(k₀*g)*apProduct (k₀*g) (n/d) 1=q^(l₀*g) := by
    have hh := apProduct_scaled (k₀*g) (n/d) d
    have hn : n/d*d=n := by field_simp
    rw [hn,hprod] at hh
    exact hh.symm
  have hcurve : (q^l₀/d^k₀)^g=apProduct (k₀*g) (n/d) 1 := by
    rw [div_pow, ←pow_mul, ←pow_mul]
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    simpa [mul_comm] using hscaled.symm
  obtain ⟨h1,h2⟩ := weighted_monomial_inverse k₀ l₀ a b hbez d q hd hq
  refine ⟨hcurve,h1,h2,?_⟩
  field_simp

#print axioms weighted_monomial_inverse

/-- The reverse substitution recovers all three chart coordinates. -/
theorem gcd_chart_recover {K : Type*} [Field K]
    (k₀ l₀ a b : ℕ) (hbez : k₀*a+1=l₀*b)
    (t y s : K) (hy : y ≠ 0) (hs : s ≠ 0) :
    let d := s^l₀*y^a
    let q := s^k₀*y^b
    (t*d)/d=t ∧ q^l₀/d^k₀=y ∧ d^b/q^a=s := by
  dsimp only
  have hd : s^l₀*y^a ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hy)
  constructor
  · field_simp
  constructor
  · apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    simpa only [mul_comm] using (weighted_monomial_forward k₀ l₀ a b hbez s y).symm
  · exact weighted_recover k₀ l₀ a b hbez s y hs hy

#print axioms gcd_chart_recover

#print axioms weighted_monomial_forward
#print axioms gcd_chart_to_witness
#print axioms witness_to_gcd_chart

end Erdos672Birational
