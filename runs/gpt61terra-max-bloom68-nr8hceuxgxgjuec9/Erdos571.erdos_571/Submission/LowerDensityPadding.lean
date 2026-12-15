import Submission.LowerDensityHost
import Submission.SquareLower

/-!
# Padding the finite-field graphs to all large orders

Bertrand's postulate supplies a prime larger than any fixed bound and with
`2p^b ≤ n ≤ 2^(b+1)p^b`.  Prime fields therefore avoid every fixed finite set
of bad characteristics while remaining at a bounded multiplicative scale.
The host is embedded in `Fin n`, with all other vertices isolated.
-/

open Finset
open scoped BigOperators Classical
open E571LowerTrdeg E571LowerCertificate

namespace E571LowerDensity

/-- For every positive exponent, large `n` admit a prime field with a
comparable `b`th power, and the prime exceeds any prescribed bound. -/
theorem exists_comparable_prime_above (b B n : ℕ) (hb : 0 < b)
    (hn : 2^(b+1) * (B+1)^b ≤ n) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ 2*p^b ≤ n ∧ n ≤ 2^(b+1)*p^b := by
  let C := 2^(b+1)
  let k := Nat.nthRoot b (n / C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hne : b ≠ 0 := by omega
  have hdiv : (B+1)^b ≤ n / C := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    simpa [C, mul_comm] using hn
  have hklarge : B+1 ≤ k := (Nat.le_nthRoot_iff hne).mpr hdiv
  have hkne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k hkne
  have hklo : k^b ≤ n / C := Nat.pow_nthRoot_le (Or.inl hne)
  have hkhi : n / C < (k+1)^b := Nat.lt_pow_nthRoot_add_one hne (n / C)
  have hpkpow : p^b ≤ (2*k)^b := Nat.pow_le_pow_left hpk b
  have hkp' : k+1 ≤ p := by omega
  have hkpPow : (k+1)^b ≤ p^b := Nat.pow_le_pow_left hkp' b
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · calc
      2*p^b ≤ 2*(2*k)^b := Nat.mul_le_mul_left 2 hpkpow
      _ = C*k^b := by dsimp [C]; rw [mul_pow, pow_succ]; ring
      _ ≤ C*(n/C) := Nat.mul_le_mul_left C hklo
      _ ≤ n := Nat.mul_div_le n C
  · have hdiv' : n / C < p^b := hkhi.trans_le hkpPow
    have hquot : n / C + 1 ≤ p^b := by omega
    calc
      n = C*(n/C) + n%C := (Nat.div_add_mod n C).symm
      _ ≤ C*(n/C) + C := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt n hC)) _
      _ = C*(n/C+1) := by ring
      _ ≤ C*p^b := Nat.mul_le_mul_left C hquot

/-- The integral form of the power comparison used when padding a graph:
from `n ≤ Cq^b` and `q^e ≤ 2E` obtain an all-`n` edge bound. -/
theorem padded_exponent_bound (n q b e E C : ℕ)
    (hn : n ≤ C * q^b) (hE : q^e ≤ 2*E) :
    n^e ≤ (2^b * C^e) * E^b := by
  calc
    n^e ≤ (C*q^b)^e := Nat.pow_le_pow_left hn e
    _ = C^e * (q^e)^b := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b e]
    _ ≤ C^e * (2*E)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE b)
    _ = (2^b * C^e) * E^b := by rw [mul_pow]; ring

/-- For one fixed nonzero integral obstruction and every sufficiently large
`n`, a prime-field generic host can be padded with isolated vertices to
`Fin n`. The displayed graph is literally the mapped generic host, and its
edge count satisfies an exact integral `Ω(n^(2-a/b))` inequality. -/
theorem exists_padded_dense_nonvanishing_host
    {J : Type*} [Fintype J] (b d : ℕ) (hb : 0 < b) (hd : 1 ≤ d)
    (hsize : Fintype.card J < 2*b)
    (Δ : MvPolynomial (J × Monomial (Fin b ⊕ Fin b) d) ℤ) (hΔ : Δ ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      ∃ (c : (J × Monomial (Fin b ⊕ Fin b) d) → ZMod p)
        (ι : Tagged b (ZMod p) ↪ Fin n),
        MvPolynomial.aeval c Δ ≠ 0 ∧
        ((genericHost b d c).map ι).IsBipartite ∧
        n^(2*b - Fintype.card J) ≤
          (2^b * (2^(b+1))^(2*b - Fintype.card J)) *
            (#(((genericHost b d c).map ι).edgeFinset))^b := by
  classical
  obtain ⟨bad, _, hred⟩ := integer_polynomial_good_outside_finite_set Δ hΔ
  let B := max (bad.sup id) (Δ.totalDegree + 4)
  let N := 2^(b+1) * (B+1)^b
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨p, hp, hpB, hsmall, hlarge⟩ := exists_comparable_prime_above b B n hb hn
  letI : Fact p.Prime := ⟨hp⟩
  have hsup : bad.sup id ≤ B := Nat.le_max_left _ _
  have hdeg : Δ.totalDegree + 4 ≤ B := Nat.le_max_right _ _
  have hgood : ringChar (ZMod p) ∉ bad := by
    rw [ZMod.ringChar_zmod_n]
    intro hm
    have hh : p ≤ bad.sup id := Finset.le_sup (f := id) hm
    omega
  have hq : Δ.totalDegree + 4 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  obtain ⟨c, hc, hbip, _, hedges⟩ :=
    exists_dense_genericHost_avoiding_obstruction b d hd hsize Δ (hred (ZMod p) hgood) hq
  have hcard : Fintype.card (Tagged b (ZMod p)) ≤ n := by
    simpa only [genericHost_vertex_card, ZMod.card] using hsmall
  let ι : Tagged b (ZMod p) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  have hmap : #(((genericHost b d c).map ι).edgeFinset) = #((genericHost b d c).edgeFinset) :=
    SimpleGraph.card_edgeFinset_map ι (genericHost b d c)
  have he : p^(2*b - Fintype.card J) ≤ 2 * #((genericHost b d c).edgeFinset) := by
    simpa only [ZMod.card] using hedges
  refine ⟨p, hp, c, ι, hc, hbip.map ι, ?_⟩
  rw [hmap]
  exact padded_exponent_bound n p b (2*b - Fintype.card J)
    (#((genericHost b d c).edgeFinset)) (2^(b+1)) hlarge he

#print axioms exists_comparable_prime_above
#print axioms padded_exponent_bound
#print axioms exists_padded_dense_nonvanishing_host

end E571LowerDensity
