import Submission.PolynomialReduction

/-!
# Arithmetic of polynomial root counts

For an integer polynomial, the successful representatives in `[0,q)` are in
bijection with the roots in `ZMod q` when `q > 0`. The Chinese remainder theorem
restricts to these root subtypes, so the residue counts are multiplicative at
coprime moduli. Their real-valued arithmetic function is zero at modulus zero.

All counts over general moduli use root subtypes, not `Polynomial.roots`:
the latter requires a domain. The degree bound is only asserted at prime
moduli, with a nonzero reduction polynomial.
-/

open Polynomial

namespace Erdos975

noncomputable section

/-- Divisibility of an integer polynomial value is equivalent to vanishing
of its reduction. This also holds at modulus zero. -/
lemma polynomialDivisibility_iff_eval₂_eq_zero (f : Polynomial ℤ) (q n : ℕ) :
    polynomialDivisibility f q n ↔
      f.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) = 0 := by
  rw [polynomialDivisibility, Polynomial.eval₂_at_natCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

/-- Cast a successful representative to a root modulo `q`; the inverse takes
its canonical natural-number representative `ZMod.val`. -/
def polynomialResidueEquivRoots (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    ↥((Finset.range q).filter (polynomialDivisibility f q)) ≃
      {x : ZMod q // f.eval₂ (Int.castRingHom (ZMod q)) x = 0} := by
  letI : NeZero q := ⟨hq.ne'⟩
  refine
    { toFun := fun r ↦ ⟨(r.1 : ZMod q),
        (polynomialDivisibility_iff_eval₂_eq_zero f q r.1).mp
          (Finset.mem_filter.mp r.2).2⟩
      invFun := fun x ↦ ⟨x.1.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr x.1.val_lt,
          (polynomialDivisibility_iff_eval₂_eq_zero f q x.1.val).mpr ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa only [ZMod.natCast_zmod_val] using x.2
  · intro r
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp r.2).1)
  · intro x
    exact Subtype.ext (ZMod.natCast_zmod_val x.1)

/-- Exact cardinality of the root subtype for every positive modulus. -/
theorem residueCount_polynomial_eq_nat_card (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    residueCount (polynomialDivisibility f) q =
      Nat.card {x : ZMod q // f.eval₂ (Int.castRingHom (ZMod q)) x = 0} := by
  simpa only [Nat.card_eq_finsetCard, residueCount] using
    Nat.card_congr (polynomialResidueEquivRoots f hq)

/-- A `Fintype.card` version of the root-count identity. -/
theorem residueCount_polynomial_eq_fintype_card (f : Polynomial ℤ) (q : ℕ) [NeZero q] :
    residueCount (polynomialDivisibility f) q =
      Fintype.card {x : ZMod q // f.eval₂ (Int.castRingHom (ZMod q)) x = 0} := by
  rw [residueCount_polynomial_eq_nat_card f (NeZero.pos q), Nat.card_eq_fintype_card]

private lemma map_intPolynomial_eval₂ {R S : Type*} [Ring R] [Ring S]
    (g : R →+* S) (f : Polynomial ℤ) (x : R) :
    g (f.eval₂ (Int.castRingHom R) x) =
      f.eval₂ (Int.castRingHom S) (g x) := by
  rw [Polynomial.hom_eval₂, show g.comp (Int.castRingHom R) =
    Int.castRingHom S from Subsingleton.elim _ _]

/-- The Chinese remainder equivalence restricted to polynomial roots.
No positivity assumptions are needed for this equivalence of subtypes. -/
def polynomialRootsChineseRemainder (f : Polynomial ℤ) {m n : ℕ} (h : m.Coprime n) :
    {x : ZMod (m * n) // f.eval₂ (Int.castRingHom (ZMod (m * n))) x = 0} ≃
      {x : ZMod m // f.eval₂ (Int.castRingHom (ZMod m)) x = 0} ×
        {x : ZMod n // f.eval₂ (Int.castRingHom (ZMod n)) x = 0} := by
  let e := ZMod.chineseRemainder h
  refine (e.toEquiv.subtypeEquiv (q := fun y ↦
    f.eval₂ (Int.castRingHom (ZMod m)) y.1 = 0 ∧
      f.eval₂ (Int.castRingHom (ZMod n)) y.2 = 0) ?_).trans
        (Equiv.subtypeProdEquivProd
          (p := fun x : ZMod m ↦ f.eval₂ (Int.castRingHom (ZMod m)) x = 0)
          (q := fun x : ZMod n ↦ f.eval₂ (Int.castRingHom (ZMod n)) x = 0))
  intro x
  rw [← e.map_eq_zero_iff, Prod.ext_iff]
  change
    (((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom)
        (f.eval₂ (Int.castRingHom (ZMod (m * n))) x) = 0 ∧
      ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom)
        (f.eval₂ (Int.castRingHom (ZMod (m * n))) x) = 0) ↔ _
  rw [map_intPolynomial_eval₂, map_intPolynomial_eval₂]
  rfl

/-- There are no representatives in `[0,0)`, regardless of the polynomial. -/
@[simp] lemma residueCount_polynomial_zero (f : Polynomial ℤ) :
    residueCount (polynomialDivisibility f) 0 = 0 := by
  simp [residueCount]

/-- There is exactly one root modulo one, even for the zero polynomial. -/
@[simp] lemma residueCount_polynomial_one (f : Polynomial ℤ) :
    residueCount (polynomialDivisibility f) 1 = 1 := by
  simp [residueCount, Finset.filter_singleton, polynomialDivisibility]

/-- Polynomial residue counts are multiplicative at coprime moduli.
This includes modulus zero, whose representative count is zero. -/
theorem residueCount_polynomial_mul (f : Polynomial ℤ) {m n : ℕ} (h : m.Coprime n) :
    residueCount (polynomialDivisibility f) (m * n) =
      residueCount (polynomialDivisibility f) m *
        residueCount (polynomialDivisibility f) n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [residueCount_polynomial_eq_nat_card f (Nat.pos_of_ne_zero (mul_ne_zero hm hn)),
    residueCount_polynomial_eq_nat_card f (Nat.pos_of_ne_zero hm),
    residueCount_polynomial_eq_nat_card f (Nat.pos_of_ne_zero hn)]
  exact (Nat.card_congr (polynomialRootsChineseRemainder f h)).trans (Nat.card_prod _ _)

/-- The real arithmetic function of polynomial root counts. Its value at zero
is zero because the representative range is empty, not because it counts roots
in `ZMod 0`. -/
def polynomialRootArithmetic (f : Polynomial ℤ) : ArithmeticFunction ℝ where
  toFun q := (residueCount (polynomialDivisibility f) q : ℝ)
  map_zero' := by simp

@[simp] lemma polynomialRootArithmetic_apply (f : Polynomial ℤ) (q : ℕ) :
    polynomialRootArithmetic f q = (residueCount (polynomialDivisibility f) q : ℝ) := rfl

@[simp] lemma polynomialRootArithmetic_zero (f : Polynomial ℤ) :
    polynomialRootArithmetic f 0 = 0 := by simp

@[simp] lemma polynomialRootArithmetic_one (f : Polynomial ℤ) :
    polynomialRootArithmetic f 1 = 1 := by simp

lemma polynomialRootArithmetic_nonneg (f : Polynomial ℤ) (q : ℕ) :
    0 ≤ polynomialRootArithmetic f q := Nat.cast_nonneg _

/-- Multiplicativity of the real root-counting arithmetic function, with no
nonzero or degree assumptions on the integer polynomial. -/
theorem polynomialRootArithmetic_isMultiplicative (f : Polynomial ℤ) :
    (polynomialRootArithmetic f).IsMultiplicative := by
  refine ⟨polynomialRootArithmetic_one f, ?_⟩
  intro m n h
  simp only [polynomialRootArithmetic_apply, residueCount_polynomial_mul f h, Nat.cast_mul]

lemma polynomialRootArithmetic_mul (f : Polynomial ℤ) {m n : ℕ} (h : m.Coprime n) :
    polynomialRootArithmetic f (m * n) =
      polynomialRootArithmetic f m * polynomialRootArithmetic f n :=
  (polynomialRootArithmetic_isMultiplicative f).map_mul_of_coprime h

/-- Over the field `ZMod p`, a nonzero reduction has at most its degree many
roots. No such assertion is made for general composite moduli. -/
theorem nat_card_polynomialRoots_prime_le_natDegree_map (f : Polynomial ℤ) {p : ℕ}
    (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    Nat.card {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0} ≤
      (f.map (Int.castRingHom (ZMod p))).natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card]
  apply le_of_not_gt
  intro hcard
  apply hf
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun x : {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0} ↦ x.1)
    Subtype.val_injective _ hcard
  intro x
  simpa only [Polynomial.eval_map] using x.2

/-- The sharp degree bound in terms of the reduction polynomial. -/
theorem residueCount_polynomial_prime_le_natDegree_map (f : Polynomial ℤ) {p : ℕ}
    (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    residueCount (polynomialDivisibility f) p ≤
      (f.map (Int.castRingHom (ZMod p))).natDegree := by
  rw [residueCount_polynomial_eq_nat_card f hp.pos]
  exact nat_card_polynomialRoots_prime_le_natDegree_map f hp hf

/-- A convenient bound by the degree of the original integer polynomial.
Nonvanishing of its reduction is essential. -/
theorem residueCount_polynomial_prime_le_natDegree (f : Polynomial ℤ) {p : ℕ}
    (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    residueCount (polynomialDivisibility f) p ≤ f.natDegree :=
  (residueCount_polynomial_prime_le_natDegree_map f hp hf).trans Polynomial.natDegree_map_le

/-- The prime degree bound for the real-valued arithmetic function. -/
theorem polynomialRootArithmetic_prime_le_natDegree (f : Polynomial ℤ) {p : ℕ}
    (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    polynomialRootArithmetic f p ≤ (f.natDegree : ℝ) := by
  rw [polynomialRootArithmetic_apply]
  exact_mod_cast residueCount_polynomial_prime_le_natDegree f hp hf

end

end Erdos975
