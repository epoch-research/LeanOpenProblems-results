import Submission.Spec

/-!
# Structural tests for Erdős 975

These are independent of either admitted statement in `Submission.Spec`.  They
show that admissible integer polynomials are irreducible over the rationals,
remain so after a nonconstant rational affine substitution, and cannot have
fixed nonconstant rational-polynomial factorizations on an infinite set.  The
explicit cyclotomic quartic is a nontrivial admissible example; its special
prime divisibility is verified separately below.
-/

open Polynomial Filter
open scoped Topology Nat ArithmeticFunction.sigma

namespace Erdos975CounterexampleSearch

/-- An irreducible nonconstant integer polynomial is primitive, so Gauss's
lemma implies irreducibility over the rationals. -/
theorem irreducible_over_rat (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hirr.isPrimitive hdeg)).mp hirr

/-- Irreducibility survives any nonconstant rational affine change of input.
Over the integers the content may change, so the target is explicitly `ℚ[X]`. -/
theorem affine_irreducible (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (a b : ℚ) (ha : a ≠ 0) :
    Irreducible ((f.map (Int.castRingHom ℚ)).comp (C a * X + C b)) := by
  let : Invertible a := invertibleOfNonzero ha
  have h := (MulEquiv.irreducible_iff (algEquivCMulXAddC a b)).2
    (irreducible_over_rat f hdeg hirr)
  simpa only [algEquivCMulXAddC_apply, ← comp_eq_aeval] using h

/-- Two fixed rational polynomials cannot both have positive degree and
multiply to the affine restriction of an admissible `f` at infinitely many
natural arguments.  This also rules out residue-class-wise factorizations by
integer-valued polynomials. -/
theorem no_infinite_polynomial_factorization (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (a b : ℚ) (ha : a ≠ 0) (g h : ℚ[X])
    (hinf : Set.Infinite {n : ℕ |
      ((f.map (Int.castRingHom ℚ)).comp (C a * X + C b)).eval (n : ℚ) =
        g.eval (n : ℚ) * h.eval (n : ℚ)}) :
    g.natDegree = 0 ∨ h.natDegree = 0 := by
  let P := (f.map (Int.castRingHom ℚ)).comp (C a * X + C b)
  have himage : Set.Infinite ((fun n : ℕ => (n : ℚ)) '' {n : ℕ |
      P.eval (n : ℚ) = g.eval (n : ℚ) * h.eval (n : ℚ)}) :=
    hinf.image (Nat.cast_injective.injOn)
  have heq : P = g * h := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply himage.mono
    rintro _ ⟨n, hn, rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_mul] using hn
  have hIr : Irreducible P := affine_irreducible f hdeg hirr a b ha
  rcases hIr.2 heq with hg | hh
  · exact Or.inl (natDegree_eq_zero_of_isUnit hg)
  · exact Or.inr (natDegree_eq_zero_of_isUnit hh)




/-- Restricting to an arithmetic progression can create a fixed integer
content even though rational irreducibility is preserved. This is not a
counterexample: the extra factor is constant. -/
theorem affine_can_gain_integer_content :
    Irreducible (X + 1 : ℤ[X]) ∧
    ((X + 1 : ℤ[X]).comp (2 * X + 1) = 2 * (X + 1)) ∧
    ¬ Irreducible ((X + 1 : ℤ[X]).comp (2 * X + 1)) := by
  have hirr : Irreducible (X + 1 : ℤ[X]) := by
    simpa [cyclotomic_two] using (cyclotomic.irreducible (n := 2) (by decide))
  have htwo : ¬ IsUnit (2 : ℤ[X]) := by
    intro hu
    have hu' : IsUnit (2 : ℤ) := by
      apply Polynomial.isUnit_C.mp
      simpa using hu
    exact Int.prime_two.not_isUnit hu'
  have hfac : (X + 1 : ℤ[X]).comp (2 * X + 1) = 2 * (X + 1) := by
    simp [add_comp]
    ring
  refine ⟨hirr, hfac, ?_⟩
  intro h
  exact (h.2 hfac).elim htwo hirr.not_isUnit

/-- For every nonconstant integer polynomial, the specification's eventual
positivity hypothesis is exactly positivity of the leading coefficient. -/
theorem eventual_positive_iff_leading_positive (f : ℤ[X]) (hdeg : f.natDegree ≠ 0) :
    (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) ↔ 0 < f.leadingCoeff := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hPdeg : 0 < P.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    dsimp [P]
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    exact Nat.pos_of_ne_zero hdeg
  have hPlc : P.leadingCoeff = (f.leadingCoeff : ℝ) := by
    dsimp [P]
    rw [leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hPeval (n : ℤ) : P.eval (n : ℝ) = ((f.eval n : ℤ) : ℝ) := by
    dsimp [P]
    rw [eval_map]
    simp
  constructor
  · intro hp
    by_contra! hleading
    have hnonpos : P.leadingCoeff ≤ 0 := by
      rw [hPlc]
      exact Int.cast_nonpos.mpr hleading
    have hneg : ∀ᶠ n : ℤ in atTop, P.eval (n : ℝ) < 0 :=
      (P.tendsto_atBot_of_leadingCoeff_nonpos hPdeg hnonpos |>.comp
        (tendsto_intCast_atTop_atTop (R := ℝ))).eventually_lt_atBot 0
    obtain ⟨n, hpos, hn⟩ := (hp.and hneg).exists
    rw [hPeval] at hn
    have hn' : (1 : ℝ) ≤ ((f.eval n : ℤ) : ℝ) := by exact_mod_cast hpos
    linarith
  · intro hleading
    have hnonneg : 0 ≤ P.leadingCoeff := by
      rw [hPlc]
      exact le_of_lt (Int.cast_pos.mpr hleading)
    have hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ P.eval (n : ℝ) :=
      (P.tendsto_atTop_of_leadingCoeff_nonneg hPdeg hnonneg |>.comp
        (tendsto_intCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
    filter_upwards [hpos] with n hn
    rw [hPeval] at hn
    exact_mod_cast hn

/-- A superficially plausible quadratic is nonconstant and eventually
positive, but the factors `X-1` and `X+1` rule out irreducibility. -/
theorem square_minus_one_ineligible :
    (X ^ 2 - 1 : ℤ[X]).natDegree ≠ 0 ∧
    (∀ᶠ z : ℤ in atTop, 1 ≤ (X ^ 2 - 1 : ℤ[X]).eval z) ∧
    ¬ Irreducible (X ^ 2 - 1 : ℤ[X]) := by
  have hfac : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
  have hminusdeg : (X - 1 : ℤ[X]).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℤ)
  have hplusdeg : (X + 1 : ℤ[X]).natDegree = 1 := by
    simpa using natDegree_X_add_C (1 : ℤ)
  have hminusne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro heq
    simp [heq] at hminusdeg
  have hplusne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro heq
    simp [heq] at hplusdeg
  have hminus : ¬ IsUnit (X - 1 : ℤ[X]) := by
    apply not_isUnit_of_natDegree_pos
    rw [hminusdeg]
    decide
  have hplus : ¬ IsUnit (X + 1 : ℤ[X]) := by
    apply not_isUnit_of_natDegree_pos
    rw [hplusdeg]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac, natDegree_mul hminusne hplusne, hminusdeg, hplusdeg]
    decide
  · filter_upwards [eventually_ge_atTop (2 : ℤ)] with z hz
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    nlinarith
  · intro hirr
    exact (hirr.2 hfac).elim hminus hplus

/-- In contrast the similar polynomial `X²+1` is admissible: it is the
fourth cyclotomic polynomial. -/
theorem square_plus_one_admissible :
    (X ^ 2 + 1 : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
    (∀ᶠ z : ℤ in atTop, 1 ≤ (X ^ 2 + 1 : ℤ[X]).eval z) := by
  have h4 : cyclotomic 4 ℤ = (X ^ 2 + 1 : ℤ[X]) := by
    have hc := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at hc
    simpa only [add_comm] using hc
  have h := (cyclotomic.irreducible (n := 4) (by decide))
  rw [h4] at h
  refine ⟨?_, h, ?_⟩
  · rw [← h4, natDegree_cyclotomic]
    decide
  · filter_upwards [] with z
    simp only [eval_add, eval_pow, eval_X, eval_one]
    nlinarith [sq_nonneg z]

/-- The fifth cyclotomic polynomial is the quartic with positive coefficients. -/
theorem phi5_explicit : (cyclotomic 5 ℤ) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  ring

/-- A genuinely irreducible higher-degree example satisfying every hypothesis. -/
theorem phi5_admissible :
    (cyclotomic 5 ℤ).natDegree ≠ 0 ∧ Irreducible (cyclotomic 5 ℤ) ∧
      (∀ᶠ z : ℤ in atTop, 1 ≤ (cyclotomic 5 ℤ).eval z) := by
  refine ⟨?_, cyclotomic.irreducible (by decide), ?_⟩
  · rw [natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 5)]
    decide
  · filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
    rw [phi5_explicit]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    have h2 : 0 ≤ z ^ 2 := by positivity
    have h3 : 0 ≤ z ^ 3 := by positivity
    have h4 : 0 ≤ z ^ 4 := by positivity
    omega


/-- At natural cutoffs the formal sum for the quartic is exactly the
classical divisor sum, with the `n = 0` term included. -/
theorem phi5_sum_natural (N : ℕ) :
    Erdos975.Erdos975Sum (cyclotomic 5 ℤ) N =
      ∑ n ≤ N, (((n ^ 4 + n ^ 3 + n ^ 2 + n + 1).divisors.card : ℕ) : ℝ) := by
  have h (n : ℕ) : ((n : ℤ) ^ 4 + (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + n + 1) =
      ((n ^ 4 + n ^ 3 + n ^ 2 + n + 1 : ℕ) : ℤ) := by push_cast; rfl
  simp only [Erdos975.Erdos975Sum, Nat.floor_natCast, phi5_explicit, eval_add,
    eval_pow, eval_X, eval_one, Nat.floor_int, ArithmeticFunction.sigma_zero_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [h n, Int.toNat_natCast]

/-- A prime not dividing the cyclotomic index and dividing a value of that
cyclotomic polynomial is congruent to one modulo the index. -/
theorem prime_factor_cyclotomic_mod_one {k p n : ℕ}
    (hk : k ≠ 0) (hp : p.Prime) (hpk : ¬ p ∣ k)
    (hd : (p : ℤ) ∣ (cyclotomic k ℤ).eval (n : ℤ)) :
    p ≡ 1 [MOD k] := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (k : ZMod p) := NeZero.of_not_dvd (ZMod p) hpk
  have hroot : IsRoot (cyclotomic k (ZMod p)) (n : ZMod p) := by
    rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map]
    have hcast : (n : ZMod p) = (Int.castRingHom (ZMod p)) (n : ℤ) := by simp
    rw [hcast, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have hprim : IsPrimitiveRoot (n : ZMod p) k := isRoot_cyclotomic_iff.mp hroot
  have hn0 : (n : ZMod p) ≠ 0 := (hprim.isUnit hk).ne_zero
  have hdiv : k ∣ p - 1 := by
    rw [hprim.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hn0
  exact ((Nat.modEq_iff_dvd' hp.pos).2 hdiv).symm

/-- Every prime divisor of a fifth cyclotomic value is either `5` or
congruent to `1` modulo `5`. -/
theorem phi5_prime_factor_restriction {p n : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ (cyclotomic 5 ℤ).eval (n : ℤ)) :
    p = 5 ∨ p ≡ 1 [MOD 5] := by
  by_cases h : p = 5
  · exact Or.inl h
  · right
    apply prime_factor_cyclotomic_mod_one (by decide) hp ?_ hd
    intro hdiv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hdiv with hone | hfive
    · exact hp.ne_one hone
    · exact h hfive


/-- A finite field of prime order has four primitive fifth roots of unity
exactly when its multiplicative group has order divisible by five. -/
theorem primitive_fifth_root_count (p : ℕ) [hp : Fact p.Prime] :
    (primitiveRoots 5 (ZMod p)).card = if 5 ∣ p - 1 then 4 else 0 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  by_cases hd : 5 ∣ p - 1
  · simp only [if_pos hd]
    have hd' : 5 ∣ Fintype.card (ZMod p)ˣ := by simpa only [hcard] using hd
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 5 hd'
    have hord : orderOf (u : ZMod p) = 5 := by
      have h := orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective u
      simpa only [Units.coeHom_apply, hu] using h
    have hprim : IsPrimitiveRoot (u : ZMod p) 5 := IsPrimitiveRoot.iff_orderOf.mpr hord
    simpa only [Nat.totient_prime (by decide : Nat.Prime 5)] using hprim.card_primitiveRoots
  · simp only [if_neg hd]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hprim : IsPrimitiveRoot u 5 := (mem_primitiveRoots (by decide : 0 < 5)).mp hu
    have hu0 : u ≠ 0 := (hprim.isUnit (by decide)).ne_zero
    have hdiv := ZMod.orderOf_dvd_card_sub_one hu0
    rw [← hprim.eq_orderOf] at hdiv
    exact hd hdiv

/-- Away from the bad prime `5`, this is the exact number of roots of the
fifth cyclotomic polynomial modulo `p`. -/
theorem phi5_roots_mod_prime_count (p : ℕ) [hp : Fact p.Prime] (hp5 : p ≠ 5) :
    (cyclotomic 5 (ZMod p)).roots.toFinset.card = if 5 ∣ p - 1 then 4 else 0 := by
  classical
  have hpnot : ¬ p ∣ 5 := by
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hd with hone | hfive
    · exact hp.out.ne_one hone
    · exact hp5 hfive
  let : NeZero (5 : ZMod p) := NeZero.of_not_dvd (ZMod p) hpnot
  have heq := (cyclotomic.roots_to_finset_eq_primitiveRoots (n := 5) (R := ZMod p))
  rw [Multiset.toFinset_eq roots_cyclotomic_nodup] at heq
  rw [heq]
  exact primitive_fifth_root_count p


/-- Away from the bad prime `5`, all roots are simple, so Hensel lifting
preserves their count over the prime-power moduli.  This theorem only states
separability, not the Hensel-lifting conclusion. -/
theorem phi5_separable_mod_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : p ≠ 5) :
    (cyclotomic 5 (ZMod p)).Separable := by
  have hpnot : ¬ p ∣ 5 := by
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hd with hone | hfive
    · exact hp.out.ne_one hone
    · exact hp5 hfive
  let : NeZero (5 : ZMod p) := NeZero.of_not_dvd (ZMod p) hpnot
  exact separable_cyclotomic 5 (ZMod p)

/-- The single bad-prime root is `1 mod 5`. -/
theorem phi5_five_dvd_iff (n : ℤ) :
    (5 : ℤ) ∣ (cyclotomic 5 ℤ).eval n ↔ n % 5 = 1 := by
  have hfinite : ∀ z : ZMod 5, z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 ↔ z = 1 := by decide
  have h1 : (5 : ℤ) ∣ (cyclotomic 5 ℤ).eval n ↔ (n : ZMod 5) = 1 := by
    have hcast : (((cyclotomic 5 ℤ).eval n : ℤ) : ZMod 5) = 0 ↔
        (5 : ℤ) ∣ (cyclotomic 5 ℤ).eval n := by
      simpa using ZMod.intCast_zmod_eq_zero_iff_dvd ((cyclotomic 5 ℤ).eval n) 5
    rw [← hcast]
    simpa [phi5_explicit] using hfinite (n : ZMod 5)
  rw [h1]
  simpa using (ZMod.intCast_eq_intCast_iff' n 1 5)

/-- There are no fifth-cyclotomic roots modulo `25`, and thus none modulo a
higher power of `5`. -/
theorem phi5_twenty_five_not_dvd (n : ℤ) :
    ¬ (25 : ℤ) ∣ (cyclotomic 5 ℤ).eval n := by
  have hfinite : ∀ z : ZMod 25, z ^ 4 + z ^ 3 + z ^ 2 + z + 1 ≠ 0 := by decide
  have hcast : (((cyclotomic 5 ℤ).eval n : ℤ) : ZMod 25) = 0 ↔
      (25 : ℤ) ∣ (cyclotomic 5 ℤ).eval n := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd ((cyclotomic 5 ℤ).eval n) 25
  rw [← hcast]
  simpa [phi5_explicit] using hfinite (n : ZMod 25)

#print axioms irreducible_over_rat
#print axioms affine_irreducible
#print axioms no_infinite_polynomial_factorization
#print axioms affine_can_gain_integer_content
#print axioms eventual_positive_iff_leading_positive
#print axioms square_minus_one_ineligible
#print axioms square_plus_one_admissible
#print axioms phi5_explicit
#print axioms phi5_admissible
#print axioms phi5_sum_natural
#print axioms prime_factor_cyclotomic_mod_one
#print axioms phi5_prime_factor_restriction
#print axioms primitive_fifth_root_count
#print axioms phi5_roots_mod_prime_count
#print axioms phi5_separable_mod_prime
#print axioms phi5_five_dvd_iff
#print axioms phi5_twenty_five_not_dvd

end Erdos975CounterexampleSearch
