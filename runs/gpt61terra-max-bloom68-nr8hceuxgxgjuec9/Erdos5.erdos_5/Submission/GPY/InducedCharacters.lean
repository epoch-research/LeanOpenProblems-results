import Submission.GPY.BVViaPsi

/-!
# Imprimitive characters and the von Mangoldt sum

A character and its inducing primitive character agree at integers coprime
to the modulus.  At non-coprime integers the only von Mangoldt contributions
are prime powers dividing a fixed power of the modulus.  Using the identity
`∑_{d|n} Λ(d) = log n` gives a uniform finite error bound
`(log₂ T) log q`, without invoking any prime-distribution theorem.
-/

open Finset
open scoped BigOperators ArithmeticFunction

set_option maxHeartbeats 1000000

namespace GPY.InducedCharacters

open GPY.PrimePowersCharacters

/-- The von Mangoldt mass of integers not coprime to `q` up to `T`. -/
noncomputable def noncoprimeMangoldtMass (T q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 T).filter (fun n => ¬Nat.Coprime n q), Λ n

theorem noncoprimeMangoldtMass_nonneg (T q : ℕ) : 0 ≤ noncoprimeMangoldtMass T q :=
  Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- A prime power up to `T` which is not coprime to `q` divides
`q^(Nat.log 2 T)`. -/
theorem noncoprime_primePower_dvd_modulus_power {T q n : ℕ}
    (hnT : n ≤ T) (hnpow : IsPrimePow n) (hnc : ¬Nat.Coprime n q) :
    n ∣ q ^ Nat.log 2 T := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).1 hnpow
  have hnot : ¬Nat.Coprime p q := by
    intro hc
    apply hnc
    rw [← hpk]
    exact (Nat.coprime_pow_left_iff hk p q).2 hc
  have hpq : p ∣ q := hp.dvd_iff_not_coprime.2 hnot
  have hpow : 2 ^ k ≤ T := (Nat.pow_le_pow_left hp.two_le k).trans (hpk ▸ hnT)
  have hklog : k ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) hpow
  rw [← hpk]
  exact (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hklog)

/-- Elementary logarithmic bound for the non-coprime prime-power mass. -/
theorem noncoprimeMangoldtMass_le (T q : ℕ) (hq : 0 < q) :
    noncoprimeMangoldtMass T q ≤ (Nat.log 2 T : ℝ) * Real.log q := by
  classical
  let A := (Finset.Icc 1 T).filter (fun n => ¬Nat.Coprime n q ∧ IsPrimePow n)
  let D := (q ^ Nat.log 2 T).divisors
  have hsub : A ⊆ D := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnr := Finset.mem_Icc.mp hn'.1
    apply Nat.mem_divisors.mpr
    exact ⟨noncoprime_primePower_dvd_modulus_power hnr.2 hn'.2.2 hn'.2.1,
      (pow_pos hq _).ne'⟩
  have heq : noncoprimeMangoldtMass T q = ∑ n ∈ A, Λ n := by
    unfold noncoprimeMangoldtMass
    symm
    have hAsub : A ⊆ (Finset.Icc 1 T).filter (fun n => ¬Nat.Coprime n q) := by
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩
    apply Finset.sum_subset hAsub
    intro n hn hnot
    have hn' := Finset.mem_filter.mp hn
    have hnnp : ¬ IsPrimePow n := by
      intro hp
      exact hnot (Finset.mem_filter.mpr ⟨hn'.1, hn'.2, hp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnnp
  rw [heq]
  calc
    _ ≤ ∑ n ∈ D, Λ n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn hnot
      exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((q ^ Nat.log 2 T : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 T : ℝ) * Real.log q := by rw [Nat.cast_pow, Real.log_pow]

/-- A character and the character inducing it agree on integers coprime to
the original modulus. -/
theorem character_eq_primitive_on_coprime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hc : Nat.Coprime n q) : χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  have hi : IsCoprime (n : ℤ) (q : ℤ) := by exact_mod_cast hc
  simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hi).symm

/-- A principal character induces the principal character, and conversely. -/
theorem primitive_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro hp
    have h := χ.changeLevel_primitiveCharacter
    rw [hp, DirichletCharacter.changeLevel_one] at h
    exact h.symm
  · intro hc
    subst χ
    exact DirichletCharacter.primitiveCharacter_one

/-- Pointwise, the difference of a character and its inducing primitive
character vanishes on coprime integers and has norm at most one elsewhere. -/
theorem norm_character_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤
      if Nat.Coprime n q then 0 else 1 := by
  classical
  by_cases hc : Nat.Coprime n q
  · rw [if_pos hc, character_eq_primitive_on_coprime χ n hc, sub_self, norm_zero]
  · have hu : ¬IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h)
    simp only [hc, if_false, MulChar.map_nonunit χ hu, zero_sub, norm_neg]
    exact χ.primitiveCharacter.norm_le_one _

/-- Exact cancellation of the principal main terms, followed by the finite
non-coprime prime-power bound. -/
theorem norm_psiError_sub_primitive_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    ‖psiCharacterError q y χ -
      psiCharacterError χ.conductor y χ.primitiveCharacter‖ ≤ noncoprimeMangoldtMass y q := by
  classical
  have hprin := primitive_eq_one_iff χ
  have heq : psiCharacterError q y χ - psiCharacterError χ.conductor y χ.primitiveCharacter =
      ∑ n ∈ Finset.Ioc 0 y, (Λ n : ℂ) *
        (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) := by
    unfold psiCharacterError psiCharacterSum
    by_cases hc : χ = 1
    · have hp : χ.primitiveCharacter = 1 := hprin.2 hc
      simp only [hc, hp, if_true, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, ← mul_sub]
    · have hp : χ.primitiveCharacter ≠ 1 := fun h => hc (hprin.1 h)
      simp only [hc, hp, if_false, sub_zero, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [heq]
  have hset : Finset.Ioc 0 y = Finset.Icc 1 y := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset, noncoprimeMangoldtMass, Finset.sum_filter]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 y, ‖(Λ n : ℂ) *
        (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 y, if ¬Nat.Coprime n q then Λ n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      have hχ := norm_character_sub_primitive_le χ n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      by_cases hc : Nat.Coprime n q
      · rw [if_pos hc] at hχ
        rw [if_neg (not_not.mpr hc)]
        have hzero : ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖ = 0 :=
          le_antisymm hχ (norm_nonneg _)
        rw [hzero, mul_zero]
      · rw [if_neg hc] at hχ
        rw [if_pos hc]
        have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith

/-- Uniform explicit conductor-reduction error at an arbitrary endpoint. -/
theorem norm_psiError_sub_primitive_le_log {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    ‖psiCharacterError q y χ -
      psiCharacterError χ.conductor y χ.primitiveCharacter‖ ≤
        (Nat.log 2 y : ℝ) * Real.log q :=
  (norm_psiError_sub_primitive_le χ y).trans
    (noncoprimeMangoldtMass_le y q (Nat.pos_of_ne_zero (NeZero.ne q)))

#print axioms noncoprime_primePower_dvd_modulus_power
#print axioms noncoprimeMangoldtMass_le
#print axioms character_eq_primitive_on_coprime

/-- The non-coprime mass is monotone in the endpoint. -/
theorem noncoprimeMangoldtMass_mono {y T q : ℕ} (hy : y ≤ T) :
    noncoprimeMangoldtMass y q ≤ noncoprimeMangoldtMass T q := by
  unfold noncoprimeMangoldtMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hy))
  intro n hn hnot
  exact ArithmeticFunction.vonMangoldt_nonneg

/-- A maximal imprimitive character discrepancy is controlled by its
inducing primitive character and the non-coprime prime-power mass. -/
theorem psiCharacterMax_le_primitive_add (T : ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    psiCharacterMax T q χ ≤
      psiCharacterMax T χ.conductor χ.primitiveCharacter + noncoprimeMangoldtMass T q := by
  unfold psiCharacterMax
  apply Finset.sup'_le
  intro y hy
  have hyt : y ≤ T := (Finset.mem_Icc.mp hy).2
  have htri : ‖psiCharacterError q y χ‖ ≤
      ‖psiCharacterError q y χ - psiCharacterError χ.conductor y χ.primitiveCharacter‖ +
        ‖psiCharacterError χ.conductor y χ.primitiveCharacter‖ := by
    have heq : psiCharacterError q y χ =
        (psiCharacterError q y χ - psiCharacterError χ.conductor y χ.primitiveCharacter) +
          psiCharacterError χ.conductor y χ.primitiveCharacter := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hdiff := (norm_psiError_sub_primitive_le χ y).trans (noncoprimeMangoldtMass_mono hyt)
  have hprim := psiCharacterError_le_max χ.primitiveCharacter hyt
  unfold psiCharacterMax at hprim
  linarith

/-- The same maximal comparison with an explicit logarithmic error. -/
theorem psiCharacterMax_le_primitive_add_log (T : ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    psiCharacterMax T q χ ≤ psiCharacterMax T χ.conductor χ.primitiveCharacter +
      (Nat.log 2 T : ℝ) * Real.log q :=
  (psiCharacterMax_le_primitive_add T χ).trans
    (add_le_add_right (noncoprimeMangoldtMass_le T q (Nat.pos_of_ne_zero (NeZero.ne q))) _)

/-- Mean of the primitive character discrepancies induced by all characters
at modulus `q`. -/
noncomputable def inducedPrimitiveMean (T q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q,
    psiCharacterMax T χ.conductor χ.primitiveCharacter) / (q.totient : ℝ)

/-- At a single modulus, the average imprimitive-to-primitive error is at
most the common non-coprime mass. -/
theorem psiCharacterMean_le_induced_add (T q : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ) ≤
      inducedPrimitiveMean T q + noncoprimeMangoldtMass T q := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    (fun χ hχ => psiCharacterMax_le_primitive_add T χ)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul] at hsum
  unfold inducedPrimitiveMean
  calc
    _ ≤ ((∑ χ : DirichletCharacter ℂ q,
        psiCharacterMax T χ.conductor χ.primitiveCharacter) +
          (q.totient : ℝ) * noncoprimeMangoldtMass T q) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hsum hφ.le
    _ = _ := by field_simp

/-- The total conductor-lifting correction is logarithmic per modulus. -/
theorem psiCharacterMean_sum_le_induced_add_log (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ)) ≤
    (∑ q ∈ Finset.Icc 1 Q, inducedPrimitiveMean T q) +
      (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) := by
  have hpoint : ∀ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ) ≤
        inducedPrimitiveMean T q + (Nat.log 2 T : ℝ) * Real.log Q := by
    intro q hq
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqle : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hlog : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqle)
    exact (psiCharacterMean_le_induced_add T q hqpos).trans
      (add_le_add_right ((noncoprimeMangoldtMass_le T q hqpos).trans
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) _)
  have h := Finset.sum_le_sum hpoint
  have hcard : (Finset.Icc 1 Q).card = Q := by simp
  simpa only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul] using h

#print axioms noncoprimeMangoldtMass_mono
#print axioms psiCharacterMax_le_primitive_add
#print axioms psiCharacterMean_le_induced_add
#print axioms psiCharacterMean_sum_le_induced_add_log
#print axioms primitive_eq_one_iff
#print axioms norm_psiError_sub_primitive_le
#print axioms norm_psiError_sub_primitive_le_log

end GPY.InducedCharacters
