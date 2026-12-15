import Submission.GPY.VaughanMean
import Submission.GPY.LargeConductors

/-!
# Nonprincipal character means for rough moduli

The verified Vaughan mean controls all primitive conductors above a
polylogarithmic threshold without Siegel--Walfisz.  This file proves the
finite conductor bookkeeping needed to transfer that fact to all
nonprincipal characters on moduli with no small nontrivial divisor.  The
principal character is deliberately excluded: no prime number theorem is
claimed here.
-/

open Filter Finset Real
open scoped Topology BigOperators Classical
set_option maxHeartbeats 8000000
namespace GPY.RoughConductor
open GPY.ScaleBounds GPY.PrimitiveCharacter GPY.PrimePowersCharacters
open GPY.InducedCharacters GPY.ConductorDecomposition GPY.VaughanMean
open GPY.VaughanReduction GPY.LargeConductors GPY.BVViaPrimitive

/-- A modulus has no nontrivial divisor at most `J`.  The modulus `1` is
allowed; its nonprincipal character family is empty. -/
def Rough (J q : ℕ) : Prop := ∀ r : ℕ, r ∣ q → r ≠ 1 → J < r

/-- The rough moduli in the ordinary BV range. -/
noncomputable def roughModuli (J Q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Q).filter (Rough J)

/-- The weighted primitive sum with all conductors up to `J` deleted. -/
noncomputable def largeWeighted (T J : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => if J < r then primitiveWeighted T r else 0, by simp⟩

theorem largeWeighted_nonneg (T J r : ℕ) : 0 ≤ largeWeighted T J r := by
  change 0 ≤ if J < r then primitiveWeighted T r else 0
  split_ifs <;> simp [primitiveWeighted_nonneg]

/-- A nonprincipal character has nontrivial primitive conductor. -/
theorem conductor_ne_one_of_nonprincipal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ.conductor ≠ 1 := by
  intro hc
  have hsub : Subsingleton (DirichletCharacter ℂ χ.conductor) := by
    rw [hc]
    infer_instance
  have hprim : χ.primitiveCharacter = 1 := Subsingleton.elim _ _
  exact hχ ((primitive_eq_one_iff χ).mp hprim)

/-- The maximal nonprincipal character mean at one modulus. -/
noncomputable def nonprincipalPsiMean (T q : ℕ) : ℝ := by
  classical
  exact (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
    psiCharacterMax T q χ) / (q.totient : ℝ)

/-- The corresponding mean of the inducing primitive characters. -/
noncomputable def nonprincipalInducedMean (T q : ℕ) : ℝ := by
  classical
  exact (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
    psiCharacterMax T χ.conductor χ.primitiveCharacter) / (q.totient : ℝ)

/-- Injection into the primitive divisor family, with small conductors
excluded by roughness. -/
theorem sum_nonprincipal_induced_le (T J q : ℕ) (hq : 0 < q) (hrough : Rough J q) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      psiCharacterMax T χ.conductor χ.primitiveCharacter) ≤
      ∑ r ∈ q.divisors.filter (fun r => J < r), primitivePsiMaxSum T r := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  let U := ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).image primitiveInducer
  let V := (q.divisors.filter (fun r => J < r)).sigma primitiveSet
  let f : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x => psiCharacterMax T x.1 x.2
  have hsub : U ⊆ V := by
    intro x hx
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hx
    have hχne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hJ : J < χ.conductor :=
      hrough χ.conductor χ.conductor_dvd_level (conductor_ne_one_of_nonprincipal χ hχne)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩, hJ⟩,
      (mem_primitiveSet _).2 χ.primitiveCharacter_isPrimitive⟩
  have hleft : (∑ x ∈ U, f x) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        psiCharacterMax T χ.conductor χ.primitiveCharacter := by
    rw [Finset.sum_image (primitiveInducer_injective q).injOn]
    rfl
  have hright : (∑ x ∈ V, f x) =
      ∑ r ∈ q.divisors.filter (fun r => J < r), primitivePsiMaxSum T r := by
    rw [Finset.sum_sigma]
    rfl
  rw [← hleft, ← hright]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx hnot => psiCharacterMax_nonneg _ _ _)

/-- The filtered conductor divisor sum is bounded by a nonnegative
Dirichlet convolution. -/
theorem nonprincipalInducedMean_le_convolution (T J q : ℕ) (hq : 0 < q)
    (hrough : Rough J q) :
    nonprincipalInducedMean T q ≤ (largeWeighted T J * invTotient) q := by
  classical
  have hsum := sum_nonprincipal_induced_le T J q hq hrough
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg q.totient)
  change nonprincipalInducedMean T q ≤
    (∑ r ∈ q.divisors.filter (fun r => J < r), primitivePsiMaxSum T r) / (q.totient : ℝ) at hdiv
  apply hdiv.trans
  rw [Finset.sum_div, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun r m => largeWeighted T J r * invTotient m)]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro r hr
  by_cases hJ : J < r
  · simp only [hJ, if_true]
    have hrdvd : r ∣ q := (Nat.mem_divisors.mp hr).1
    have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
    have hmpos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq hrdvd) hrpos
    have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
    have hφprod : (0 : ℝ) < (r.totient : ℝ) * ((q / r).totient : ℝ) := by
      have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast (Nat.totient_pos.mpr hrpos)
      have hmφ : (0 : ℝ) < (q / r).totient := by exact_mod_cast (Nat.totient_pos.mpr hmpos)
      positivity
    have hφle : (r.totient : ℝ) * ((q / r).totient : ℝ) ≤ (q.totient : ℝ) := by
      have h := Nat.totient_super_multiplicative r (q / r)
      rw [hmul] at h
      exact_mod_cast h
    simp only [largeWeighted, ArithmeticFunction.coe_mk, hJ, if_true]
    change primitivePsiMaxSum T r / (q.totient : ℝ) ≤
      (primitivePsiMaxSum T r / (r.totient : ℝ)) * (1 / ((q / r).totient : ℝ))
    calc
      _ ≤ primitivePsiMaxSum T r / ((r.totient : ℝ) * ((q / r).totient : ℝ)) :=
        div_le_div_of_nonneg_left (primitivePsiMaxSum_nonneg T r) hφprod hφle
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
  · simp [hJ, largeWeighted]

/-- Removing imprimitive characters costs only the explicitly bounded
non-coprime prime-power mass, even after deleting the principal character. -/
theorem nonprincipalPsiMean_le_induced_add (T q : ℕ) (hq : 0 < q) :
    nonprincipalPsiMean T q ≤ nonprincipalInducedMean T q + noncoprimeMangoldtMass T q := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  let U := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let E := noncoprimeMangoldtMass T q
  have hE : 0 ≤ E := noncoprimeMangoldtMass_nonneg T q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hcardle : (U.card : ℝ) ≤ q.totient := by
    have hn : U.card ≤ q.totient := (Finset.card_erase_le.trans (Finset.card_le_univ _)).trans_eq hcard
    exact_mod_cast hn
  have hsum : (∑ χ ∈ U, psiCharacterMax T q χ) ≤
      (∑ χ ∈ U, psiCharacterMax T χ.conductor χ.primitiveCharacter) + (q.totient : ℝ) * E := by
    calc
      _ ≤ ∑ χ ∈ U, (psiCharacterMax T χ.conductor χ.primitiveCharacter + E) :=
        Finset.sum_le_sum (fun χ hχ => psiCharacterMax_le_primitive_add T χ)
      _ = (∑ χ ∈ U, psiCharacterMax T χ.conductor χ.primitiveCharacter) + (U.card : ℝ) * E := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcardle hE) _
  have hgoal : (∑ χ ∈ U, psiCharacterMax T q χ) / (q.totient : ℝ) ≤
    (∑ χ ∈ U, psiCharacterMax T χ.conductor χ.primitiveCharacter) / (q.totient : ℝ) + E := by
   calc
    _ ≤ ((∑ χ ∈ U, psiCharacterMax T χ.conductor χ.primitiveCharacter) +
      (q.totient : ℝ) * E) / (q.totient : ℝ) := div_le_div_of_nonneg_right hsum hφ.le
    _ = _ := by field_simp
  simpa only [nonprincipalPsiMean, nonprincipalInducedMean, U, E] using hgoal

/-- On rough moduli, the primitive conductor is always above the cutoff. -/
theorem nonprincipalPsiMean_le_convolution_add (T J q : ℕ) (hq : 0 < q) (hrough : Rough J q) :
    nonprincipalPsiMean T q ≤ (largeWeighted T J * invTotient) q + noncoprimeMangoldtMass T q :=
  (nonprincipalPsiMean_le_induced_add T q hq).trans
    (add_le_add_left (nonprincipalInducedMean_le_convolution T J q hq hrough) _)

/-- The finite large-conductor sum is exactly the tail of the full primitive
weighted mean when `J ≥ 1`. -/
theorem sum_largeWeighted_eq_tail (T J Q : ℕ) (hJ : 1 ≤ J) :
    (∑ r ∈ Finset.Icc 1 Q, largeWeighted T J r) =
      ∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r := by
  classical
  unfold largeWeighted
  simp only [ArithmeticFunction.coe_mk]
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Summed finite form: only large primitive conductors appear, with a
harmless reciprocal-totient logarithmic factor and an explicit lifting error. -/
theorem rough_nonprincipal_mean_le (T J Q : ℕ) (hJ : 1 ≤ J) :
    (∑ q ∈ roughModuli J Q, nonprincipalPsiMean T q) ≤
      logScale Q ^ 3 * (∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r) +
        (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) := by
  classical
  let A := Finset.Ioc 0 Q
  let P := roughModuli J Q
  let E : ℝ := (Nat.log 2 T : ℝ) * Real.log Q
  have hA : A = Finset.Icc 1 Q := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hPsub : P ⊆ A := by
    intro q hq
    have hh := Finset.mem_filter.mp (show q ∈ (Finset.Icc 1 Q).filter (Rough J) from hq)
    rw [hA]
    exact hh.1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcard : (P.card : ℝ) ≤ Q := by
    have h := Finset.card_le_card hPsub
    rw [hA] at h
    have h' : P.card ≤ Q := by simpa using h
    exact_mod_cast h'
  have hpoint (q : ℕ) (hq : q ∈ P) :
      nonprincipalPsiMean T q ≤ (largeWeighted T J * invTotient) q + E := by
    have hh := Finset.mem_filter.mp (show q ∈ (Finset.Icc 1 Q).filter (Rough J) from hq)
    have hqpos : 0 < q := (Finset.mem_Icc.mp hh.1).1
    have hqle : q ≤ Q := (Finset.mem_Icc.mp hh.1).2
    have hlog : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqle)
    exact (nonprincipalPsiMean_le_convolution_add T J q hqpos hh.2).trans
      (add_le_add_right ((noncoprimeMangoldtMass_le T q hqpos).trans
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) _)
  have hconv0 (q : ℕ) : 0 ≤ (largeWeighted T J * invTotient) q := by
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg (fun x hx => mul_nonneg (largeWeighted_nonneg _ _ _) (invTotient_nonneg _))
  have hpointsum : (∑ q ∈ P, nonprincipalPsiMean T q) ≤
      (∑ q ∈ A, (largeWeighted T J * invTotient) q) + (Q : ℝ) * E := by
    calc
      _ ≤ ∑ q ∈ P, ((largeWeighted T J * invTotient) q + E) := Finset.sum_le_sum hpoint
      _ = (∑ q ∈ P, (largeWeighted T J * invTotient) q) + (P.card : ℝ) * E := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ q ∈ A, (largeWeighted T J * invTotient) q) + (Q : ℝ) * E := by
        apply add_le_add
        · exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun q hq hnot => hconv0 q)
        · exact mul_le_mul_of_nonneg_right hcard hE
  have hbox : (∑ q ∈ A, (largeWeighted T J * invTotient) q) ≤
      (∑ r ∈ A, largeWeighted T J r) * (∑ m ∈ A, invTotient m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ x ∈ A.product A, largeWeighted T J x.1 * invTotient x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact mul_nonneg (largeWeighted_nonneg _ _ _) (invTotient_nonneg _)
      _ = _ := by rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  have hweighted : 0 ≤ ∑ r ∈ A, largeWeighted T J r :=
    Finset.sum_nonneg (fun r hr => largeWeighted_nonneg _ _ _)
  have hinv : (∑ m ∈ A, invTotient m) ≤ logScale Q ^ 3 := by
    rw [hA]
    exact sum_invTotient_le_log_cube Q
  calc
    _ ≤ (∑ q ∈ A, (largeWeighted T J * invTotient) q) + (Q : ℝ) * E := hpointsum
    _ ≤ (∑ r ∈ A, largeWeighted T J r) * (∑ m ∈ A, invTotient m) + (Q : ℝ) * E :=
      add_le_add_left hbox _
    _ ≤ (∑ r ∈ A, largeWeighted T J r) * logScale Q ^ 3 + (Q : ℝ) * E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hinv hweighted) _
    _ = _ := by rw [hA, sum_largeWeighted_eq_tail T J Q hJ]; ring

/-- Unconditional arbitrary logarithmic savings for nonprincipal character
means, provided every nontrivial divisor of the modulus exceeds a suitable
polylogarithmic threshold. -/
theorem rough_nonprincipal_power_mean (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (B : ℕ) :
    ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ roughModuli ⌊logScale T ^ D⌋₊ ⌊(T : ℝ) ^ α⌋₊,
        nonprincipalPsiMean T q) ≤ C * (T : ℝ) / logScale T ^ B := by
  obtain ⟨D, C, hC, hlarge⟩ :=
    large_primitive_mean_of_vaughan vaughanPrimitiveMaximalMean α hα hα' (B + 3)
  refine ⟨D, C + 1, by linarith, ?_⟩
  have herror := eventually_powerLevel_induced_error α (by linarith) B
  filter_upwards [eventually_ge_atTop 1, hlarge, herror] with T hT hlargeT herrorT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  let J := ⌊logScale T ^ D⌋₊
  let L := logScale T
  have hJ : 1 ≤ J := by
    apply Nat.le_floor
    simpa using (one_le_pow₀ (logScale_ge_one T) : 1 ≤ logScale T ^ D)
  have hLp : 0 < L := by have := logScale_ge_one T; dsimp [L]; linarith
  have hQle : Q ≤ T := floor_power_le_self α (by linarith) T hT
  have hlog : logScale Q ≤ L := logScale_mono_nat hQle hT
  have hpow : logScale Q ^ 3 ≤ L ^ 3 :=
    pow_le_pow_left₀ (by have := logScale_ge_one Q; linarith) hlog 3
  have hsum0 : 0 ≤ ∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r :=
    Finset.sum_nonneg (fun r hr => primitiveWeighted_nonneg _ _)
  have hmain : logScale Q ^ 3 * (∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r) ≤
      C * (T : ℝ) / L ^ B := by
    calc
      _ ≤ L ^ 3 * (∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r) :=
        mul_le_mul_of_nonneg_right hpow hsum0
      _ ≤ L ^ 3 * (C * (T : ℝ) / L ^ (B + 3)) :=
        mul_le_mul_of_nonneg_left hlargeT (pow_nonneg hLp.le _)
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ logScale Q ^ 3 * (∑ r ∈ Finset.Ioc J Q, primitiveWeighted T r) +
      (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) := rough_nonprincipal_mean_le T J Q hJ
    _ ≤ C * (T : ℝ) / L ^ B + (T : ℝ) / L ^ B := add_le_add hmain herrorT
    _ = _ := by ring

#print axioms conductor_ne_one_of_nonprincipal
#print axioms sum_nonprincipal_induced_le
#print axioms nonprincipalInducedMean_le_convolution
#print axioms nonprincipalPsiMean_le_induced_add
#print axioms rough_nonprincipal_mean_le
#print axioms rough_nonprincipal_power_mean
end GPY.RoughConductor
