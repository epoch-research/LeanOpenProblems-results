import Mathlib

set_option autoImplicit false

/-!
# A root-count mean foundation: analytic transfer and the good-prime bridge

This file is independent of `Submission` and `Root975Transfer`. Its root count
uses the literal representatives `0, …, q-1`, including zero polynomial values.

## Proved results

* `HasMean.convolution`: an ordinary mean for `a` and absolute summability of
  `b(n)/n` imply the mean `A * ∑ b(n)/n` for their Dirichlet convolution. Neither
  factor is required to be nonnegative.
* `hasMean_idealNormCoeff`, `idealMeanConstant_pos`: the unconditional positive
  mean for all-ideal norm coefficients, using Mathlib's ideal-count theorem.
* `positive_root_mean_of_correction`: a closing theorem whose only remaining
  inputs are weighted absolute summability and positivity of the canonical
  correction `idealNormCoeff⁻¹ * rootCoeff`.
* `exists_goodPrime_model`: for every irreducible integer polynomial of positive
  degree, the root and ideal first Euler coefficients agree outside finitely
  many primes. Nonmonic polynomials are integrally normalized; primitivity,
  irreducibility of the normalization, existence of an integral primitive
  element, and nonzero conductor exponent are all proved.

## Not claimed

The weighted absolute convergence and positivity of `rootCorrection` for a
general irreducible polynomial are not established here. In particular this
file does **not** prove the full unconditional positive root-count mean, or
Erdős 975. First-coefficient agreement alone is not a prime-power estimate.
-/

noncomputable section

open Filter Finset Polynomial
open scoped Topology NumberField nonZeroDivisors

namespace Root975Mean

/-- The number of roots of `f` modulo `q`, with the literal residue representatives. -/
def rootCount (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter (fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ))).card

@[simp] theorem rootCount_zero (f : ℤ[X]) : rootCount f 0 = 0 := by
  simp [rootCount]

@[simp] theorem rootCount_one (f : ℤ[X]) : rootCount f 1 = 1 := by
  simp [rootCount]

/-- Summatory function on the positive integers. -/
def summatory (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, a n

@[simp] theorem summatory_zero (a : ℕ → ℝ) : summatory a 0 = 0 := by
  simp [summatory]

/-- An ordinary (not logarithmic) mean on the positive integers. -/
def HasMean (a : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun N : ℕ => summatory a N / (N : ℝ)) atTop (𝓝 A)

/-- A convergent normalized summatory function is bounded at every natural cutoff.
No sign condition on the coefficients is needed. -/
theorem HasMean.summatory_bound {a : ℕ → ℝ} {A : ℝ} (ha : HasMean a A) :
    ∃ C > 0, ∀ N : ℕ, ‖summatory a N‖ ≤ C * N := by
  obtain ⟨C, hC, hbound⟩ :=
    (Metric.isBounded_range_of_tendsto _ ha).exists_pos_norm_le
  refine ⟨C, hC, fun N => ?_⟩
  by_cases hN : N = 0
  · simp [hN]
  · have h := hbound _ (Set.mem_range_self N)
    rw [norm_div, Real.norm_natCast] at h
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mp h

/-- The natural quotient, after division by the original cutoff, tends to `1/d`.
This includes `d = 0` with Lean's usual totalized division. -/
theorem tendsto_natDiv_div (d : ℕ) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop
      (𝓝 ((d : ℝ)⁻¹)) := by
  have h := (tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ (d : ℝ)⁻¹ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv,
    Nat.floor_div_eq_div] using h

/-- The pointwise dilation limit used by the convolution transfer. -/
theorem HasMean.tendsto_summatory_natDiv {a : ℕ → ℝ} {A : ℝ}
    (ha : HasMean a A) (d : ℕ) :
    Tendsto (fun N : ℕ => summatory a (N / d) / (N : ℝ)) atTop
      (𝓝 (A / (d : ℝ))) := by
  by_cases hd : d = 0
  · simp [hd]
  have h := (ha.comp (Nat.tendsto_div_const_atTop hd)).mul (tendsto_natDiv_div d)
  rw [← div_eq_mul_inv] at h
  apply h.congr
  intro N
  dsimp only [Function.comp_def]
  by_cases hNd : N / d = 0
  · simp [hNd]
  · have hm : ((N / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNd
    field_simp

/-- The summatory function of a Dirichlet convolution, rearranged as a finite
sum over the correction-factor variable. -/
theorem summatory_convolution (a b : ArithmeticFunction ℝ) (N : ℕ) :
    summatory (a * b : ArithmeticFunction ℝ) N =
      ∑ d ∈ Icc 1 N, b d * summatory a (N / d) := by
  have h (M : ℕ) : Icc 1 M = Ioc 0 M := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [summatory, h]
  rw [mul_comm a b, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]

/-- Exact infinite-sum form of the convolution mean. All but finitely many
summands vanish, including the `d = 0` summand. -/
theorem convolution_mean_eq_tsum (a b : ArithmeticFunction ℝ) (N : ℕ) :
    summatory (a * b : ArithmeticFunction ℝ) N / (N : ℝ) =
      ∑' d : ℕ, b d * (summatory a (N / d) / (N : ℝ)) := by
  rw [tsum_eq_sum (s := Icc 1 N)]
  · rw [summatory_convolution, sum_div]
    exact sum_congr rfl fun d _ => by ring
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hNd : N < d := by
        simp only [mem_Icc, not_and_or, not_le] at hd
        omega
      simp [Nat.div_eq_of_lt hNd]

/-- **General Dirichlet-convolution mean transfer.** If `a` has ordinary mean
`A` and `∑ |b(n)|/n` converges, then `a * b` has mean
`A * ∑ b(n)/n`. The coefficients of either factor may have either sign. -/
theorem HasMean.convolution {a b : ArithmeticFunction ℝ} {A : ℝ}
    (ha : HasMean a A)
    (hb : Summable (fun n : ℕ => ‖b n‖ / (n : ℝ))) :
    HasMean (a * b : ArithmeticFunction ℝ) (A * ∑' n : ℕ, b n / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := ha.summatory_bound
  have hlim (d : ℕ) :
      Tendsto (fun N : ℕ => b d * (summatory a (N / d) / (N : ℝ))) atTop
        (𝓝 (A * (b d / (d : ℝ)))) := by
    have heq : b d * (A / (d : ℝ)) = A * (b d / (d : ℝ)) := by ring
    simpa only [heq] using (ha.tendsto_summatory_natDiv d).const_mul (b d)
  have hdom : ∀ N d : ℕ,
      ‖b d * (summatory a (N / d) / (N : ℝ))‖ ≤ C * (‖b d‖ / (d : ℝ)) := by
    intro N d
    by_cases hN : N = 0
    · simp only [hN, Nat.cast_zero, div_zero, mul_zero, norm_zero]
      positivity
    by_cases hd : d = 0
    · simp [hd]
    have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [norm_mul, norm_div, Real.norm_natCast]
    calc
      ‖b d‖ * (‖summatory a (N / d)‖ / (N : ℝ))
          ≤ ‖b d‖ * ((C * (N / d : ℕ)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hbound _) hNr.le) (norm_nonneg _)
      _ ≤ ‖b d‖ * ((C * ((N : ℝ) / (d : ℝ))) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left Nat.cast_div_le hC.le) hNr.le) (norm_nonneg _)
      _ = C * (‖b d‖ / (d : ℝ)) := by field_simp
  have h := tendsto_tsum_of_dominated_convergence (hb.mul_left C) hlim
    (Filter.Eventually.of_forall hdom)
  rw [tsum_mul_left] at h
  exact h.congr (fun N => (convolution_mean_eq_tsum a b N).symm)

/-! ## The unconditional number-field input -/

section NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The finite norm fiber of nonzero integral ideals. The construction is the
real-coefficient/counting specialization of TauCeti's `NormCoeff` construction;
only Mathlib's finite-norm-fiber theorem is needed here. -/
def normFiber (n : ℕ) : Finset ((Ideal (𝓞 K))⁰) :=
  ((Ideal.finite_setOfPred_absNorm_eq n).preimage
    Subtype.val_injective.injOn).toFinset

@[simp] theorem mem_normFiber {I : (Ideal (𝓞 K))⁰} {n : ℕ} :
    I ∈ normFiber K n ↔ Ideal.absNorm (I : Ideal (𝓞 K)) = n := by
  simp [normFiber]

@[simp] theorem normFiber_zero : normFiber K 0 = ∅ := by
  ext I
  simp only [mem_normFiber, Finset.notMem_empty, iff_false]
  exact (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'

@[simp] theorem normFiber_one : normFiber K 1 = {1} := by
  classical
  ext I
  simp [Ideal.absNorm_eq_one_iff, Subtype.ext_iff]

/-- The number of nonzero integral ideals of absolute norm `n`, as a real
arithmetic function. This counts all such ideals, not only cyclic quotients. -/
def idealNormCoeff : ArithmeticFunction ℝ where
  toFun n := ((normFiber K n).card : ℝ)
  map_zero' := by simp

@[simp] theorem idealNormCoeff_apply (n : ℕ) :
    idealNormCoeff K n = ((normFiber K n).card : ℝ) := rfl

@[simp] theorem idealNormCoeff_one : idealNormCoeff K 1 = 1 := by simp

theorem idealNormCoeff_nonneg (n : ℕ) : 0 ≤ idealNormCoeff K n := by
  simp only [idealNormCoeff_apply]
  positivity

/-- Regrouping the finite ideal count by its positive integral norm. -/
theorem summatory_idealNormCoeff (N : ℕ) :
    summatory (idealNormCoeff K) N =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) := by
  classical
  let s := (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N).toFinset
  have hs (I : (Ideal (𝓞 K))⁰) : I ∈ s ↔ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := by
    simp [s]
  have hc : s.card = ∑ n ∈ Icc 1 N, (normFiber K n).card := by
    calc
      s.card = ∑ n ∈ Icc 1 N,
          (s.filter (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = n)).card :=
        card_eq_sum_card_fiberwise (fun I hI => mem_Icc.mpr
          ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, (hs I).mp hI⟩)
      _ = _ := by
        apply sum_congr rfl
        intro n hn
        congr 1
        ext I
        simp only [mem_filter, hs, mem_normFiber]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨h ▸ (mem_Icc.mp hn).2, h⟩
  have hcard : Nat.card {I : (Ideal (𝓞 K))⁰ //
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} = s.card :=
    Nat.card_eq_card_finite_toFinset
      (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N)
  rw [hcard]
  change (∑ n ∈ Icc 1 N, ((normFiber K n).card : ℝ)) = (s.card : ℝ)
  rw [hc, Nat.cast_sum]

/-- The usual positive residue in the ideal-counting theorem. -/
def idealMeanConstant : ℝ :=
  (2 ^ NumberField.InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    NumberField.Units.regulator K * NumberField.classNumber K) /
    (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)

theorem idealMeanConstant_pos : 0 < idealMeanConstant K := by
  have hr := NumberField.Units.regulator_pos K
  have hc := NumberField.classNumber_pos K
  have ht := NumberField.Units.torsionOrder_pos K
  have hd : (NumberField.discr K : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
  unfold idealMeanConstant
  positivity

/-- **Unconditional positive mean for all-ideal norm coefficients.** This is
Mathlib's ideal-count theorem, with the cutoff and coefficients expressed in
exactly the form needed by the Dirichlet-convolution transfer. -/
theorem hasMean_idealNormCoeff : HasMean (idealNormCoeff K) (idealMeanConstant K) := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro N
  dsimp only [Function.comp_def]
  rw [summatory_idealNormCoeff]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun I => Nat.cast_le))

/-- Convolution with the ideal coefficients now has a known mean, without any
further Tauberian or number-field hypothesis. -/
theorem hasMean_idealNormCoeff_convolution (b : ArithmeticFunction ℝ)
    (hb : Summable (fun n : ℕ => ‖b n‖ / (n : ℝ))) :
    HasMean (idealNormCoeff K * b : ArithmeticFunction ℝ)
      (idealMeanConstant K * ∑' n : ℕ, b n / (n : ℝ)) :=
  (hasMean_idealNormCoeff K).convolution hb

end NumberField


/-! ## A precise remaining-arithmetic interface -/

/-- The root counts as an ordinary arithmetic function, with value zero at zero. -/
def rootCoeff (f : ℤ[X]) : ArithmeticFunction ℝ where
  toFun n := (rootCount f n : ℝ)
  map_zero' := by simp

@[simp] theorem rootCoeff_apply (f : ℤ[X]) (n : ℕ) :
    rootCoeff f n = (rootCount f n : ℝ) := rfl

@[simp] theorem rootCoeff_one (f : ℤ[X]) : rootCoeff f 1 = 1 := by simp

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse at `1` is available because exactly one ideal has norm one. -/
@[instance_reducible] def idealNormCoeffOneInvertible : Invertible (idealNormCoeff K 1) := by
  rw [idealNormCoeff_one]
  exact invertibleOne

/-- The canonical Dirichlet correction, defined algebraically. Its definition
alone gives no convergence or positivity theorem. -/
def rootCorrection (f : ℤ[X]) : ArithmeticFunction ℝ :=
  ArithmeticFunction.dirichletInverse (idealNormCoeff K) (idealNormCoeffOneInvertible K) *
    rootCoeff f

/-- An exact, unconditional coefficient identity. All the analytic difficulty
is in the weighted absolute convergence and positivity of this correction. -/
theorem idealNormCoeff_mul_rootCorrection (f : ℤ[X]) :
    idealNormCoeff K * rootCorrection K f = rootCoeff f := by
  rw [rootCorrection, ← mul_assoc, ArithmeticFunction.self_mul_dirichletInverse, one_mul]

/-- A fully proved closing theorem: to obtain a positive root-count mean it
suffices to prove the two displayed arithmetic properties of the canonical
correction. It does NOT assume a root-count mean. -/
theorem positive_root_mean_of_correction (f : ℤ[X])
    (hs : Summable (fun n : ℕ => ‖rootCorrection K f n‖ / (n : ℝ)))
    (hp : 0 < ∑' n : ℕ, rootCorrection K f n / (n : ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun N : ℕ => (∑ q ∈ Icc 1 N, (rootCount f q : ℝ)) / (N : ℝ))
        atTop (𝓝 A) := by
  refine ⟨idealMeanConstant K * ∑' n : ℕ, rootCorrection K f n / (n : ℝ),
    mul_pos (idealMeanConstant_pos K) hp, ?_⟩
  have h := hasMean_idealNormCoeff_convolution K (rootCorrection K f) hs
  rw [idealNormCoeff_mul_rootCorrection] at h
  exact h

/-! ## Literal residues and roots in finite quotient rings -/

theorem eval_map_natCast (f : ℤ[X]) (q r : ℕ) :
    (f.map (Int.castRingHom (ZMod q))).eval (r : ZMod q) =
      ((f.eval (r : ℤ) : ℤ) : ZMod q) := by
  simp

/-- The literal representatives used in `rootCount` are equivalent to roots
in `ZMod q`. The restriction `q ≠ 0` is essential here. -/
def rootResidueEquiv (f : ℤ[X]) (q : ℕ) [NeZero q] :
    {r : ℕ // r ∈ (range q).filter (fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ))} ≃
      {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0} where
  toFun r := ⟨(r.val : ZMod q), by
    rw [eval_map_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.mp r.prop).2⟩
  invFun x := ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_map_natCast,
      ZMod.natCast_zmod_val]
    exact x.prop⟩⟩
  left_inv r := by
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp r.prop).1)
  right_inv x := by
    apply Subtype.ext
    exact ZMod.natCast_zmod_val _

/-- The modular root count as a cardinality, without a separability or
monicity assumption. -/
theorem rootCount_eq_card_zmod (f : ℤ[X]) (q : ℕ) [NeZero q] :
    rootCount f q =
      Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0} := by
  rw [← Nat.card_congr (rootResidueEquiv f q), Nat.card_eq_fintype_card]
  simp [rootCount]

/-- Evaluating an integer polynomial commutes with any ring homomorphism. -/
theorem map_eval_intPolynomial {R S : Type*} [Ring R] [Ring S]
    (f : ℤ[X]) (φ : R →+* S) (x : R) :
    φ ((f.map (Int.castRingHom R)).eval x) =
      (f.map (Int.castRingHom S)).eval (φ x) := by
  simp only [Polynomial.eval_map, Polynomial.hom_eval₂]
  rw [show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

/-- CRT for the root sets themselves, valid also when one of the moduli is zero. -/
def rootCRTEquiv (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    {x : ZMod (m * n) // (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0} ≃
      {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).eval x = 0} ×
      {x : ZMod n // (f.map (Int.castRingHom (ZMod n))).eval x = 0} := by
  let e := ZMod.chineseRemainder h
  refine (e.toEquiv.subtypeEquiv (q := fun x : ZMod m × ZMod n =>
    (f.map (Int.castRingHom (ZMod m))).eval x.1 = 0 ∧
    (f.map (Int.castRingHom (ZMod n))).eval x.2 = 0) ?_).trans
      (Equiv.subtypeProdEquivProd
        (p := fun x : ZMod m => (f.map (Int.castRingHom (ZMod m))).eval x = 0)
        (q := fun x : ZMod n => (f.map (Int.castRingHom (ZMod n))).eval x = 0))
  intro x
  have he : e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x) =
      ((f.map (Int.castRingHom (ZMod m))).eval (e x).1,
       (f.map (Int.castRingHom (ZMod n))).eval (e x).2) := by
    apply Prod.ext
    · exact map_eval_intPolynomial f ((RingHom.fst _ _).comp e.toRingHom) x
    · exact map_eval_intPolynomial f ((RingHom.snd _ _).comp e.toRingHom) x
  rw [← e.map_eq_zero_iff, he]
  exact Prod.ext_iff

/-- The literal root count is multiplicative, including its value zero at zero. -/
theorem rootCount_mul (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    rootCount f (m * n) = rootCount f m * rootCount f n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  rw [rootCount_eq_card_zmod, rootCount_eq_card_zmod, rootCount_eq_card_zmod,
    Nat.card_congr (rootCRTEquiv f h), Nat.card_prod]

theorem rootCoeff_isMultiplicative (f : ℤ[X]) : (rootCoeff f).IsMultiplicative := by
  refine ⟨rootCoeff_one f, fun h => ?_⟩
  simp only [rootCoeff_apply, rootCount_mul f h, Nat.cast_mul]

/-! ## The good-prime Kummer–Dedekind bridge -/

/-- Roots over a field correspond to the monic linear factors among the
normalized irreducible factors. Multiplicities are deliberately forgotten. -/
def rootsEquivLinearFactors {F : Type*} [Field F] [DecidableEq F] (P : F[X]) (hP : P ≠ 0) :
    {x : F // P.eval x = 0} ≃
      {Q : F[X] // Q ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset ∧
        Q.natDegree = 1} := by
  classical
  refine {
    toFun := fun x => ⟨X - C x.val, ?_, natDegree_X_sub_C _⟩
    invFun := fun Q => ⟨-Q.val.coeff 0, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simp only [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hP]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr x.prop⟩
  · have hQ := (Polynomial.mem_normalizedFactors_iff hP).mp
      (Multiset.mem_toFinset.mp Q.prop.1)
    have heq : Q.val = X - C (-Q.val.coeff 0) := by
      simpa only [map_neg, sub_neg_eq_add] using hQ.2.1.eq_X_add_C Q.prop.2
    exact dvd_iff_isRoot.mp (heq ▸ hQ.2.2)
  · intro x
    apply Subtype.ext
    simp
  · intro Q
    apply Subtype.ext
    have hQ := (Polynomial.mem_normalizedFactors_iff hP).mp
      (Multiset.mem_toFinset.mp Q.prop.1)
    simpa only [map_neg, sub_neg_eq_add] using (hQ.2.1.eq_X_add_C Q.prop.2).symm

/-- At a prime not dividing the conductor exponent, roots of the minimal
polynomial correspond exactly to primes of residual degree one. The exponent
condition is not silently dropped (and can be vacuous for a nongenerator). -/
def minpolyRootsEquivDegreeOnePrimes (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    {x : ZMod p //
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).eval x = 0} ≃
      {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
        Ideal.inertiaDeg (P : Ideal (𝓞 K)) ℤ = 1} := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  refine (rootsEquivLinearFactors _
    (map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun Q : (ZMod p)[X] => Q ∈ RingOfIntegers.monicFactorsMod θ p)
    (fun Q => Q.natDegree = 1)).symm.trans ?_
  refine e.symm.subtypeEquiv ?_
  intro Q
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hp Q.prop]

/-- A cardinality form of the good-prime algebraic bridge, for the literal
root count defined at the beginning of this file. -/
theorem rootCount_minpoly_eq_degreeOnePrimes (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    rootCount (minpoly ℤ θ) p =
      Nat.card {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
        Ideal.inertiaDeg (P : Ideal (𝓞 K)) ℤ = 1} := by
  rw [rootCount_eq_card_zmod]
  exact Nat.card_congr (minpolyRootsEquivDegreeOnePrimes K θ p hp)

/-- Independently of a defining element, an ideal of norm a rational prime is
exactly a prime above it of residual degree one. -/
def normPrimeEquivDegreeOnePrimes (p : ℕ) [Fact p.Prime] :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = p} ≃
      {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
        Ideal.inertiaDeg (P : Ideal (𝓞 K)) ℤ = 1} := by
  have hp : p.Prime := Fact.out
  refine {
    toFun := fun I => ?_
    invFun := fun P => ?_
    left_inv := ?_
    right_inv := ?_ }
  · have hN : (Ideal.absNorm (I.val : Ideal (𝓞 K))).Prime := I.prop.symm ▸ hp
    let hprime : (I.val : Ideal (𝓞 K)).IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (Nat.irreducible_iff_prime.mpr hN.prime)
    let hover : (I.val : Ideal (𝓞 K)).LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_iff _ _).mpr (by
        simpa only [I.prop, Ideal.under_def] using Ideal.span_singleton_absNorm hN)
    refine ⟨⟨I.val.val, hprime, hover⟩, ?_⟩
    apply (Nat.pow_eq_self_iff hp.one_lt).mp
    exact (Ideal.pow_inertiaDeg p (I.val : Ideal (𝓞 K))).trans I.prop
  · have hN : Ideal.absNorm (P.val : Ideal (𝓞 K)) = p := by
      rw [← Ideal.pow_inertiaDeg p (P.val : Ideal (𝓞 K)), P.prop, pow_one]
    exact ⟨⟨P.val.val, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
      (hN.symm ▸ hp.ne_zero)⟩, hN⟩
  · intro I
    rfl
  · intro P
    rfl

/-- **First Euler coefficient agreement at every good prime.** This is a real
algebraic bridge to the all-ideal counting theorem, not an assertion that the
higher prime-power coefficients also agree. -/
theorem rootCount_minpoly_eq_normFiber_card (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    rootCount (minpoly ℤ θ) p = (normFiber K p).card := by
  rw [rootCount_minpoly_eq_degreeOnePrimes K θ p hp,
    ← Nat.card_congr (normPrimeEquivDegreeOnePrimes K p)]
  exact Nat.card_eq_card_finite_toFinset _

theorem rootCoeff_minpoly_prime (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    rootCoeff (minpoly ℤ θ) p = idealNormCoeff K p := by
  simp only [rootCoeff_apply, idealNormCoeff_apply,
    rootCount_minpoly_eq_normFiber_card K θ p hp]

/-- The coefficient at a prime in a Dirichlet product. -/
theorem convolution_apply_prime (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) :
    (a * b) p = a p * b 1 + a 1 * b p := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun m n => a m * b n),
    hp.sum_divisors]
  simp only [Nat.div_self hp.pos, Nat.div_one]

@[simp] theorem rootCorrection_one (f : ℤ[X]) : rootCorrection K f 1 = 1 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a 1)
    (idealNormCoeff_mul_rootCorrection K f)
  simpa using h

/-- The first correction coefficient is exactly the difference of the two
first Euler coefficients. -/
theorem rootCorrection_prime (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    rootCorrection K f p = rootCoeff f p - idealNormCoeff K p := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a p)
    (idealNormCoeff_mul_rootCorrection K f)
  rw [convolution_apply_prime _ _ hp, rootCorrection_one, idealNormCoeff_one,
    mul_one, one_mul] at h
  linarith

/-- Thus the first-order term of the local correction vanishes at every good
prime. This does not assert any bound on its higher-order terms. -/
theorem rootCorrection_minpoly_prime_zero (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    rootCorrection K (minpoly ℤ θ) p = 0 := by
  rw [rootCorrection_prime _ _ (Fact.out : p.Prime),
    rootCoeff_minpoly_prime K θ p hp, sub_self]

/-- If the order has nonzero conductor exponent, only finitely many prime
first-coefficients of the correction can be nonzero. The hypothesis is kept
explicit: an arbitrary integral element need not generate the number field. -/
theorem finite_prime_support_rootCorrection_minpoly (θ : 𝓞 K)
    (hθ : RingOfIntegers.exponent θ ≠ 0) :
    {p : ℕ | p.Prime ∧ rootCorrection K (minpoly ℤ θ) p ≠ 0}.Finite := by
  apply (RingOfIntegers.exponent θ).divisors.finite_toSet.subset
  intro p hp
  have hdiv : p ∣ RingOfIntegers.exponent θ := by
    by_contra hn
    let : Fact p.Prime := ⟨hp.1⟩
    exact hp.2 (rootCorrection_minpoly_prime_zero K θ p hn)
  exact Nat.mem_divisors.mpr ⟨hdiv, hθ⟩

/-! ## A nonmonic polynomial is not silently treated as monic -/

/-- Multiplication of a root by the leading coefficient gives a bijection
with the roots of the integral normalization, at any modulus where that
leading coefficient is a unit. This includes composite moduli. -/
def rootIntegralNormalizationEquiv (f : ℤ[X]) (hf : 1 ≤ f.natDegree)
    (q : ℕ) (hu : IsUnit ((f.leadingCoeff : ℤ) : ZMod q)) :
    {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0} ≃
      {x : ZMod q //
        (f.integralNormalization.map (Int.castRingHom (ZMod q))).eval x = 0} := by
  let u : (ZMod q)ˣ := hu.unit
  have hu' : (u : ZMod q) = ((f.leadingCoeff : ℤ) : ZMod q) := hu.unit_spec
  refine u.mulLeft.subtypeEquiv ?_
  intro x
  change (f.map (Int.castRingHom (ZMod q))).eval x = 0 ↔
    (f.integralNormalization.map (Int.castRingHom (ZMod q))).eval ((u : ZMod q) * x) = 0
  rw [hu', Polynomial.eval_map, Polynomial.eval_map]
  have he := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hf
    (Int.castRingHom (ZMod q)) x
  simp only [Int.coe_castRingHom] at he
  rw [he]
  exact (IsUnit.mul_right_eq_zero ((show IsUnit ((f.leadingCoeff : ℤ) : ZMod q) from
    hu).pow (f.natDegree - 1))).symm

/-- Exact root-count preservation under integral normalization away from the
leading-coefficient bad moduli. No irreducibility hypothesis is needed. -/
theorem rootCount_integralNormalization (f : ℤ[X]) (hf : 1 ≤ f.natDegree)
    (q : ℕ) (hu : IsUnit ((f.leadingCoeff : ℤ) : ZMod q)) :
    rootCount f q = rootCount f.integralNormalization q := by
  by_cases hq : q = 0
  · simp [hq]
  let : NeZero q := ⟨hq⟩
  rw [rootCount_eq_card_zmod, rootCount_eq_card_zmod]
  exact Nat.card_congr (rootIntegralNormalizationEquiv f hf q hu)

/-- In particular the nonmonic-to-monic step is justified at a prime not
dividing the leading coefficient, rather than asserted at the excluded primes. -/
theorem rootCount_integralNormalization_prime (f : ℤ[X]) (hf : 1 ≤ f.natDegree)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    rootCount f p = rootCount f.integralNormalization p := by
  apply rootCount_integralNormalization f hf p
  exact isUnit_iff_ne_zero.mpr (fun hz =>
    hp ((ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mp hz))

/-- Scaling the roots by a unit is multiplicatively invertible on polynomials.
It need not be additive, and only a multiplicative equivalence is claimed. -/
def scaleRootsMulEquiv {F : Type*} [Field F] (u : Fˣ) : F[X] ≃* F[X] where
  toFun P := P.scaleRoots (u : F)
  invFun P := P.scaleRoots (↑u⁻¹ : F)
  left_inv P := by
    dsimp
    rw [← Polynomial.scaleRoots_mul, Units.mul_inv, Polynomial.scaleRoots_one]
  right_inv P := by
    dsimp
    rw [← Polynomial.scaleRoots_mul, Units.inv_mul, Polynomial.scaleRoots_one]
  map_mul' P Q := Polynomial.mul_scaleRoots_of_noZeroDivisors P Q _

/-- For a nonconstant irreducible integer polynomial, integral normalization
really is an irreducible monic polynomial; no primitivity is assumed for free. -/
theorem irreducible_integralNormalization {f : ℤ[X]} (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) : Irreducible f.integralNormalization := by
  have hprim : f.IsPrimitive := hf.isPrimitive (by omega)
  have hQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf
  have hl : (algebraMap ℤ ℚ) f.leadingCoeff ≠ 0 := by
    exact (map_ne_zero_iff (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero)
  let u : ℚˣ := Units.mk0 ((algebraMap ℤ ℚ) f.leadingCoeff) hl
  have hs : Irreducible ((f.map (algebraMap ℤ ℚ)).scaleRoots (algebraMap ℤ ℚ f.leadingCoeff)) :=
    (MulEquiv.irreducible_iff (scaleRootsMulEquiv u)).mpr hQ
  rw [← Polynomial.map_scaleRoots f f.leadingCoeff (algebraMap ℤ ℚ) hl,
    ← Polynomial.integralNormalization_mul_C_leadingCoeff,
    Polynomial.map_mul, Polynomial.map_C] at hs
  have hnQ : Irreducible (f.integralNormalization.map (algebraMap ℤ ℚ)) :=
    (irreducible_mul_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hl))).mp hs
  have hnprim := (Polynomial.monic_integralNormalization hf.ne_zero).isPrimitive
  exact (hnprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr hnQ

/-! ## Finiteness of the order bad primes -/

/-- An integral element that is the generator of a rational power basis has
nonzero conductor exponent. The proof uses the nonzero power-basis
discriminant to exhibit a nonzero integer in the conductor. Thus the
finite-index/order issue is proved, rather than hidden in a good-prime claim. -/
theorem exponent_ne_zero_of_powerBasis (θ : 𝓞 K) (B : PowerBasis ℚ K)
    (hB : B.gen = (θ : K)) : RingOfIntegers.exponent θ ≠ 0 := by
  have hInt : IsIntegral ℤ B.gen := hB.symm ▸ θ.isIntegral_coe
  have hDInt : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by
      rw [B.basis_eq_pow]
      exact hInt.pow _)
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hDInt
  have hd0 : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ B.basis
    rw [← hd, h, map_zero]
  have hdmem : (d : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro z
    have hz : Algebra.discr ℚ B.basis • (z : K) ∈
        Algebra.adjoin ℤ ({(θ : K)} : Set K) := by
      simpa only [hB] using Algebra.discr_mul_isIntegral_mem_adjoin ℚ hInt z.isIntegral_coe
    have hz' : (((d : 𝓞 K) * z : 𝓞 K) : K) ∈
        Algebra.adjoin ℤ ({(θ : K)} : Set K) := by
      rw [← hd, IsScalarTower.algebraMap_smul] at hz
      simpa only [Algebra.smul_def, map_mul, map_intCast, algebraMap_int_eq, Int.coe_castRingHom] using hz
    have he : (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).map
        (IsScalarTower.toAlgHom ℤ (𝓞 K) K) =
          Algebra.adjoin ℤ ({(θ : K)} : Set K) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← he, Subalgebra.mem_map] at hz'
    obtain ⟨y, hy, hy'⟩ := hz'
    exact (NumberField.RingOfIntegers.coe_injective hy') ▸ hy
  have hdunder : d ∈ Ideal.under ℤ (conductor ℤ θ) := by
    change (algebraMap ℤ (𝓞 K)) d ∈ conductor ℤ θ
    simpa using hdmem
  intro hzero
  have hbot : Ideal.under ℤ (conductor ℤ θ) = ⊥ := Ideal.absNorm_eq_zero_iff.mp hzero
  exact hd0 (by simpa only [hbot, Submodule.mem_bot] using hdunder)

/-- The conductor exponent is nonzero for every integral primitive element. -/
theorem exponent_ne_zero_of_adjoin_eq_top (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)) hθ
  exact exponent_ne_zero_of_powerBasis K θ B rfl

/-- The integral-domain form of the monic-irreducible characterization of a
minimal polynomial, specialized to an integer polynomial in a number field. -/
theorem integerPolynomial_eq_minpoly (g : ℤ[X]) (hg : g.Monic) (hi : Irreducible g)
    (x : K) (hx : aeval x g = 0) : g = minpoly ℤ x := by
  have hxInt : IsIntegral ℤ x := ⟨g, hg, hx⟩
  have hdvd := minpoly.isIntegrallyClosed_dvd hxInt hx
  exact Polynomial.eq_of_monic_of_associated hg (minpoly.monic hxInt)
    ((hi.dvd_iff.mp hdvd).resolve_left (minpoly.not_isUnit ℤ x))

/-- Every irreducible nonconstant integer polynomial admits the required
integral primitive-element model after integral normalization. The number
field is constructed as an `AdjoinRoot` over `ℚ`; the conductor exponent is
proved nonzero, not postulated. This handles nonmonic polynomials as well. -/
theorem exists_integral_model (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (θ : 𝓞 L),
      f.integralNormalization = minpoly ℤ θ ∧
      Algebra.adjoin ℚ ({(θ : L)} : Set L) = ⊤ ∧
      RingOfIntegers.exponent θ ≠ 0 := by
  let g := f.integralNormalization
  have hgm : g.Monic := Polynomial.monic_integralNormalization hf.ne_zero
  have hgi : Irreducible g := irreducible_integralNormalization hf hd
  have hgQ : Irreducible (g.map (algebraMap ℤ ℚ)) :=
    (hgm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hgi
  let : Fact (Irreducible (g.map (algebraMap ℤ ℚ))) := ⟨hgQ⟩
  let L := AdjoinRoot (g.map (algebraMap ℤ ℚ))
  let α : L := AdjoinRoot.root (g.map (algebraMap ℤ ℚ))
  have hα : aeval α g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ α g]
    change (aeval (AdjoinRoot.root (g.map (algebraMap ℤ ℚ)))) (g.map (algebraMap ℤ ℚ)) = 0
    exact AdjoinRoot.eval₂_root (g.map (algebraMap ℤ ℚ))
  let θ : 𝓞 L := ⟨α, ⟨g, hgm, hα⟩⟩
  have hgen : Algebra.adjoin ℚ ({(θ : L)} : Set L) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top
  refine ⟨L, inferInstance, inferInstance, θ, ?_, hgen,
    exponent_ne_zero_of_adjoin_eq_top L θ hgen⟩
  rw [← NumberField.RingOfIntegers.minpoly_coe θ]
  exact integerPolynomial_eq_minpoly L g hgm hgi α hα

/-- **Unconditional first-order bridge for every irreducible integer
polynomial of positive degree.** There is a number field and a nonzero bad
modulus such that the first Euler coefficients agree at all other primes,
and the canonical correction vanishes there. The bad modulus includes both
the leading coefficient and the order conductor exponent.

This theorem does not claim equality at prime powers or at the bad primes. -/
theorem exists_goodPrime_model (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (M : ℕ), 0 < M ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M →
        rootCoeff f p = idealNormCoeff L p ∧ rootCorrection L f p = 0 := by
  obtain ⟨L, hL, hNL, θ, hpoly, _, hθ⟩ := exists_integral_model f hf hd
  let M := f.leadingCoeff.natAbs * RingOfIntegers.exponent θ
  have hlc : 0 < f.leadingCoeff.natAbs := Nat.pos_of_ne_zero
    (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero))
  refine ⟨L, hL, hNL, M, Nat.mul_pos hlc (Nat.pos_of_ne_zero hθ), ?_⟩
  intro p hp hpM
  let : Fact p.Prime := ⟨hp⟩
  have hplead : ¬ (p : ℤ) ∣ f.leadingCoeff := by
    intro h
    exact hpM (dvd_mul_of_dvd_left (Int.natCast_dvd.mp h) _)
  have hpexp : ¬ p ∣ RingOfIntegers.exponent θ := by
    intro h
    exact hpM (dvd_mul_of_dvd_right h _)
  have heq : rootCoeff f p = idealNormCoeff L p := by
    rw [rootCoeff_apply, rootCount_integralNormalization_prime f hd p hplead, hpoly]
    exact rootCoeff_minpoly_prime L θ p hpexp
  refine ⟨heq, ?_⟩
  rw [rootCorrection_prime L f hp, heq, sub_self]

end Root975Mean
