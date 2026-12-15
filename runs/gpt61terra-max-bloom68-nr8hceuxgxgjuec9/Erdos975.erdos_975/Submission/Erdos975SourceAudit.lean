import Mathlib

/-!
# An audited Mathlib route toward the root-counting input for Erdős 975

This file is independent of `Submission.Spec` and imports no conjectural
assertions.  It checks the existing ideal-counting theorem and proves a
Tannery/Dirichlet-convolution transfer principle, a canonical factorization,
and a good-prime comparison for root coefficients.  These are ingredients
for a small-divisor mean, **not** a proof of the conjecture: one must still
prove convergence and positivity of the correction, and for degree at least
three control the middle range of polynomial divisors.
-/

open Filter Finset Topology Polynomial
open scoped nonZeroDivisors NumberField

namespace Erdos975SourceAudit

/-- Mathlib already proves the positive linear asymptotic for ideal counts.
This counts ideals, not roots of a polynomial congruence. -/
theorem positive_ideal_norm_count (K : Type*) [Field K] [NumberField K] :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x) atTop (𝓝 c) := by
  refine ⟨NumberField.dedekindZeta_residue K, NumberField.dedekindZeta_residue_pos K, ?_⟩
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

/-- A truncated convolution transfer, written with an already normalized
summatory function `G`.  In applications `b n = h n / n`, and `G x` is
`x⁻¹` times the summatory function of the coefficients being convolved. -/
noncomputable def transferSum (b : ℕ → ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, b n * G (x / n)

/-- Absolute summability permits transfer of a normalized summatory limit
through the truncated Dirichlet convolution. -/
theorem transferSum_tendsto (b : ℕ → ℝ) (G : ℝ → ℝ) (c M : ℝ)
    (hb0 : b 0 = 0) (hb : Summable (fun n ↦ ‖b n‖))
    (hG : Tendsto G atTop (𝓝 c)) (hM : 0 ≤ M)
    (hbound : ∀ t ≥ 1, ‖G t‖ ≤ M) :
    Tendsto (transferSum b G) atTop (𝓝 ((∑' n, b n) * c)) := by
  let F : ℝ → ℕ → ℝ := fun x n ↦
    if n ∈ Finset.Ioc 0 ⌊x⌋₊ then b n * G (x / n) else 0
  have hpoint : ∀ n : ℕ, Tendsto (fun x ↦ F x n) atTop (𝓝 (b n * c)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [F, hb0]
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmain : Tendsto (fun x : ℝ ↦ b n * G (x / n)) atTop (𝓝 (b n * c)) :=
        tendsto_const_nhds.mul (hG.comp (Filter.Tendsto.atTop_div_const hnpos tendsto_id))
      apply hmain.congr'
      filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
      have hmem : n ∈ Finset.Ioc 0 ⌊x⌋₊ := by
        refine Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, ?_⟩
        exact Nat.le_floor hx
      simp only [F, if_pos hmem]
  have hdom : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, ‖F x n‖ ≤ M * ‖b n‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx n
    dsimp [F]
    split_ifs with hn
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp
        (Finset.mem_Ioc.mp hn).2
      have hdiv : (1 : ℝ) ≤ x / (n : ℝ) := (le_div_iff₀ hn0).2 (by simpa using hnx)
      have hle : ‖b n‖ * ‖G (x / n)‖ ≤ M * ‖b n‖ := by
        calc
          ‖b n‖ * ‖G (x / n)‖ ≤ ‖b n‖ * M :=
            mul_le_mul_of_nonneg_left (hbound _ hdiv) (norm_nonneg _)
          _ = M * ‖b n‖ := mul_comm _ _
      simpa only [Real.norm_eq_abs, abs_mul] using hle
    · simpa only [abs_zero] using mul_nonneg hM (abs_nonneg (b n))
  have hconv := tendsto_tsum_of_dominated_convergence (hb.mul_left M) hpoint hdom
  have hsum (x : ℝ) : (∑' n, F x n) = transferSum b G x := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) (by
      intro n hn
      change (if n ∈ Finset.Ioc 0 ⌊x⌋₊ then b n * G (x / n) else 0) = 0
      rw [if_neg hn])]
    unfold transferSum
    apply Finset.sum_congr rfl
    intro n hn
    change (if n ∈ Finset.Ioc 0 ⌊x⌋₊ then b n * G (x / n) else 0) = _
    rw [if_pos hn]
  simp_rw [hsum] at hconv
  simpa only [tsum_mul_right] using hconv

/-- Number of nonzero integral ideals up to a real norm cutoff. -/
noncomputable def idealCount (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  (Nat.card {I : (Ideal (𝓞 K))⁰ //
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ)

theorem idealCount_nonneg (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    0 ≤ idealCount K x := Nat.cast_nonneg _

/-- Monotonicity needs finiteness of the ideal-norm fibers, already in Mathlib. -/
theorem idealCount_mono (K : Type*) [Field K] [NumberField K]
    {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) :
    idealCount K x ≤ idealCount K y := by
  classical
  have : Fintype {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} := by
    simp_rw [← Nat.le_floor_iff hy]
    exact @Fintype.ofFinite _ (Ideal.finite_setOfPred_absNorm_le₀ ⌊y⌋₊)
  unfold idealCount
  exact_mod_cast Nat.card_le_card_of_injective
    (fun I : {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ↦
      (⟨I.1, le_trans I.2 hxy⟩ : {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y}))
    (fun I J h ↦ by
      have hv : I.1 = J.1 := congrArg (fun z : {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} ↦ z.1) h
      exact Subtype.ext hv)

/-- The normalized ideal-count function has a positive finite limit. -/
theorem idealCount_ratio_tendsto (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ ↦ idealCount K x / x) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) :=
  NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

/-- An eventual limit and monotonicity imply a uniform bound for all cutoffs
at least one, supplying the domination needed for the convolution transfer. -/
theorem idealCount_ratio_bounded (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 1, ‖idealCount K t / t‖ ≤ M := by
  have hevent : ∀ᶠ t : ℝ in atTop,
      idealCount K t / t < NumberField.dedekindZeta_residue K + 1 :=
    (idealCount_ratio_tendsto K).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  let M := max (idealCount K (max T 1)) (NumberField.dedekindZeta_residue K + 1)
  refine ⟨M, le_trans (idealCount_nonneg K _) (le_max_left _ _), ?_⟩
  intro t ht
  have hnonneg : 0 ≤ idealCount K t / t :=
    div_nonneg (idealCount_nonneg K t) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  by_cases h : T ≤ t
  · exact le_trans (le_of_lt (hT t h)) (le_max_right _ _)
  · calc
      idealCount K t / t ≤ idealCount K t := div_le_self (idealCount_nonneg K t) ht
      _ ≤ idealCount K (max T 1) :=
        idealCount_mono K (by positivity) (le_trans (le_of_not_ge h) (le_max_left _ _))
      _ ≤ M := le_max_left _ _

/-- Any absolutely summable convolution weight transfers the Mathlib
ideal-count asymptotic.  Proving absolute summability and positivity for the
polynomial root-count correction remains a separate arithmetic problem. -/
theorem idealCount_transfer_tendsto (K : Type*) [Field K] [NumberField K]
    (b : ℕ → ℝ) (hb0 : b 0 = 0) (hb : Summable (fun n ↦ ‖b n‖)) :
    Tendsto (transferSum b (fun x ↦ idealCount K x / x)) atTop
      (𝓝 ((∑' n, b n) * NumberField.dedekindZeta_residue K)) := by
  obtain ⟨M, hM, hbound⟩ := idealCount_ratio_bounded K
  exact transferSum_tendsto b _ _ M hb0 hb (idealCount_ratio_tendsto K) hM hbound

/-- The previous result in the usual unnormalized Dirichlet-convolution
notation.  No sign condition on `h` is required. -/
theorem ideal_convolution_count_tendsto (K : Type*) [Field K] [NumberField K]
    (h : ℕ → ℝ) (habs : Summable (fun n ↦ ‖h n / (n : ℝ)‖)) :
    Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, h n * idealCount K (x / n)) / x) atTop
      (𝓝 ((∑' n, h n / (n : ℝ)) * NumberField.dedekindZeta_residue K)) := by
  have ht := idealCount_transfer_tendsto K (fun n ↦ h n / (n : ℝ)) (by simp) habs
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  unfold transferSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  have hx0 : x ≠ 0 := by linarith
  field_simp

/-- The norm coefficient with its zero term suppressed, as required by the
`ArithmeticFunction` API. -/
noncomputable def idealCoeff (K : Type*) [Field K] [NumberField K] : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ), by simp⟩

/-- There is just one ideal of norm one, so the ideal coefficient has a
Dirichlet inverse. -/
theorem idealCoeff_one (K : Type*) [Field K] [NumberField K] : idealCoeff K 1 = 1 := by
  simp [idealCoeff, Ideal.absNorm_eq_one_iff]

noncomputable def idealInverse (K : Type*) [Field K] [NumberField K] : ArithmeticFunction ℝ :=
  ArithmeticFunction.dirichletInverse (idealCoeff K) (by rw [idealCoeff_one]; exact invertibleOne)

theorem inverse_mul_idealCoeff (K : Type*) [Field K] [NumberField K] :
    idealInverse K * idealCoeff K = 1 := by
  exact ArithmeticFunction.dirichletInverse_mul_self (idealCoeff K) _

/-- Every arithmetic function has a canonical ideal-coefficient convolution
factorization.  Absolute summability and positivity of the correction are
separate questions. -/
theorem ideal_factor (K : Type*) [Field K] [NumberField K] (ρ : ArithmeticFunction ℝ) :
    ρ = (ρ * idealInverse K) * idealCoeff K := by
  rw [mul_assoc, inverse_mul_idealCoeff, mul_one]

noncomputable def idealCorrection (K : Type*) [Field K] [NumberField K]
    (ρ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := ρ * idealInverse K

theorem idealCorrection_one (K : Type*) [Field K] [NumberField K]
    (ρ : ArithmeticFunction ℝ) : idealCorrection K ρ 1 = ρ 1 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ ↦ a 1) (ideal_factor K ρ)
  simpa only [ArithmeticFunction.mul_apply_one, idealCoeff_one, mul_one, idealCorrection] using h.symm

theorem mul_apply_prime (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f p * g 1 + f 1 * g p := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    hp.sum_divisors]
  simp [Nat.div_self hp.pos]

/-- Agreement of first-order coefficients forces the canonical correction to
vanish at the prime.  It does not control its values at prime powers. -/
theorem idealCorrection_prime_eq_zero (K : Type*) [Field K] [NumberField K]
    (ρ : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (hρ1 : ρ 1 = 1) (hρp : ρ p = idealCoeff K p) : idealCorrection K ρ p = 0 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ ↦ a p) (ideal_factor K ρ)
  change ρ p = (idealCorrection K ρ * idealCoeff K) p at h
  rw [mul_apply_prime _ _ hp, idealCorrection_one, hρ1, idealCoeff_one] at h
  linarith

/-- Number of roots of an integral polynomial in `ZMod n`, with the zero
coefficient suppressed to meet the `ArithmeticFunction` convention. -/
noncomputable def polynomialRootCoeff (f : ℤ[X]) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else
    (Nat.card {r : ZMod n // (f.map (Int.castRingHom (ZMod n))).IsRoot r} : ℝ), by simp⟩

theorem polynomialRootCoeff_one (f : ℤ[X]) : polynomialRootCoeff f 1 = 1 := by
  have : Unique {r : ZMod 1 // (f.map (Int.castRingHom (ZMod 1))).IsRoot r} := {
    default := ⟨0, Subsingleton.elim _ _⟩
    uniq := fun r ↦ Subtype.ext (Subsingleton.elim _ _) }
  change (Nat.card {r : ZMod 1 // (f.map (Int.castRingHom (ZMod 1))).IsRoot r} : ℝ) = 1
  rw [Nat.card_unique]
  norm_num

/-- Evaluation of an integral polynomial commutes with any ring map. -/
lemma int_poly_eval_natural {R S : Type*} [Ring R] [Ring S]
    (f : ℤ[X]) (φ : R →+* S) (x : R) :
    φ ((f.map (Int.castRingHom R)).eval x) =
      (f.map (Int.castRingHom S)).eval (φ x) := by
  rw [← Polynomial.eval_map_apply]
  congr 1
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- CRT gives an actual bijection of roots, including multiple roots counted
only once. -/
noncomputable def rootsEquivProdOfCoprime (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    {x : ZMod (m * n) // (f.map (Int.castRingHom (ZMod (m * n)))).IsRoot x} ≃
      {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).IsRoot x} ×
      {y : ZMod n // (f.map (Int.castRingHom (ZMod n))).IsRoot y} := by
  let E := ZMod.chineseRemainder h
  have H (x : ZMod (m * n)) :
      (f.map (Int.castRingHom (ZMod (m * n)))).IsRoot x ↔
        (f.map (Int.castRingHom (ZMod m))).IsRoot (E x).1 ∧
        (f.map (Int.castRingHom (ZMod n))).IsRoot (E x).2 := by
    let φ := (RingHom.fst (ZMod m) (ZMod n)).comp E.toRingHom
    let ψ := (RingHom.snd (ZMod m) (ZMod n)).comp E.toRingHom
    have hφ := int_poly_eval_natural f φ x
    have hψ := int_poly_eval_natural f ψ x
    change (E ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).1 =
      (f.map (Int.castRingHom (ZMod m))).eval (E x).1 at hφ
    change (E ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).2 =
      (f.map (Int.castRingHom (ZMod n))).eval (E x).2 at hψ
    simp only [Polynomial.IsRoot]
    constructor
    · intro hx
      rw [hx, map_zero] at hφ hψ
      exact ⟨hφ.symm, hψ.symm⟩
    · rintro ⟨hm, hn⟩
      apply E.injective
      apply Prod.ext
      · simpa [hm] using hφ
      · simpa [hn] using hψ
  let ep : {z : ZMod m × ZMod n //
      (f.map (Int.castRingHom (ZMod m))).IsRoot z.1 ∧
      (f.map (Int.castRingHom (ZMod n))).IsRoot z.2} ≃
      {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).IsRoot x} ×
      {y : ZMod n // (f.map (Int.castRingHom (ZMod n))).IsRoot y} := {
    toFun := fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
    invFun := fun z ↦ ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
    left_inv := by intro z; cases z with | mk z hz => cases z; rfl
    right_inv := by intro z; cases z with | mk x y => cases x; cases y; rfl }
  exact (E.toEquiv.subtypeEquiv H).trans ep

theorem polynomialRootCoeff_multiplicative (f : ℤ[X]) :
    (polynomialRootCoeff f).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨polynomialRootCoeff_one f, ?_⟩
  intro m n hm hn h
  have hc := Nat.card_congr (rootsEquivProdOfCoprime f h)
  rw [Nat.card_prod] at hc
  have hc' := congrArg (fun k : ℕ ↦ (k : ℝ)) hc
  simpa [polynomialRootCoeff, hm, hn, mul_ne_zero hm hn] using hc'

/-- Regroup the ideal count by norm fibers. -/
theorem idealCount_nat_eq_sum (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    idealCount K (N : ℝ) = ∑ n ∈ Finset.Ioc 0 N, idealCoeff K n := by
  have hnat :
      Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} =
        ∑ n ∈ Finset.Ioc 0 N, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le N),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hreal := congrArg (fun n : ℕ ↦ (n : ℝ)) hnat
  simp only [Nat.cast_sum] at hreal
  rw [show idealCount K (N : ℝ) =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) by
        simp only [idealCount, Nat.cast_le], hreal]
  apply Finset.sum_congr rfl
  intro n hn
  simp [idealCoeff, (Finset.mem_Ioc.mp hn).1.ne']

/-- A nonnegative real norm cutoff can be replaced by its natural floor. -/
theorem idealCount_floor (K : Type*) [Field K] [NumberField K]
    (x : ℝ) (hx : 0 ≤ x) : idealCount K x = idealCount K (⌊x⌋₊ : ℝ) := by
  simp only [idealCount, Nat.cast_le, ← Nat.le_floor_iff hx]

/-- The normalized convolution sum of the ideal norm coefficients. -/
theorem idealCoeff_convolution_mean (K : Type*) [Field K] [NumberField K]
    (h : ArithmeticFunction ℝ) (habs : Summable (fun n ↦ ‖h n / (n : ℝ)‖)) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, (h * idealCoeff K) n) / (N : ℝ)) atTop
      (𝓝 ((∑' n, h n / (n : ℝ)) * NumberField.dedekindZeta_residue K)) := by
  have ht := (ideal_convolution_count_tendsto K h habs).comp tendsto_natCast_atTop_atTop
  apply ht.congr
  intro N
  simp only [Function.comp_apply, Nat.floor_natCast]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  rw [idealCount_floor K _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  simp only [Nat.floor_div_natCast, Nat.floor_natCast]
  exact idealCount_nat_eq_sum K (N / n)

/-- A polynomial-root mean follows from an ideal-coefficient convolution
only when its absolute summability, factorization, and positive mass have
actually been supplied. -/
theorem positive_mean_of_ideal_convolution (K : Type*) [Field K] [NumberField K]
    (ρ h : ArithmeticFunction ℝ) (hfactor : ρ = h * idealCoeff K)
    (habs : Summable (fun n ↦ ‖h n / (n : ℝ)‖))
    (hpos : 0 < ∑' n, h n / (n : ℝ)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, ρ n) / (N : ℝ)) atTop (𝓝 c) := by
  refine ⟨(∑' n, h n / (n : ℝ)) * NumberField.dedekindZeta_residue K,
    mul_pos hpos (NumberField.dedekindZeta_residue_pos K), ?_⟩
  rw [hfactor]
  exact idealCoeff_convolution_mean K h habs

/-- The factorization hypothesis can be discharged by the canonical
Dirichlet inverse.  The convergence and positivity of its correction remain
explicit analytic hypotheses. -/
theorem positive_mean_of_summable_idealCorrection
    (K : Type*) [Field K] [NumberField K] (ρ : ArithmeticFunction ℝ)
    (habs : Summable (fun n ↦ ‖idealCorrection K ρ n / (n : ℝ)‖))
    (hpos : 0 < ∑' n, idealCorrection K ρ n / (n : ℝ)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, ρ n) / (N : ℝ)) atTop (𝓝 c) := by
  apply positive_mean_of_ideal_convolution K ρ (idealCorrection K ρ)
  · exact ideal_factor K ρ
  · exact habs
  · exact hpos

/-- Over a field, roots of a nonzero polynomial correspond exactly to its
*distinct* monic degree-one irreducible factors. -/
noncomputable def rootEquivMonicLinearFactor {F : Type*} [Field F] [DecidableEq F]
    (f : F[X]) (hf : f ≠ 0) :
    {x : F // f.IsRoot x} ≃
      {q : F[X] // q ∈ UniqueFactorizationMonoid.normalizedFactors f ∧ q.natDegree = 1} := by
  classical
  refine {
    toFun := fun x ↦ ⟨X - C x.1, ?_, natDegree_X_sub_C x.1⟩
    invFun := fun q ↦ ⟨-q.1.coeff 0, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact (Polynomial.mem_normalizedFactors_iff hf).2
      ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.2 x.2⟩
  · have hq := (Polynomial.mem_normalizedFactors_iff hf).1 q.2.1
    have heq : q.1 = X - C (-q.1.coeff 0) := by
      simpa using hq.2.1.eq_X_add_C q.2.2
    exact dvd_iff_isRoot.1 (heq ▸ hq.2.2)
  · intro x
    apply Subtype.ext
    simp [coeff_sub]
  · intro q
    apply Subtype.ext
    have hq := (Polynomial.mem_normalizedFactors_iff hf).1 q.2.1
    simpa using (hq.2.1.eq_X_add_C q.2.2).symm

/-- Kummer--Dedekind and the linear-factor bijection identify roots modulo a
prime with degree-one prime ideals above it, whenever the prime avoids the
conductor exponent.  No squarefreeness assumption is needed for this
bijection of *distinct* factors. -/
noncomputable def rootsEquivDegreeOnePrimes (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    {r : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
        P.inertiaDeg ℤ = 1} := by
  classical
  let F : (ZMod p)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have hF : F ≠ 0 := Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  have hd (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
      (P : Ideal (𝓞 K)).inertiaDeg ℤ = (E P).1.natDegree := by
    have hd' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hp (E P).2
    change ((E.symm (E P) : Ideal (𝓞 K)).inertiaDeg ℤ) = (E P).1.natDegree at hd'
    rw [E.symm_apply_apply] at hd'
    exact hd'
  let E1 : {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
      (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1} ≃
      {q : RingOfIntegers.monicFactorsMod θ p // q.1.natDegree = 1} :=
    E.subtypeEquiv (fun P ↦ by rw [hd P])
  let ep : {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
      (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1} ≃
      {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
        P.inertiaDeg ℤ = 1} := {
    toFun := fun P ↦ ⟨P.1.1, P.1.2, P.2⟩
    invFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, P.2.2⟩
    left_inv := by intro P; rfl
    right_inv := by intro P; rfl }
  let eq : {q : RingOfIntegers.monicFactorsMod θ p // q.1.natDegree = 1} ≃
      {q : (ZMod p)[X] // q ∈ UniqueFactorizationMonoid.normalizedFactors F ∧
        q.natDegree = 1} := {
    toFun := fun q ↦ ⟨q.1.1, by
      simpa only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset, F] using q.1.2, q.2⟩
    invFun := fun q ↦ ⟨⟨q.1, by
      simpa only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset, F] using q.2.1⟩, q.2.2⟩
    left_inv := by intro q; rfl
    right_inv := by intro q; rfl }
  exact (rootEquivMonicLinearFactor F hF).trans (eq.symm.trans (E1.symm.trans ep))

/-- For a rational prime `p`, the degree-one prime ideals lying over `(p)`
are precisely the integral ideals of absolute norm `p`. -/
noncomputable def degreeOnePrimesEquivNormPrime (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    {P : Ideal (𝓞 K) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ∧
      P.inertiaDeg ℤ = 1} ≃
    {P : Ideal (𝓞 K) // Ideal.absNorm P = p} := by
  classical
  refine {
    toFun := fun P ↦ ⟨P.1, ?_⟩
    invFun := fun P ↦ ⟨P.1, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have : P.1.IsPrime := P.2.1.1
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.1.2
    have hn := Ideal.pow_inertiaDeg p P.1
    simpa [P.2.2] using hn.symm
  · have : P.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [P.2]
      exact (Nat.irreducible_iff_nat_prime p).mpr (Fact.out : p.Prime))
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := (Ideal.liesOver_iff _ _).mpr (by
      simpa [Ideal.under_def, P.2] using (Ideal.span_singleton_absNorm (I := P.1) (by
        simpa [P.2] using (Fact.out : p.Prime))))
    exact ⟨inferInstance, inferInstance⟩
  · have : P.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [P.2]
      exact (Nat.irreducible_iff_nat_prime p).mpr (Fact.out : p.Prime))
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := (Ideal.liesOver_iff _ _).mpr (by
      simpa [Ideal.under_def, P.2] using (Ideal.span_singleton_absNorm (I := P.1) (by
        simpa [P.2] using (Fact.out : p.Prime))))
    have hn := Ideal.pow_inertiaDeg p P.1
    rw [P.2] at hn
    have hn' : p ^ P.1.inertiaDeg ℤ = p ^ 1 := by simpa using hn
    exact (Nat.pow_right_inj (Fact.out : p.Prime).one_lt).mp hn'
  · intro P; rfl
  · intro P; rfl

/-- At every prime outside the conductor exponent, roots of the reduced
minimal polynomial correspond to integral ideals of norm `p`.  This is the
first-order local-factor agreement needed in the ideal-counting route; it does
not assert equality at powers of `p`. -/
noncomputable def rootsEquivNormPrime (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    {r : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = p} :=
  (rootsEquivDegreeOnePrimes K θ p hp).trans (degreeOnePrimesEquivNormPrime K p)

/-- The good-prime coefficient identity in the norm Dirichlet series. -/
theorem root_count_eq_idealCoeff_at_good_prime (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    (Nat.card {r : ZMod p //
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r} : ℝ) = idealCoeff K p := by
  have hc := Nat.card_congr (rootsEquivNormPrime K θ p hp)
  simpa [idealCoeff, (Fact.out : p.Prime).ne_zero] using congrArg (fun n : ℕ ↦ (n : ℝ)) hc

/-- The canonical correction for a minimal polynomial vanishes at every
prime outside the conductor exponent.  This proves only the degree-one local
agreement, not the absolute convergence of the full correction. -/
theorem polynomialRootCorrection_good_prime
    (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    idealCorrection K (polynomialRootCoeff (minpoly ℤ θ)) p = 0 := by
  apply idealCorrection_prime_eq_zero K _ (Fact.out : p.Prime)
  · exact polynomialRootCoeff_one _
  · simpa [polynomialRootCoeff, (Fact.out : p.Prime).ne_zero] using
      root_count_eq_idealCoeff_at_good_prime K θ p hp

/-- An invertible affine change of variable transports root sets. -/
noncomputable def rootEquivOfAffineRelation {F : Type*} [Field F]
    (f g : F[X]) (a b : F) (ha : a ≠ 0)
    (hroot : ∀ x, f.IsRoot x ↔ g.IsRoot (a * x + b)) :
    {x : F // f.IsRoot x} ≃ {y : F // g.IsRoot y} := by
  let E : F ≃ F := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  apply E.subtypeEquiv
  intro x
  exact hroot x

/-- A concrete algebraic criterion for the preceding affine root relation. -/
theorem root_relation_of_affine_comp {F : Type*} [Field F]
    (f g : F[X]) (a b u : F) (hu : u ≠ 0)
    (hpoly : g.comp (C a * X + C b) = C u * f) :
    ∀ x, f.IsRoot x ↔ g.IsRoot (a * x + b) := by
  intro x
  have h := congrArg (fun q : F[X] ↦ q.eval x) hpoly
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X] at h
  simp only [Polynomial.IsRoot, h, mul_eq_zero, hu, false_or]

/-- This formulation also applies to a polynomial which is not itself a
minimal polynomial, provided its reduction is affinely related to one.  It
makes the scaling needed for nonmonic polynomials an explicit hypothesis. -/
theorem polynomialRootCorrection_affine_good_prime
    (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) (f : ℤ[X]) (a b : ZMod p) (ha : a ≠ 0)
    (hroot : ∀ x : ZMod p,
      (f.map (Int.castRingHom (ZMod p))).IsRoot x ↔
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot (a * x + b)) :
    idealCorrection K (polynomialRootCoeff f) p = 0 := by
  apply idealCorrection_prime_eq_zero K _ (Fact.out : p.Prime)
  · exact polynomialRootCoeff_one _
  · have hcard := Nat.card_congr (rootEquivOfAffineRelation _ _ a b ha hroot)
    have hgood := root_count_eq_idealCoeff_at_good_prime K θ p hp
    simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk,
      if_neg (Fact.out : p.Prime).ne_zero]
    exact (congrArg (fun n : ℕ ↦ (n : ℝ)) hcard).trans hgood

/-- If the conductor exponent is nonzero, only finitely many prime-index
coefficients of the correction can be nonzero.  Bounds on prime powers are
still necessary to deduce absolute convergence. -/
theorem polynomialRootCorrection_finite_bad_primes (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : RingOfIntegers.exponent θ ≠ 0) :
    {p : ℕ | p.Prime ∧ idealCorrection K (polynomialRootCoeff (minpoly ℤ θ)) p ≠ 0}.Finite := by
  apply ((RingOfIntegers.exponent θ).divisors.finite_toSet).subset
  intro p hp
  rw [Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, hθ⟩
  by_contra h
  let : Fact p.Prime := ⟨hp.1⟩
  exact hp.2 (polynomialRootCorrection_good_prime K θ p h)

/-- The mod-2 reduction of the admissible Selmer cubic has no roots. -/
theorem selmer_mod_two_no_roots (x : ZMod 2) : x ^ 3 - x - 1 ≠ 0 := by
  fin_cases x <;> decide

theorem selmer_mod_two_degree :
    (Polynomial.X ^ 3 - Polynomial.X - 1 : (ZMod 2)[X]).natDegree = 3 := by
  have h1 : ((Polynomial.X : (ZMod 2)[X]) ^ 3 - Polynomial.X).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

theorem selmer_mod_two_irreducible :
    Irreducible (Polynomial.X ^ 3 - Polynomial.X - 1 : (ZMod 2)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [selmer_mod_two_degree]
  · intro x
    simpa [Polynomial.IsRoot] using selmer_mod_two_no_roots x

theorem selmer_mod_two_monic :
    (Polynomial.X ^ 3 - Polynomial.X - 1 : (ZMod 2)[X]).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, selmer_mod_two_degree]
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- A concrete test of Mathlib's Kummer--Dedekind equivalence: if the Selmer
cubic is the reduced minimal polynomial and the conductor hypothesis holds,
there is a prime above 2 of inertia degree 3, even though there are no roots
modulo 2.  Thus the ideal-norm coefficients cannot simply be identified with
polynomial root counts. -/
theorem selmer_mod_two_prime_over (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K)
    (hpoly : (minpoly ℤ θ).map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 3 - Polynomial.X - 1 : (ZMod 2)[X]))
    (hgood : ¬ 2 ∣ RingOfIntegers.exponent θ) :
    ∃ P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K), P.inertiaDeg ℤ = 3 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hfactor : (Polynomial.X ^ 3 - Polynomial.X - 1 : (ZMod 2)[X]) ∈
      RingOfIntegers.monicFactorsMod θ 2 := by
    change _ ∈ (UniqueFactorizationMonoid.normalizedFactors _).toFinset
    rw [hpoly, Multiset.mem_toFinset]
    exact (Polynomial.mem_normalizedFactors_iff selmer_mod_two_irreducible.ne_zero).2
      ⟨selmer_mod_two_irreducible, selmer_mod_two_monic, dvd_refl _⟩
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood).symm ⟨_, hfactor⟩
  refine ⟨P, P.property, ?_⟩
  have hdeg := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hgood hfactor
  simpa [P, selmer_mod_two_degree] using hdeg

#print axioms positive_ideal_norm_count
#print axioms transferSum_tendsto
#print axioms idealCoeff_convolution_mean
#print axioms positive_mean_of_summable_idealCorrection
#print axioms polynomialRootCoeff_multiplicative
#print axioms rootsEquivNormPrime
#print axioms root_count_eq_idealCoeff_at_good_prime
#print axioms polynomialRootCorrection_good_prime
#print axioms polynomialRootCorrection_affine_good_prime
#print axioms polynomialRootCorrection_finite_bad_primes
#print axioms selmer_mod_two_prime_over
#print axioms NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
#print axioms NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'

end Erdos975SourceAudit
