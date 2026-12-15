import Submission.SiegLandau

/-!
# Positive series used in Siegel's argument

For quadratic χ and ψ of possibly different levels, the product
`ζ L(χ) L(ψ) L(χψ)` has nonnegative Dirichlet coefficients. The last character
is taken modulo the product, so its values really are pointwise products, even
at integers not prime to one of the levels. At each prime we regroup the four
factors into two pairs with nonnegative local coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Siegel
open Complex Filter Topology Finset DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

variable {q r : ℕ}

/-- Pointwise product on integers, of level `q * r`. -/
def mix (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  changeLevel (q.dvd_mul_right r) χ * changeLevel (r.dvd_mul_left q) ψ

lemma mix_apply (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    mix χ ψ n = χ n * ψ n := by
  have he {m : ℕ} (ξ : DirichletCharacter ℂ m) : ξ n = 0 ↔ ¬ n.Coprime m := by
    simpa using ξ.apply_eq_zero_iff (n : ℤ) |>.trans (not_congr Nat.isCoprime_iff_coprime)
  by_cases hn : n.Coprime (q*r)
  · have hc := Nat.isCoprime_iff_coprime.mpr hn
    rw [mix, MulChar.mul_apply]
    exact congrArg₂ (· * ·) (by simpa using χ.changeLevel_eq_cast_of_dvd' (q.dvd_mul_right r) hc)
      (by simpa using ψ.changeLevel_eq_cast_of_dvd' (r.dvd_mul_left q) hc)
  · rw [(he _).mpr hn, eq_comm, mul_eq_zero, he, he, ← not_and_or, ← Nat.coprime_mul_iff_right]
    exact hn

lemma mix_sq {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) : mix χ ψ ^ 2 = 1 := by
  rw [mix, mul_pow, ← map_pow, ← map_pow, hχ, hψ, map_one, map_one, mul_one]

section coefficients

private abbrev A (χ : DirichletCharacter ℂ q) := toArithmeticFunction (fun n : ℕ ↦ χ n)

private lemma A_pow (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    A χ (p^j) = χ p ^ j := by
  rw [A, ← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow]

/-- If one character takes the value 1, locally we have `ζ L(ψ)`. -/
private lemma pair_one {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    {p : ℕ} (hp : p.Prime) (hx : χ p = 1) (hψ : ψ^2 = 1) (j : ℕ) :
    0 ≤ (A χ * A ψ) (p^j) := by
  suffices (A χ * A ψ) (p^j) = ψ.zetaMul (p^j) by rw [this]; exact zetaMul_nonneg hψ _
  rw [zetaMul, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun x h ↦ ?_
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors
    (Nat.fst_mem_divisors_of_mem_antidiagonal h))
  rw [hk, A_pow χ hp, hx, one_pow, natCoe_apply, zeta_apply_ne (pow_ne_zero _ hp.ne_zero),
    Nat.cast_one]

/-- If χ is zero then the mixed character is zero too. -/
private lemma pair_zero {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    {p : ℕ} (hp : p.Prime) (hx : χ p = 0) (hy : ψ p = 0) (j : ℕ) :
    0 ≤ (A χ * A ψ) (p^j) := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_nonneg fun x h ↦ ?_
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors
    (Nat.fst_mem_divisors_of_mem_antidiagonal h))
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors
    (Nat.snd_mem_divisors_of_mem_antidiagonal h))
  rw [hk, hl, A_pow χ hp, A_pow ψ hp, hx, hy]
  exact mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _)

private lemma local_nonneg {χ : DirichletCharacter ℂ q} (hχ : χ^2 = 1)
    {g : ArithmeticFunction ℂ} {p : ℕ} (hp : p.Prime)
    (hg : ∀ j : ℕ, 0 ≤ g (p^j)) (k : ℕ) : 0 ≤ (χ.zetaMul * g) (p^k) := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_nonneg fun x h ↦ mul_nonneg (zetaMul_nonneg hχ _) ?_
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors
    (Nat.snd_mem_divisors_of_mem_antidiagonal h))
  rw [hl]; exact hg _

private lemma four_prime {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ (χ.zetaMul * (A ψ * A (mix χ ψ))) (p^k) := by
  have swap : χ.zetaMul * (A ψ * A (mix χ ψ)) = ψ.zetaMul * (A χ * A (mix χ ψ)) := by
    unfold zetaMul A; ac_rfl
  have hm := mix_sq hχ hψ
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ p with hy | hy | hy
  · apply local_nonneg hχ hp _ k
    exact pair_zero hp hy (by rw [mix_apply, hy, mul_zero])
  · exact local_nonneg hχ hp (pair_one hp hy hm) k
  · rw [swap]
    apply local_nonneg hψ hp _ k
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with hx | hx | hx
    · exact pair_zero hp hx (by rw [mix_apply, hx, zero_mul])
    · exact pair_one hp hx hm
    · rw [mul_comm]
      exact pair_one hp (by rw [mix_apply, hx, hy]; ring) hχ

private lemma four_mult (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (χ.zetaMul * (A ψ * A (mix χ ψ))).IsMultiplicative :=
  χ.isMultiplicative_zetaMul.mul (ψ.isMultiplicative_toArithmeticFunction.mul
    (mix χ ψ).isMultiplicative_toArithmeticFunction)

private lemma four_nonneg {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) (n : ℕ) : 0 ≤ (χ.zetaMul * (A ψ * A (mix χ ψ))) n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(four_mult χ ψ).multiplicative_factorization _ hn] using!
      prod_nonneg fun p hp ↦ four_prime hχ hψ (Nat.prime_of_mem_primeFactors hp) _

end coefficients

/-- The entire function `(s-1) ζ(s)` with the continuous extension at 1. -/
def regZeta : ℂ → ℂ := Function.update (fun s ↦ (s-1)*riemannZeta s) 1 1

@[simp] lemma regZeta_one : regZeta 1 = 1 := Function.update_self ..

lemma diff_regZeta : Differentiable ℂ regZeta := by
  have hd {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ regZeta s := by
    refine ((differentiableAt_id.sub_const (1:ℂ)).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..
  intro s
  rcases ne_or_eq s 1 with hs|rfl
  · exact hd hs
  · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hd ht) (continuousAt_update_same.mpr
        riemannZeta_residue_one)).differentiableAt

variable [NeZero q] [NeZero r]

/-- `(s-1) ζ(s) L(s,χ)`. -/
def single (χ : DirichletCharacter ℂ q) (s : ℂ) := regZeta s * χ.LFunction s

/-- `(s-1) ζ(s) L(s,χ) L(s,ψ) L(s,χψ)`. -/
def double (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (s : ℂ) :=
  single χ s * (ψ.LFunction s * (mix χ ψ).LFunction s)

lemma diff_single {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : Differentiable ℂ (single χ) :=
  diff_regZeta.mul (differentiable_LFunction hχ)

lemma diff_double {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hm : mix χ ψ ≠ 1) : Differentiable ℂ (double χ ψ) :=
  (diff_single hχ).mul ((differentiable_LFunction hψ).mul (differentiable_LFunction hm))

omit [NeZero q] in
private lemma summable_A (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (A χ) s :=
  (LSeriesSummable_congr _ χ.apply_eq_toArithmeticFunction_apply).mp
    (χ.LSeriesSummable_of_one_lt_re hs)

private lemma series_A (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (A χ) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

private lemma series_single (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    single χ s = (s-1) * LSeries χ.zetaMul s := by
  have hn : s ≠ 1 := fun e ↦ by simp [e] at hs
  let Z : ArithmeticFunction ℂ := zeta
  have hz : LSeriesSummable Z s := by
    simpa only [Z, natCoe_apply] using! (LSeriesSummable_zeta_iff.mpr hs)
  have hz' : LSeries Z s = riemannZeta s := by
    simpa only [Z, natCoe_apply] using! LSeries_zeta_eq_riemannZeta hs
  change single χ s = (s-1) * LSeries ⇑(Z * A χ) s
  rw [single, regZeta, Function.update_of_ne hn, LSeries_mul' hz (summable_A χ hs),
    series_A χ hs, hz', mul_assoc]

lemma positive_single {χ : DirichletCharacter ℂ q} (hχ : χ^2 = 1) :
    PositiveSeries (single χ) := by
  refine ⟨χ.zetaMul, zetaMul_nonneg hχ, χ.isMultiplicative_zetaMul.map_one, ?_,
    fun _ hs ↦ series_single χ hs⟩
  rw [← EReal.coe_one]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun _ hy ↦ χ.LSeriesSummable_zetaMul hy)

lemma positive_double {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) : PositiveSeries (double χ ψ) := by
  refine ⟨⇑(χ.zetaMul * (A ψ * A (mix χ ψ))), four_nonneg hχ hψ,
    (four_mult χ ψ).map_one, ?_, ?_⟩
  · rw [← EReal.coe_one]
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    have hs : 1 < (y:ℂ).re := hy
    exact ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
      (ArithmeticFunction.LSeriesSummable_mul (summable_A ψ hs) (summable_A (mix χ ψ) hs))
  · intro s hs
    have h₁ := summable_A ψ hs
    have h₂ := summable_A (mix χ ψ) hs
    rw [double, series_single χ hs, LSeries_mul' (χ.LSeriesSummable_zetaMul hs)
      (ArithmeticFunction.LSeriesSummable_mul h₁ h₂), LSeries_mul' h₁ h₂,
      series_A ψ hs, series_A (mix χ ψ) hs, mul_assoc]

end E970.Siegel
