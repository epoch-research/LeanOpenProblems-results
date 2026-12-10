import FormalConjecturesUtil
import Submission.Proof.Level27

/-! # Nonnegative biquadratic convolution, including ramified primes

The two individual characters retain their ORIGINAL conductors, while the
product is the common-level Dirichlet character. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.CharFour14
open ArithmeticFunction Complex DirichletCharacter Finset
open scoped ComplexOrder

variable {m n : ℕ} (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m)

/-- Compatibility of the product of characters with evaluation on ALL input
integers. The non-unit case matters for zeta products at ramified primes. -/
theorem mul_apply_nat (a : ℕ) : (DirichletCharacter.mul χ ψ) a = χ a * ψ a := by
  by_cases h : Nat.Coprime a (n.lcm m)
  · have hc := Nat.isCoprime_iff_coprime.mpr h
    simpa only [DirichletCharacter.mul, MulChar.mul_apply, Int.cast_natCast] using
      congrArg₂ (· * ·) (χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_left n m) hc)
        (ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_right n m) hc)
  · have hz : (DirichletCharacter.mul χ ψ) a = 0 :=
      MulChar.apply_eq_zero_iff.mpr (fun hu => h ((ZMod.isUnit_iff_coprime ..).mp hu))
    rw [hz]
    by_cases hc : a.Coprime n
    · have hm : ¬ a.Coprime m := by
        intro h'; exact h ((hc.mul_right h').of_dvd_right (Nat.lcm_dvd_mul n m))
      rw [show ψ a = 0 from MulChar.apply_eq_zero_iff.mpr (fun hu => hm ((ZMod.isUnit_iff_coprime ..).mp hu)), mul_zero]
    · rw [show χ a = 0 from MulChar.apply_eq_zero_iff.mpr (fun hu => hc ((ZMod.isUnit_iff_coprime ..).mp hu)), zero_mul]

-- Only comparison of conductors, not analytic estimates, is necessary here.
theorem primitive_eq_of_product {n m : ℕ} [NeZero n] [NeZero m]
    (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hsq : ψ ^ 2 = 1)
    (he : DirichletCharacter.mul χ ψ = 1) : HEq χ ψ := by
  let _ : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let a := Nat.dvd_lcm_left n m
  let b := Nat.dvd_lcm_right n m
  have hsq' : (changeLevel b ψ)^2=1 := by rw [←map_pow, hsq, map_one]
  have hl : changeLevel a χ = changeLevel b ψ := by
    calc
      _ = changeLevel a χ * ((changeLevel b ψ)^2) := by rw [hsq',mul_one]
      _ = _ := by rw [pow_two, ←mul_assoc, (show changeLevel a χ * changeLevel b ψ = 1 from he), one_mul]
  have h := congrArg DirichletCharacter.conductor hl
  rw [conductor_changeLevel,conductor_changeLevel,hχ,hψ] at h
  subst m
  exact heq_of_eq (changeLevel_injective a hl)

noncomputable abbrev cf {s : ℕ} (χ : DirichletCharacter ℂ s) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun i : ℕ => χ i)

/-- The common-level product goes into the fourth factor only. -/
noncomputable def coeff : ArithmeticFunction ℂ := χ.zetaMul * (cf ψ * cf (χ.mul ψ))

private theorem twisted (a : ℕ) : (cf ψ * cf (χ.mul ψ)) a = ψ a * χ.zetaMul a := by
  rw [ArithmeticFunction.mul_apply, zetaMul, ArithmeticFunction.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have hh := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [cf, ← apply_eq_toArithmeticFunction_apply _ ha,
    ← apply_eq_toArithmeticFunction_apply _ hb, mul_apply_nat,
    natCoe_apply, zeta_apply_ne ha, Nat.cast_one, one_mul]
  simp only [toArithmeticFunction, coe_mk, hb, if_false]
  rw [←hh,Nat.cast_mul,map_mul]; ring

lemma coeff_comm : coeff χ ψ = coeff ψ χ := by
  unfold coeff zetaMul
  have he : cf (χ.mul ψ) = cf (ψ.mul χ) := by
    apply toArithmeticFunction_congr
    intro n _; simp only [mul_apply_nat,mul_comm]
  rw [he]; ring

lemma coeff_multiplicative : (coeff χ ψ).IsMultiplicative :=
  χ.isMultiplicative_zetaMul.mul ((isMultiplicative_toArithmeticFunction ψ).mul
    (isMultiplicative_toArithmeticFunction (χ.mul ψ)))

private lemma pp_aux (hχ : χ^2=1) {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hs : (0 ≤ ψ p) ∨ (χ p = -1 ∧ ψ p = -1)) : 0 ≤ coeff χ ψ (p^k) := by
  rw [coeff,ArithmeticFunction.mul_apply]
  apply Finset.sum_nonneg; intro x hx
  rw [twisted]
  apply mul_nonneg (zetaMul_nonneg hχ _)
  obtain ⟨i, _, he⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_left_dvd ((Nat.mem_divisorsAntidiagonal.mp hx).1.dvd))
  rw [show x.2=p^i from he,Nat.cast_pow,map_pow]
  rcases hs with h | ⟨ha,hb⟩
  · exact mul_nonneg (pow_nonneg h i) (zetaMul_nonneg hχ _)
  · have zz : χ.zetaMul (p^i) = if _root_.Even (i+1) then 0 else 1 := by
      simp only [zetaMul, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      simp only [← apply_eq_toArithmeticFunction_apply χ (pow_ne_zero _ hp.ne_zero),
        Nat.cast_pow,map_pow,ha,neg_one_geom_sum]
    rw [hb,zz]; simp only [Nat.even_add_one]
    by_cases h : _root_.Even i
    · simp [h,h.neg_one_pow]
    · simp [h]

/-- All coefficients of ζ(s)L(s,χ₁)L(s,χ₂)L(s,χ₁χ₂) are nonnegative,
including at primes that divide just one of the conductors. -/
theorem coeff_nonneg (hc : χ^2=1) (hs : ψ^2=1) (d : ℕ) : 0 ≤ coeff χ ψ d := by
  by_cases hz : d=0
  · simp [hz]
  have hf := (coeff_multiplicative χ ψ).multiplicative_factorization _ hz
  change 0 ≤ (coeff χ ψ) d
  calc
    0 ≤ _ := ?_
    _ = _ := hf.symm
  apply Finset.prod_nonneg
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hs) p with h0|h1|hn
  · exact pp_aux χ ψ hc h _ (.inl (by rw [h0]))
  · exact pp_aux χ ψ hc h _ (.inl (by rw [h1]; exact zero_le_one))
  · rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hc) p with h0|h1|hn'
    · rw [coeff_comm]; exact pp_aux ψ χ hs h _ (.inl (by rw [h0]))
    · rw [coeff_comm]; exact pp_aux ψ χ hs h _ (.inl (by rw [h1]; exact zero_le_one))
    · exact pp_aux χ ψ hc h _ (.inr ⟨hn',hn⟩)

/-- Hence the truncation always has the full constant positive term. -/
theorem coeff_one : coeff χ ψ 1 = 1 := (coeff_multiplicative χ ψ).map_one

/-- Orthogonality at the period required by the fourfold hyperbola sum. -/
theorem product_sum_zero [NeZero n] [NeZero m] [NeZero (n.lcm m)]
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hq : ψ^2=1) (hd : ¬ HEq χ ψ) :
    ∑ a : ZMod (n.lcm m), (χ.mul ψ) a = 0 :=
  MulChar.sum_eq_zero_of_ne_one (fun h => hd (primitive_eq_of_product χ ψ hχ hψ hq h))

private lemma cf_sum {s : ℂ} (hs : 1 < s.re) {N : ℕ} (c : DirichletCharacter ℂ N) :
    LSeriesSummable (cf c) s :=
  (LSeriesSummable_congr _ (fun h => c.apply_eq_toArithmeticFunction_apply h)).mp
    (c.LSeriesSummable_of_one_lt_re hs)

private lemma cf_series {s : ℂ} (hs : 1 < s.re) {N : ℕ} [NeZero N] (c : DirichletCharacter ℂ N) :
    LSeries (cf c) s = c.LFunction s :=
  (LSeries_congr (fun h => (c.apply_eq_toArithmeticFunction_apply h).symm) s).trans
    (c.LFunction_eq_LSeries hs).symm

/-- The absolute convergence needed to identify analytic continuations. -/
theorem four_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coeff χ ψ) s := by
  apply ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
  exact ArithmeticFunction.LSeriesSummable_mul (cf_sum hs ψ) (cf_sum hs (χ.mul ψ))

/-- This is the analytic product whose continuation is used on the real axis. -/
theorem four_series [NeZero n] [NeZero m] [NeZero (n.lcm m)] {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff χ ψ) s = riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ.mul ψ).LFunction s := by
  have hs₀ : LSeriesSummable (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  unfold coeff
  rw [ArithmeticFunction.LSeries_mul' (χ.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul (cf_sum hs ψ) (cf_sum hs (χ.mul ψ))),
    ArithmeticFunction.LSeries_mul' (cf_sum hs ψ) (cf_sum hs (χ.mul ψ))]
  unfold DirichletCharacter.zetaMul
  rw [ArithmeticFunction.LSeries_mul' hs₀ (cf_sum hs χ)]
  simp only [natCoe_apply]
  rw [LSeries_zeta_eq_riemannZeta hs, cf_series hs ψ, cf_series hs (χ.mul ψ), cf_series hs χ]
  ring

end Erdos970.CharFour14
