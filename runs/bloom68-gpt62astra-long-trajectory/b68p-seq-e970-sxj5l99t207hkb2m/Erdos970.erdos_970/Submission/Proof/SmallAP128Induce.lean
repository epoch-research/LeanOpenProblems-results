import Submission.Proof.SmallAP128Projection

/-! A mixed product of characters at two levels; at ramified primes only
one member of the pair need vanish. Treat the common-source case separately. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter
open scoped Classical
noncomputable section

def mixed {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) := changeLevel (dvd_mul_right q r) χ * changeLevel (dvd_mul_left r q) ψ

theorem mixed_apply {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (i : ℕ) : mixed χ ψ i=χ i*ψ i := by
  by_cases un : i.Coprime (q*r)
  · let unit := ZMod.unitOfCoprime i un
    have atq := changeLevel_eq_cast_of_dvd χ (dvd_mul_right q r) unit; have atr := changeLevel_eq_cast_of_dvd ψ (dvd_mul_left r q) unit
    simpa [mixed,unit,ZMod.cast_natCast] using congrArg₂ (·*·) atq atr
  · have non := (ZMod.isUnit_iff_coprime i (q*r)).not.mpr un
    rw [MulChar.map_nonunit _ non]; rcases not_and_or.mp (Nat.coprime_mul_iff_right.not.mp un) with l|l
    · simp [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime i q).not.mpr l)]
    · simp [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime i r).not.mpr l)]

private theorem equal_lifts {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (pp : ψ^2=1) (same : mixed χ ψ=1) :
    changeLevel (dvd_mul_right q r) χ=changeLevel (dvd_mul_left r q) ψ := by
  let a := changeLevel (dvd_mul_right q r) χ; let b := changeLevel (dvd_mul_left r q) ψ
  have bb : b*b=1 := by dsimp [b]; rw [←map_mul,←sq,pp,map_one]
  calc a = a*(b*b) := by rw [bb,mul_one]
       _ = b := by rw [←mul_assoc,show a*b=1 from same,one_mul]

/-- Exact comparison in the exceptional common-source case; no equality of
imprimitive L-values is assumed. -/
theorem common_source_euler {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hc : χ≠1) (hp : ψ≠1) (pp : ψ^2=1) (same : mixed χ ψ=1) :
    χ.LFunction 1*(∏ p ∈ (q*r).primeFactors, (1-χ (p:ℕ)*(p:ℂ)⁻¹)) = ψ.LFunction 1*(∏ p ∈ (q*r).primeFactors, (1-ψ (p:ℕ)*(p:ℂ)⁻¹)) := by
  have e := congrArg (fun c : DirichletCharacter ℂ (q*r) => c.LFunction 1) (equal_lifts χ ψ pp same)
  simpa only [LFunction_changeLevel _ _ (.inl hc),LFunction_changeLevel _ _ (.inl hp),Complex.cpow_neg,Complex.cpow_one] using e

/-- Reintroducing Euler factors in the reverse direction costs a polylogarithm,
including repeated primes and arbitrary imprimitive characters. -/
theorem euler_reverse_cost {q m : ℕ} [NeZero q] [NeZero m] (χ : DirichletCharacter ℂ q) :
    1  ≤  ‖∏ p∈m.primeFactors, (1-χ (p:ℕ)*(p:ℂ)⁻¹)‖*(1+log m)^2 := by
  have loc (p : ℕ) (hp : p∈m.primeFactors) : 1  ≤  ‖1-χ (p:ℕ)*(p:ℂ)⁻¹‖*(1+(p:ℝ)⁻¹)^2 := by
    let z := χ (p:ℕ)*(p:ℂ)⁻¹; let u := (p:ℝ)⁻¹
    have pr := Nat.prime_of_mem_primeFactors hp; have ir := Nat.one_lt_cast (α:=ℝ).mpr pr.one_lt
    have un : 0 ≤ u := by dsimp [u]; positivity
    have ul : u ≤ 1/2 := by dsimp [u]; rw [←one_div]; gcongr; exact_mod_cast pr.two_le
    have t := norm_le_norm_sub_add (1:ℂ) z; rw [norm_one] at t
    have uz : ‖z‖ ≤ u := by dsimp [z,u]; rw [norm_mul,norm_inv,Complex.norm_natCast]; exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    have a : 1-u ≤ ‖1-z‖ := by linarith only [t,uz]
    apply le_trans _ (mul_le_mul_of_nonneg_right a (sq_nonneg _)); nlinarith only [un,ul,mul_nonneg (show 0 ≤ u*(1-u-u^2) by apply mul_nonneg un; nlinarith only [mul_le_mul ul ul un (by norm_num : (0:ℝ) ≤ 1/2),ul]) zero_le_one]
  have h := Finset.one_le_prod loc; rw [Finset.prod_mul_distrib,Finset.prod_pow,←norm_prod] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) (euler_lift_cost m) 2) (norm_nonneg _))

theorem common_source_log {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hc : χ≠1) (hp : ψ≠1) (pp : ψ^2=1) (same : mixed χ ψ=1) :
    ‖χ.LFunction 1‖  ≤  ‖ψ.LFunction 1‖*(1+log (q*r:ℕ))^3 := by
  let m := q*r; let K := 1+log (m:ℝ)
  let F (n : ℕ) (c : DirichletCharacter ℂ n) := ∏ p∈m.primeFactors, (1-c (p:ℕ)*(p:ℂ)⁻¹)
  have lo : 1 ≤ ‖F q χ‖*K^2 := euler_reverse_cost χ
  have eqn := congrArg norm (common_source_euler χ ψ hc hp pp same); simp only [norm_mul] at eqn
  change ‖χ.LFunction 1‖*‖F q χ‖=‖ψ.LFunction 1‖*‖F r ψ‖ at eqn
  have hi : ‖F r ψ‖ ≤ K := by
    dsimp only [F]; rw [norm_prod]; apply le_trans _ (euler_lift_cost m); apply prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => (norm_sub_le ..).trans ?_)
    rw [norm_one,norm_mul,norm_inv,Complex.norm_natCast]; gcongr; exact mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)
  calc _  ≤  ‖χ.LFunction 1‖*(‖F q χ‖*K^2) := le_mul_of_one_le_right (norm_nonneg _) lo
       _ = ‖ψ.LFunction 1‖*(‖F r ψ‖*K^2) := by rw [←mul_assoc,eqn,mul_assoc]
       _  ≤  ‖ψ.LFunction 1‖*(K*K^2) := by gcongr
       _ = _ := by dsimp [K,m]; ring

end
end Erdos970.Research.SmallAP128
