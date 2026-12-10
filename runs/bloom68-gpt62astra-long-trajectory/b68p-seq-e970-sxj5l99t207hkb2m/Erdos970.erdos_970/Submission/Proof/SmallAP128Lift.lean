import Submission.Proof.SmallAP128Exceptional

/-! Uniqueness of a small L-value across all moduli through a common cutoff.
The two levels are compared at their product, never their full primorial. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter
open scoped Classical
noncomputable section

/-- Cost of reinstating the Euler factors at `s=1`. Squarefree products inject into `[1,N]`. -/
theorem euler_lift_cost (N : ℕ) [NeZero N] :
    ∏ p ∈ N.primeFactors, (1+(p:ℝ)⁻¹) ≤ 1+log N := by
  let F (s : Finset ℕ) := ∏ p∈s,p
  let S := N.primeFactors.powerset
  have primes (s : Finset ℕ) (hs : s∈S) (p : ℕ) (hp : p∈s) : p.Prime := Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp)
  have inj : Set.InjOn F S := fun s hs t ht eqn => calc
    s = (F s).primeFactors := (Nat.primeFactors_prod (primes s hs)).symm
    _ = t := eqn ▸ Nat.primeFactors_prod (primes t ht)
  have sub : S.image F ⊆ Ioc 0 N := by
    intro n hn; obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨prod_pos (fun p hp => (primes s hs p hp).pos), Nat.le_of_dvd (NeZero.pos N) ((prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd N))⟩
  calc _ = ∑ s∈S,(F s:ℝ)⁻¹ := by simp only [prod_one_add,S,F,Nat.cast_prod,prod_inv_distrib]
       _ = ∑ n∈S.image F,(n:ℝ)⁻¹ := (sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) inj).symm
       _ ≤ ∑ n∈Ioc 0 N,(n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
       _ ≤ _ := by simpa [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc] using harmonic_le_one_add_log N

/-- No primitive hypothesis; includes repeated prime factors in either level. -/
theorem L_lift_bound {q m : ℕ} [NeZero q] [NeZero m] (dv : q∣m) (χ : DirichletCharacter ℂ q) (nt : χ≠1) :
    ‖(changeLevel dv χ).LFunction 1‖ ≤ ‖χ.LFunction 1‖*(1+log m) := by
  rw [LFunction_changeLevel dv χ (.inl nt),norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (euler_lift_cost m); apply prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => ?_)
  calc _ ≤ ‖(1:ℂ)‖+‖χ p*(p:ℂ)^(-(1:ℂ))‖ := norm_sub_le ..
       _ ≤ _ := by simp only [Complex.cpow_neg, Complex.cpow_one,norm_one,norm_mul,norm_inv,Complex.norm_natCast]; gcongr; exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

def windowScale (Q : ℕ) : ℝ := 1000+2*log Q

def smallAt (Q : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  χ≠1 ∧ ‖χ.LFunction 1‖ < 1/(2*(windowScale Q)^23)

private theorem lift_exception {q r Q : ℕ} [NeZero q] [NeZero r] (uq : q≤Q) (ur : r≤Q)
    (χ : DirichletCharacter ℂ q) (hc : smallAt Q χ) {m : ℕ} [NeZero m] (dv : q∣m) (sz : m≤q*r) : changeLevel dv χ ∈ exceptional := by
  have Apos : 0<windowScale Q := by dsimp [windowScale]; positivity
  have lm := log_le_log (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_le.mpr sz)
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q)) (Nat.cast_ne_zero.mpr (NeZero.ne r))] at lm
  have a : 1000+log m ≤ windowScale Q := by dsimp [windowScale]; linarith only [lm,log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_le.mpr uq),log_le_log (Nat.cast_pos.mpr (NeZero.pos r)) (Nat.cast_le.mpr ur)]
  refine mem_filter.mpr ⟨mem_univ _, (changeLevel_eq_one_iff dv).not.mpr hc.1, (L_lift_bound dv χ hc.1).trans_lt ?_⟩
  have cost : ‖χ.LFunction 1‖*(1+log m) < (1/(2*windowScale Q^23))*windowScale Q := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hc.2 (by linarith only [a]) (norm_nonneg _) Apos
  apply cost.trans_le
  rw [show (1/(2*windowScale Q^23))*windowScale Q=1/(2*windowScale Q^22) by field_simp]
  gcongr

/-- All exceptional characters at *all levels up to Q* agree at a common multiple,
with a threshold polynomial in log Q. In particular they share a primitive source. -/
theorem window_unique {q r Q : ℕ} [NeZero q] [NeZero r] (uq : q≤Q) (ur : r≤Q)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hc : smallAt Q χ) (hd : smallAt Q ψ) :
    changeLevel (dvd_mul_right q r) χ = changeLevel (dvd_mul_left r q) ψ := by
  have c := lift_exception uq ur χ hc (dvd_mul_right q r) le_rfl
  have d := lift_exception ur uq ψ hd (dvd_mul_left r q) (mul_comm q r).le
  exact exceptional_unique c d

theorem window_primitive {q r Q : ℕ} [NeZero q] [NeZero r] (uq : q≤Q) (ur : r≤Q)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hc : smallAt Q χ) (hd : smallAt Q ψ) :
    χ.conductor=ψ.conductor ∧ ∀ k : ℤ, χ.primitiveCharacter k=ψ.primitiveCharacter k := by
  have e := window_unique uq ur χ ψ hc hd
  constructor
  · simpa only [conductor_changeLevel] using congrArg DirichletCharacter.conductor e
  · intro k; simpa only [primitiveCharacter_changeLevel_apply] using congrArg (fun c : DirichletCharacter ℂ (q*r) => c.primitiveCharacter k) e

end
end Erdos970.Research.SmallAP128
