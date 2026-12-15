import Submission.SiegPos

/-!
# Removing Euler factors in the exceptional class

If `χψ` is principal then the two real characters become equal at the joint
level. We compare the two `L(1)` values directly, charging a factor at most 4
for each prime of that level. The total cost is subpower.
-/
set_option autoImplicit false
noncomputable section
namespace E970.Siegel
open Finset Filter Complex DirichletCharacter

lemma prime_factor_loss {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → (4:ℝ)^n.primeFactors.card ≤ K * (n:ℝ)^a := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4))
  refine ⟨4^m, one_le_pow₀ (by norm_num), fun n hn ↦ ?_⟩
  calc
    _ = ∏ _p ∈ n.primeFactors, (4:ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, (if p < m then 4 else 1) * (p:ℝ)^a := by
      refine prod_le_prod (by intros; norm_num) fun p hp ↦ ?_
      split
      · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow
          (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos) ha.le)
      · rw [one_mul]; exact hm p (by omega)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter (fun p ↦ p < m) (fun _ ↦ (4:ℝ)), prod_const,
        Real.finsetProd_rpow _ (fun p : ℕ ↦ (p:ℝ)) (by intros; positivity), ← Nat.cast_prod]
      have hcard : (n.primeFactors.filter (· < m)).card ≤ m := by
        simpa using card_le_card (show n.primeFactors.filter (· < m) ⊆ range m from
          fun _ h ↦ mem_range.mpr (mem_filter.mp h).2)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard)
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr
          (Nat.le_of_dvd hn n.prod_primeFactors_dvd)) ha.le) (by positivity) (by positivity)

variable {q r : ℕ}

private def fac (χ : DirichletCharacter ℂ q) (p : ℕ) : ℝ := ‖1 - χ p * (p:ℂ) ^ (-1:ℂ)‖

private lemma fac_bounds (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) :
    1/2 ≤ fac χ p ∧ fac χ p ≤ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : ‖χ p * (p:ℂ)^(-1:ℂ)‖ ≤ 1/2 := by
    rw [cpow_neg_one, norm_mul, norm_inv, norm_natCast, ← div_eq_mul_inv]
    gcongr; exact norm_le_one χ _
  unfold fac
  constructor
  · refine le_trans ?_ (norm_sub_norm_le _ _); rw [norm_one]; linarith
  · refine le_trans (norm_sub_le _ _) ?_; rw [norm_one]; linarith

private lemma factors_cmp (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    ∏ p ∈ n.primeFactors, fac ψ p ≤ (4:ℝ)^n.primeFactors.card * ∏ p ∈ n.primeFactors, fac χ p := by
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_le_prod (fun p _ ↦ norm_nonneg _)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  change fac ψ p ≤ 4 * fac χ p
  linarith [(fac_bounds χ h).1, (fac_bounds ψ h).2]

variable [NeZero q] [NeZero r]

/-- The degenerate case for the four-factor argument. We can pay for all missing
Euler factors without assuming either original character primitive. -/
lemma induced_cmp {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) (hχ₂ : χ^2 = 1) (hψ : ψ ≠ 1) (hm : mix χ ψ = 1) :
    ‖χ.LFunction 1‖ ≤ ‖ψ.LFunction 1‖ * (4:ℝ)^(q*r).primeFactors.card := by
  have eq : changeLevel (q.dvd_mul_right r) χ = changeLevel (r.dvd_mul_left q) ψ := by
    apply mul_left_cancel (a := changeLevel (q.dvd_mul_right r) χ)
    rw [← sq, ← map_pow, hχ₂, map_one]
    exact hm.symm
  have en := congrArg (fun ξ : DirichletCharacter ℂ (q*r) ↦ ‖ξ.LFunction 1‖) eq
  rw [LFunction_changeLevel _ _ (.inl hχ), LFunction_changeLevel _ _ (.inl hψ),
    norm_mul, norm_mul, norm_prod, norm_prod] at en
  have hpos : 0 < ∏ p ∈ (q*r).primeFactors, fac χ p :=
    prod_pos fun p hp ↦ lt_of_lt_of_le (by norm_num)
      (fac_bounds χ (Nat.prime_of_mem_primeFactors hp)).1
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [mul_assoc (‖ψ.LFunction 1‖)]
  exact en.le.trans (mul_le_mul_of_nonneg_left (factors_cmp χ ψ _) (norm_nonneg _))

end E970.Siegel
