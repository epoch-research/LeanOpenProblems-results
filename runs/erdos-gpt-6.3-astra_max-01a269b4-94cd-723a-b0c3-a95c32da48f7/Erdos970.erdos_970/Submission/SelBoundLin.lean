import Submission.Mass
import Submission.SelCoeff

/-!
# Mean absolute size of the linear Selberg coefficients

After switching the order of summation, the cost of an index `r` is
`σ(r)/φ(r) = ∏_{p|r} (p+1)/(p-1)`.  We dominate it by a product of
`1 + 4/p` over the primes dividing `r`.  In the average each additional
factor costs at most `1 + 4/p²`: its nonconstant part is supported on
multiples of `p`, and removing that `p` does not affect the old factors.
-/

set_option autoImplicit false
noncomputable section
namespace E970.SelCoeff
open Real Finset ArithmeticFunction

/-- Expanding the linear weights and summing over divisors first. -/
theorem sum_abs_lin_eq_prod {S : Finset ℕ} (hS : Family S) :
    ∑ i ∈ S, |lin S i| = ∑ r ∈ S, ∏ p ∈ r.primeFactors, (1 + (p:ℝ))/(p-1) := by
  calc
    _ = ∑ i ∈ S, ∑ r ∈ S with i ∣ r, (i:ℝ) * (1 / r.totient) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [lin, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Int.cast_abs,
        abs_moebius_eq_one_of_squarefree (hS.sf i hi), Int.cast_one, one_mul,
        abs_of_nonneg (sum_nonneg (fun _ _ ↦ by positivity)), mul_sum]
    _ = ∑ r ∈ S, ∑ i ∈ r.divisors, (i:ℝ) * (1 / r.totient) := by
      apply sum_comm'
      intro i r
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, hr, hir⟩ ↦ ⟨⟨hir, (hS.sf r hr).ne_zero⟩, hr⟩,
        fun ⟨⟨hir, _⟩, hr⟩ ↦ ⟨hS.down hr hir, hr, hir⟩⟩
    _ = _ := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hsf := hS.sf r hr
      have hsum : (∑ i ∈ r.divisors, (i:ℝ)) = ∏ p ∈ r.primeFactors, (1 + (p:ℝ)) := by
        have h := isMultiplicative_id.prodPrimeFactors_one_add_of_squarefree hsf
        simp only [id_apply] at h
        rw [← Nat.cast_sum, h.symm, Nat.cast_prod]
        simp
      have htot : (r.totient:ℝ) = ∏ p ∈ r.primeFactors, ((p:ℝ) - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
          Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul, Nat.cast_prod]
        refine prod_congr rfl fun p hp ↦ ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
      rw [← sum_mul, ← mul_div_assoc, mul_one, hsum, htot, prod_div_distrib]

private def boost (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ n then 1 + (4:ℝ)/p else 1

private lemma boost_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ boost P n := by
  refine prod_nonneg fun p _ ↦ ?_
  split <;> positivity

private lemma prod_le_boost {D : ℝ} {n : ℕ} (hn : n ∈ seg D) :
    ∏ p ∈ n.primeFactors, (1 + (p:ℝ))/(p-1) ≤ boost (pr 0 D) n := by
  have hsub : n.primeFactors ⊆ pr 0 D := by
    intro p hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    have hle : (p:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (mem_seg.mp hn).1 hpn
    exact mem_pr.mpr ⟨hpp, by exact_mod_cast hpp.pos, hle.trans (mem_seg.mp hn).2⟩
  calc
    _ ≤ boost n.primeFactors n := by
      refine prod_le_prod ?_ ?_
      · intro p hp
        have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        positivity
      intro p hp
      have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : 0 < (p:ℝ) := by linarith
      have hp1 : 0 < (p:ℝ) - 1 := by linarith
      rw [if_pos (Nat.dvd_of_mem_primeFactors hp)]
      field_simp
      linarith
    _ = _ := by
      refine prod_subset hsub fun p hp hp' ↦ if_neg fun h ↦ hp' ?_
      exact Nat.mem_primeFactors.mpr ⟨(mem_pr.mp hp).1, h, (mem_seg.mp hn).1.ne'⟩

/-- The finite divisor expansion, one prime at a time. -/
private lemma sum_boost_insert {P : Finset ℕ} {p : ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (hp : p.Prime) (hpP : p ∉ P) (x : ℝ) :
    ∑ n ∈ seg x, boost (insert p P) n =
      (∑ n ∈ seg x, boost P n) + (4:ℝ)/p * ∑ n ∈ seg (x/p), boost P n := by
  have hi (n : ℕ) : boost (insert p P) n =
      boost P n + (4:ℝ)/p * (if p ∣ n then boost P n else 0) := by
    by_cases h : p ∣ n <;> simp [boost, prod_insert hpP, h, add_mul]
  have hm (n : ℕ) : boost P (p*n) = boost P n := by
    refine prod_congr rfl fun q hq ↦ ?_
    have hc := (Nat.coprime_primes (hP q hq) hp).mpr (fun e ↦ hpP (e ▸ hq))
    have hd : q ∣ p*n ↔ q ∣ n :=
      ⟨hc.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h p⟩
    simp only [hd]
  simp_rw [hi]
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, MassAux.sum_seg_dvd x hp.pos]
  simp_rw [hm]

private lemma sum_boost_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∀ x : ℝ, 0 ≤ x → ∑ n ∈ seg x, boost P n ≤ exp (∑ p ∈ P, 4/(p:ℝ)^2) * x := by
  induction P using Finset.induction_on with
  | empty =>
    intro x hx
    simpa [boost] using MassAux.card_seg_le hx
  | @insert p P hpP ih =>
    intro x hx
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    specialize ih hP'
    let E := exp (∑ q ∈ P, 4/(q:ℝ)^2)
    rw [sum_boost_insert hP' hp hpP, sum_insert hpP, exp_add, mul_assoc]
    calc
      _ ≤ E * x + (4:ℝ)/p * (E * (x/p)) := add_le_add (ih x hx)
          (mul_le_mul_of_nonneg_left (ih _ (by positivity)) (by positivity))
      _ = (4/(p:ℝ)^2 + 1) * (E * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (mul_nonneg (exp_nonneg _) hx)

/-- A linear bound in the level `D`; using only the pointwise bound by `mass S`
would lose a logarithm. It applies to any divisor ideal of squarefree indices. -/
theorem sum_abs_lin_le : ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∀ S : Finset ℕ,
    Family S → S ⊆ seg D → ∑ i ∈ S, |lin S i| ≤ C * D := by
  have hs : Summable (fun n : ℕ ↦ 4/(n:ℝ)^2) := by
    simpa only [← mul_div_assoc, mul_one] using
      (summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 4
  refine ⟨exp (∑' n : ℕ, 4/(n:ℝ)^2), exp_pos _, fun D hD S hS hsub ↦ ?_⟩
  rw [sum_abs_lin_eq_prod hS]
  calc
    _ ≤ ∑ n ∈ S, boost (pr 0 D) n := sum_le_sum fun _ hn ↦ prod_le_boost (hsub hn)
    _ ≤ ∑ n ∈ seg D, boost (pr 0 D) n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ boost_nonneg _ _)
    _ ≤ _ := (sum_boost_le _ (fun p hp ↦ (mem_pr.mp hp).1) _ hD).trans
      (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (hs.sum_le_tsum _ fun _ _ ↦ by positivity)) hD)

end E970.SelCoeff
