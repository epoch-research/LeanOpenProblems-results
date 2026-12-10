import FormalConjecturesUtil

/-! # From a uniform polynomial bound to the limiting statement -/

namespace E126

open Filter Asymptotics Finset

/-- The primes occurring in ordered sums of distinct elements. -/
def pairPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors

/-- A prime divisor of an individual pair sum divides the nonzero product. -/
private lemma pairPrimes_cover {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (h : a ≠ b) :
    (a+b).primeFactors ⊆ pairPrimes A := by
  intro p hp
  refine Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, ?_, ?_⟩
  · exact (Nat.mem_primeFactors.mp hp).2.1.trans
      (Finset.dvd_prod_of_mem (fun ⟨x,y⟩ ↦ x+y) ((Finset.mem_offDiag.mpr ⟨ha,hb,h⟩) : (a,b) ∈ A.offDiag))
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hab
    have h' := (Finset.mem_offDiag.mp hab).2.2
    simp only at h' ⊢
    omega

private lemma grows_of_poly {f : ℕ → ℕ} (C : ℕ) (hn : ∀ n, n ≤ C*(f n+1)^5+1) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hlog : (fun x : ℝ => (Real.log x)^5) =o[atTop] fun x => x := by
    simpa using isLittleO_log_rpow_rpow_atTop (5 : ℝ) (show 0 < (1:ℝ) by norm_num)
  refine tendsto_atTop.mpr ?_
  intro l
  obtain ⟨m,hm⟩ := exists_nat_gt l
  have hB := ((isLittleO_iff_nat_mul_le.mp hlog) ((C+2)*(m+1)^5))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hB,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hB hL
  change 1 ≤ Real.log n at hL
  have hL' : 0 ≤ Real.log n := le_trans zero_le_one hL
  simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg (pow_nonneg hL' 5)] at hB
  apply le_trans hm.le
  change (m : ℝ) ≤ (f n : ℝ) / Real.log n
  rw [le_div_iff₀ (by linarith : 0 < Real.log n)]
  by_contra! hex
  have h1 : (f n : ℝ)+1 ≤ ((m : ℝ)+1)*Real.log n := by linarith
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 5) (Nat.cast_nonneg (α:=ℝ) C)
  have h3 : (n : ℝ) ≤ (C : ℝ)*((f n : ℝ)+1)^5+1 := by exact_mod_cast hn n
  have h4 : 1 ≤ ((m : ℝ)+1)*Real.log n := by
    calc
      _ ≤ Real.log n := hL
      _ ≤ _ := le_mul_of_one_le_left hL' (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have h5 := pow_le_pow_left₀ (zero_le_one' ℝ) h4 5
  rw [mul_assoc, ← mul_pow] at hB
  linarith

/-- The universal integer lower bound is attained by the given greatest element;
removing zero from a minimizing example loses at most one element. -/
theorem limit_of_bound {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest { m | ∀ A : Finset ℕ, A.card = n → m ≤ (pairPrimes A).card } (f n))
    (H : ∃ C : ℕ, 0 < C ∧ ∀ A S : Finset ℕ, (∀ a ∈ A, 0 < a) →
      (∀ p ∈ S, p.Prime) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) →
      A.card ≤ C*(S.card+1)^5) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  obtain ⟨C, _, hC⟩ := H
  apply grows_of_poly C
  intro n
  have hex : ∃ A : Finset ℕ, A.card = n ∧ (pairPrimes A).card ≤ f n := by
    by_contra! h
    have bad : f n+1 ≤ f n := (hf n).2 (show ∀ A : Finset ℕ, A.card = n → _ from
      fun A ha ↦ h A ha)
    omega
  obtain ⟨A,ha,hf'⟩ := hex
  have hA := hC (A.erase 0) (pairPrimes A) (fun a h ↦ by have := (mem_erase.mp h).1; omega)
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) (fun _ hx _ hy h ↦
      pairPrimes_cover (mem_of_mem_erase hx) (mem_of_mem_erase hy) h)
  have hdrop := Finset.pred_card_le_card_erase (s:=A) (a:=0)
  have hmono : C*((pairPrimes A).card+1)^5 ≤ C*(f n+1)^5 := by gcongr
  omega

end E126
