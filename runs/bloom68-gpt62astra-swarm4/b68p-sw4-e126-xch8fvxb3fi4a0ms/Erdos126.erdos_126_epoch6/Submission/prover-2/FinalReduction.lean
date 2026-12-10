import FormalConjecturesUtil

/-! Reduction from the polynomial bound to the stated asymptotic. -/

open Finset Filter
namespace E126Final

noncomputable section

private theorem limit_of_poly (f : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ C * (f n : ℝ) ^ 3) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro M
  let b := max M 1
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 3 / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hb, h.eventually_lt_const (show 0 < 1 / (C * b^3) by positivity), eventually_ge_atTop 2] with n hn hk hn2
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hk' := (div_lt_div_iff₀ (lt_trans zero_lt_one hn') (by positivity : 0<C*b^3)).mp hk
  have hp : C * (b * Real.log (n : ℝ)) ^ 3 < C * (f n : ℝ) ^ 3 := calc
    C * (b * Real.log (n : ℝ)) ^ 3 = Real.log (n : ℝ) ^ 3 * (C * b ^ 3) := by ring
    _ < (n : ℝ) := by simpa only [one_mul] using hk'
    _ ≤ _ := hn
  have hlt : b * Real.log (n : ℝ) < f n := lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg _) (lt_of_mul_lt_mul_left hp hC.le)
  exact (le_div_iff₀ (Real.log_pos hn')).2 ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_pos hn').le).trans hlt.le)

abbrev pairProd (A : Finset ℕ) : ℕ := ∏ z ∈ A.offDiag, (z.1 + z.2)

theorem final_reduction (C : ℕ) (hC : 0<C)
    (poly : ∀ (B S : Finset ℕ), (∀ x ∈ B, x ≠ 0) → 300 ≤ B.card → (∀ p ∈ S, p.Prime) →
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S) → B.card ≤ C * S.card ^ 3)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest { m | ∀ A : Finset ℕ, A.card = n → m ≤ (pairProd A).primeFactors.card } (f n)) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop atTop := by
  classical
  refine limit_of_poly f (2 * C) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 301] with n hn
  have hmin : ∃ A : Finset ℕ, A.card = n ∧ (pairProd A).primeFactors.card = f n := by
    by_contra! hno
    have hsucc : f n + 1 ≤ f n := by
      apply (hf n).2
      intro A hA
      have hle := (hf n).1 A hA
      have hne := hno A hA
      omega
    omega
  obtain ⟨A, hcard, hfA⟩ := hmin
  let B := A.erase 0
  let S := (pairProd A).primeFactors
  have hB : n ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact le_of_eq (hcard ▸ (Finset.card_erase_add_one h).symm)
    · simp [B, Finset.erase_eq_of_notMem h, hcard]
  have hbig : 300 ≤ B.card := by omega
  have hpos : ∀ x ∈ B, x ≠ 0 := fun x hx => (mem_erase.mp hx).1
  have hs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S := by
    have hprod : pairProd A ≠ 0 := Finset.prod_ne_zero_iff.2 fun ⟨x,y⟩ hx => by
      have hne := (mem_offDiag.mp hx).2.2
      dsimp only [Prod.fst, Prod.snd] at *
      omega
    intro x hx y hy hne
    refine Nat.primeFactors_mono ?_ hprod
    have hxy : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2, hne⟩
    exact Finset.dvd_prod_of_mem (fun z : ℕ×ℕ => z.1+z.2) hxy
  have hpoly := poly B S hpos hbig (fun _ hp => Nat.prime_of_mem_primeFactors hp) hs
  change B.card ≤ C * (pairProd A).primeFactors.card ^ 3 at hpoly
  rw [hfA] at hpoly
  have H : n ≤ (2*C) * f n ^ 3 := by rw [mul_assoc]; omega
  exact_mod_cast H

end
end E126Final
