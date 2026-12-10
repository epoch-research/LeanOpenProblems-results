import Submission.Height

/-! # Consequences of the pair-height second-moment estimate -/

namespace E126

open Finset Filter

private lemma double_sum_subtype (A : Finset ℕ) (W : ℕ → ℕ → ℝ) :
    ∑ a : A, ∑ b : A, W a b = ∑ a ∈ A, ∑ b ∈ A, W a b := by
  simp_rw [Finset.sum_coe_sort A (W _)]
  exact Finset.sum_coe_sort A (fun x => ∑ b ∈ A, W x b)

/-- Cancelling the diameter against a second-moment bound gives a polynomial bound
independent of the size of the integers. -/
theorem card_bound_of_moment {A S : Finset ℕ}
    (hpos : ∀a ∈ A, 0<a)
    (hc : ∀a ∈ A, ∀b ∈ A, a≠b → (a+b).primeFactors ⊆ S)
    (hmoment : ∀ M : ℕ, 0 < M → (∀a∈A, ∀b∈A, a≠b → red a b ≤ M) →
      (∑ a : A, ∑ b : A, if a=b then 0 else (Real.log (red a b))^2) ≤
      16 * (A.card:ℝ) * (S.card:ℝ) * ((S.card:ℝ)^2+(S.card:ℝ)) * (Real.log M)^2) :
    A.card ≤ 1024*(S.card+1)^5 := by
  classical
  by_cases hsize : 2*(S.card+2) ≤ A.card
  · have hA : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨⟨x,y⟩, hxy, hmax⟩ := exists_max_image (A ×ˢ A) (fun xy : ℕ × ℕ => red xy.1 xy.2) (hA.product hA)
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    let M := red x y
    have hM : 1 < M := red_ge_two (hpos _ hx) (hpos _ hy)
    have hln : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
    have hLow := height_spread_sq hpos hc hsize hx hy
    have hUp := hmoment M (by omega) fun a ha b hb _ => hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)
    have hUp' : (∑ a ∈ A, ∑ b ∈ A, if a=b then 0 else (Real.log (red a b))^2) ≤
        16 * (A.card:ℝ) * S.card * ((S.card:ℝ)^2+S.card) * (Real.log M)^2 := by
      rw [← double_sum_subtype A (fun a b => if a=b then 0 else Real.log (red a b)^2)]
      simpa only [← Subtype.val_inj] using hUp
    have h := hLow.trans hUp'
    change (A.card:ℝ)^2 * (Real.log M / _)^2 ≤ _ at h
    rw [div_pow] at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    have hn : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
    have hbound : (A.card:ℝ) ≤ 1024 * (S.card:ℝ)*((S.card:ℝ)^2+S.card)*((S.card:ℝ)+1)^2 := by
      apply le_of_mul_le_mul_right (a := (A.card:ℝ) * (Real.log M)^2) _ (by positivity)
      convert h using 1 <;> ring
    have hr : 0 ≤ (S.card:ℝ) := by positivity
    have hfinal : (A.card:ℝ) ≤ 1024 * ((S.card:ℝ)+1)^5 := by
      nlinarith only [hbound, hr, sq_nonneg (S.card:ℝ), pow_nonneg hr 3, pow_nonneg hr 4]
    exact_mod_cast hfinal
  · have hpow := Nat.le_self_pow (n:=5) (by decide) (S.card+1)
    omega

/-- Inserting zero or deleting zero does not affect applicability of a bound
on positive sets; use the prime set of the original product throughout. -/
theorem all_card_bound
    (hyp : ∀ (A S : Finset ℕ), (∀a∈A, 0<a) → (∀p∈S, Nat.Prime p) →
      (∀a∈A, ∀b∈A, a≠b → (a+b).primeFactors ⊆ S) → A.card ≤ 1024*(S.card+1)^5)
    (A : Finset ℕ) : A.card ≤ 1025 * (((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card)+1)^5 := by
  classical
  let P := ∏ ab ∈ A.offDiag, (ab.1+ab.2)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun xy hxy => by
    have he := (Finset.mem_offDiag.mp hxy).2.2
    omega
  have h := hyp (A.erase 0) P.primeFactors (fun a ha => Nat.pos_of_ne_zero (ne_of_mem_erase ha))
    (fun _ => Nat.prime_of_mem_primeFactors) (fun a ha b hb hab => by
      apply Nat.primeFactors_mono _ hP
      exact Finset.dvd_prod_of_mem (a := (a,b)) (fun ab : ℕ × ℕ => ab.1+ab.2) <|
        Finset.mem_offDiag.mpr ⟨mem_of_mem_erase ha, mem_of_mem_erase hb, hab⟩)
  have hcard : A.card ≤ (A.erase 0).card+1 := by
    by_cases hz : 0 ∈ A
    · rw [card_erase_of_mem hz]; omega
    · simp [erase_eq_of_notMem hz]
  change A.card ≤ 1025 * ((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card+1)^5
  have hProd : P = ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b) := Finset.prod_congr rfl fun ⟨a,b⟩ _ => rfl
  rw [← hProd]
  have : 0 < (P.primeFactors.card+1)^5 := by positivity
  omega

/-- The logarithm to any fixed power grows more slowly than the identity. -/
theorem limit_of_poly {f : ℕ → ℕ} (hf : ∀ n, n ≤ 1025*(f n+1)^5) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  let K := max 1 k
  have hK : 1 ≤ K := le_max_left ..
  have hkn : 0 < 1/(1025*(K+1)^5) := by positivity
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 5 / (n:ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_lt_const hkn,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hlog hpos
  change 1 ≤ Real.log n at hlog
  apply (le_max_right 1 k).trans
  apply (le_div_iff₀ (by linarith)).mpr
  by_contra! h
  have h1 : (f n:ℝ)+1 ≤ (K+1) * Real.log n := by dsimp [K] at *; linarith
  have h2 : (n:ℝ) ≤ 1025 * ((K+1)*Real.log n)^5 := calc
    (n:ℝ) ≤ 1025*((f n:ℝ)+1)^5 := by exact_mod_cast hf n
    _ ≤ _ := by gcongr
  have hn' := ((div_lt_div_iff₀ (b:=(n:ℝ)) (d:=1025*(K+1)^5) (by exact_mod_cast hpos) (by positivity)).mp hn)
  rw [mul_pow] at h2
  linarith

end E126
