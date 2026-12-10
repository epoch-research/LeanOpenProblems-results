import FormalConjecturesUtil

/-! Passage from a polynomial bound on cardinalities to the requested divergence. -/

open Filter
namespace Erdos126

abbrev sumPrimes22 (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors

theorem subset_sumPrimes22 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ sumPrimes22 A := by
  apply Nat.primeFactors_mono
  · exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩ : (a, b) ∈ A.offDiag)
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨c, d⟩ hcd
    have hne : c ≠ d := (Finset.mem_offDiag.mp hcd).2.2
    dsimp
    omega

theorem polynomial_bound_all22 {C d : ℕ} (h : ∀ (A S : Finset ℕ),
    (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) →
    A.card ≤ C * (S.card + 1) ^ d) (A : Finset ℕ) :
    A.card ≤ (C+1) * ((sumPrimes22 A).card + 1)^d := by
  have hA := h (A.erase 0) (sumPrimes22 A)
    (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ ha _ hb hab => subset_sumPrimes22 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  have hc : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [Finset.erase_eq_of_notMem hz]
  have hpow : 1 ≤ ((sumPrimes22 A).card + 1)^d := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.add_mul, one_mul]
  omega

theorem tendsto_of_card_poly22 {C d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n → m ≤ (sumPrimes22 A).card } (f n))
    (h : ∀ A : Finset ℕ, A.card ≤ C * ((sumPrimes22 A).card + 1) ^ d) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hnf (n : ℕ) : n ≤ C * (f n + 1)^d := by
    have hex : ∃ A : Finset ℕ, A.card = n ∧ (sumPrimes22 A).card ≤ f n := by
      by_contra! hno
      have hu : f n + 1 ≤ f n := (hf n).2 <| by
        intro A hA
        exact hno A hA
      omega
    obtain ⟨A, hA, hle⟩ := hex
    calc n = A.card := hA.symm
         _ ≤ C * ((sumPrimes22 A).card + 1)^d := h A
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hle) _)
  refine tendsto_atTop.mpr (fun K => ?_)
  let L := |K| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : K + 1 ≤ L := add_le_add_left (le_abs_self K) _
  have hncast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hncast).eventually_ge_atTop 1
  have ho := ((Real.isLittleO_pow_log_id_atTop (n := d)).const_mul_left ((C : ℝ)*L^d)).comp_tendsto hncast
  filter_upwards [ho.bound (show (0 : ℝ) < 1/2 by norm_num), hlog, eventually_gt_atTop (0 : ℕ)] with n ho hlog hn
  change ‖(C : ℝ) * L ^ d * Real.log (n : ℝ)^d‖ ≤ (1/2) * ‖(n : ℝ)‖ at ho
  have hlpos : 0 < Real.log n := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ho
  apply (le_div_iff₀ hlpos).mpr
  by_contra! hc
  have hh : (f n : ℝ) + 1 ≤ L * Real.log n := by
    calc (f n : ℝ) + 1 ≤ K * Real.log n + Real.log n := add_le_add hc.le hlog
         _ = (K+1) * Real.log n := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hK hlpos.le
  have hn' : (n : ℝ) ≤ (C:ℝ) * ((f n : ℝ)+1)^d := by exact_mod_cast hnf n
  have hu := hn'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) (Nat.cast_nonneg C))
  rw [mul_pow, ← mul_assoc] at hu
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

theorem tendsto_of_positive_clique_poly22 {C d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n → m ≤ (sumPrimes22 A).card } (f n))
    (h : ∀ (A S : Finset ℕ), (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) →
      A.card ≤ C * (S.card + 1) ^ d) :
    Tendsto (fun n => f n / Real.log n) atTop atTop :=
  tendsto_of_card_poly22 hf (polynomial_bound_all22 h)

end Erdos126
