import Submission.PhaseMass

/-!
# A lower bound for the sum of `ρ(p)/p` in a fixed prime band

Use the fact that most of the logarithmic root weight is carried by
moduli containing a prime above a suitable power of the cutoff.
-/

open Filter Finset Polynomial Real
noncomputable section
namespace Erdos975

variable {p d D N : ℕ} {f : ℤ[X]}

lemma rho_pos_of_dvd (hp : p ≠ 0) (hpd : p ∣ d) (hd : 0 < rho f d) : 0 < rho f p := by
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  rw [rho, if_neg hd'] at hd
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hd).1
  let : NeZero p := ⟨hp⟩
  rw [rho,if_neg hp, Nat.card_pos_iff]
  let g := ZMod.castHom hpd (ZMod p)
  refine ⟨⟨g x,?_⟩, inferInstance⟩
  have he := congrArg g hx
  rwa [map_zero,← Polynomial.eval_map_apply, Polynomial.map_map,
    Subsingleton.elim (g.comp (Int.castRingHom (ZMod d))) (Int.castRingHom (ZMod p))] at he

private lemma peel_bound (hp : p.Prime) (hD : ∀ j : ℕ, rho f (p^j) ≤ D)
    (hpd : p ∈ d.primeFactors) : rootWt f d ≤ (1/2 : ℝ)^(d.factorization p - 1) *
      (D * rootWt f p * rootWt f (ordCompl[p] d)) := by
  obtain ⟨-,hpd,hd⟩ := Nat.mem_primeFactors.mp hpd
  rcases (rho f d).eq_zero_or_pos with hz|hz
  · simp only [rootWt,hz,Nat.cast_zero,zero_div]; positivity
  have hp' := rho_pos_of_dvd hp.ne_zero hpd hz
  have hk := (hp.dvd_iff_one_le_factorization hd).mp hpd
  have h := (rhoFun_isMultiplicative f).2 ((Nat.coprime_ordCompl hp hd).pow_left
    (d.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h
  simp only [rhoFun_apply] at h
  have hwt : rootWt f d = rootWt f (ordProj[p] d) * rootWt f (ordCompl[p] d) := by
    rw [rootWt,rootWt,rootWt,div_mul_div_comm,← Nat.cast_mul (ordProj[p] d) (ordCompl[p] d),
      Nat.ordProj_mul_ordCompl_eq_self,h]
  rw [hwt,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rootWt_nonneg ..)
  have hρ := (Nat.cast_le (α := ℝ)).mpr (hD (d.factorization p))
  unfold rootWt
  rw [Nat.cast_pow]
  calc
    _ ≤ ((p : ℝ)⁻¹)^(d.factorization p) * (D * (rho f p : ℝ)) := by
      rw [inv_pow,mul_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hρ.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast hp'))) (by positivity)
    _ = ((p : ℝ)⁻¹)^(d.factorization p - 1) * (D * (rho f p / (p : ℝ))) := by
      nth_rw 1 [← Nat.sub_add_cancel hk, pow_succ]
      ring
    _ ≤ _ := by
      have h₂ : (p : ℝ)⁻¹ ≤ 1/2 := by
        rw [← one_div]
        gcongr; exact_mod_cast hp.two_le
      gcongr

private lemma prime_factor_mass (hp : p.Prime) (hD : ∀ j : ℕ, rho f (p^j) ≤ D) :
    mass f N (fun d => p ∈ d.primeFactors) ≤ 2 * (D * rootWt f p * logRoots f N) := by
  let S := withProp N (fun d => p ∈ d.primeFactors)
  let J := S.image (fun d => d.factorization p - 1)
  let g (d : ℕ) := (d.factorization p - 1, ordCompl[p] d)
  let F (i : ℕ × ℕ) := (1/2 : ℝ)^i.1 * (D * rootWt f p * rootWt f i.2)
  have hg (d) (hd : d ∈ S) : p ^ ((g d).1+1) * (g d).2 = d := by
    obtain ⟨_,hp'⟩ := mem_withProp.mp hd
    obtain ⟨-,hpd,hd'⟩ := Nat.mem_primeFactors.mp hp'
    dsimp only [g]
    rw [Nat.sub_add_cancel ((hp.dvd_iff_one_le_factorization hd').mp hpd),
      Nat.ordProj_mul_ordCompl_eq_self]
  have hinj : Set.InjOn g ↑S := by
    intro d hd e he hde
    exact (hg d hd).symm.trans (by rw [hde]; exact hg e he)
  have hsub : S.image g ⊆ J ×ˢ Icc 1 N := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hd₁,hdN⟩ := mem_Icc.mp (mem_withProp.mp hd).1
    exact mem_product.mpr ⟨mem_image_of_mem _ hd, mem_Icc.mpr ⟨Nat.ordCompl_pos p
      (Nat.one_le_iff_ne_zero.mp hd₁), (Nat.ordCompl_le d p).trans hdN⟩⟩
  have h₀ : 0 ≤ logRoots f N := sum_nonneg fun _ _ => rootWt_nonneg ..
  have hsum : ∑ j ∈ J, (1/2 : ℝ)^j ≤ 2 := by
    have h := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    refine (h.sum_le_tsum J (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ ∑ i ∈ S.image g, F i := by
      rw [sum_image hinj]
      exact sum_le_sum fun d hd => peel_bound hp hD (mem_withProp.mp hd).2
    _ ≤ ∑ i ∈ J ×ˢ Icc 1 N, F i := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      mul_nonneg (by positivity) (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (rootWt_nonneg ..)) (rootWt_nonneg ..))
    _ ≤ _ := by
      rw [sum_product]
      simp only [F,← mul_sum,← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (rootWt_nonneg ..)) h₀)


def abovePrimes (α : ℝ) (N : ℕ) := N.primesLE.filter (fun p : ℕ => α * log N < log p)

lemma mem_abovePrimes {α : ℝ} : p ∈ abovePrimes α N ↔
    p ≤ N ∧ p.Prime ∧ α * log N < log p := by
  rw [abovePrimes,mem_filter,Nat.mem_primesLE,and_assoc]

private lemma band_sum {α : ℝ} (hD : ∀ p : ℕ, p.Prime → ∀ j : ℕ, rho f (p^j) ≤ D) :
    logRoots f N ≤ mass f N (fun d => ¬ HasBand α 1 N d) +
      (2 * D * ∑ p ∈ abovePrimes α N, rootWt f p) * logRoots f N := by
  classical
  let P := abovePrimes α N
  calc
    _ ≤ mass f N (fun d => ¬ HasBand α 1 N d) +
        ∑ p ∈ P, mass f N (fun d => p ∈ d.primeFactors) := by
      unfold mass
      simp only [sum_filter]
      rw [sum_comm (s := P), ← sum_add_distrib]
      apply sum_le_sum
      intro d hd
      have h₀ (p : ℕ) (_ : p ∈ P) :
          0 ≤ (@ite ℝ (p ∈ d.primeFactors) (Classical.propDecidable _) (rootWt f d) 0) := by
        split_ifs <;> simp [rootWt_nonneg]
      by_cases h : HasBand α 1 N d
      · obtain ⟨p,hp,hpα,_⟩ := h
        have hp' := mem_abovePrimes.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hd).2,
          Nat.prime_of_mem_primeFactors hp,hpα⟩
        refine le_add_of_nonneg_of_le (by split_ifs <;> simp [rootWt_nonneg]) ?_
        simpa only [if_pos hp] using! single_le_sum h₀ hp'
      · rw [if_pos h]
        exact le_add_of_nonneg_right (sum_nonneg h₀)
    _ ≤ _ := by
      apply add_le_add_right
      refine le_trans (sum_le_sum (fun p hp => prime_factor_mass (N := N)
        (mem_abovePrimes.mp hp).2.1 (hD p (mem_abovePrimes.mp hp).2.1))) ?_
      rw [← mul_sum, ← sum_mul, ← mul_sum]
      unfold P; exact le_of_eq (by ring)

/-- There is a fixed logarithmic band with a positive mass of root primes. -/
theorem prime_lower (hd : f.natDegree ≠ 0) (hi : Irreducible f) :
    ∃ α b : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < b ∧ ∀ᶠ N in atTop,
      b ≤ ∑ p ∈ abovePrimes α N, rootWt f p := by
  obtain ⟨D,hD⟩ := rho_prime_pow_bound f hd hi
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  obtain ⟨α,hα,hα',hb⟩ := prime_band hd hi one_pos (show 0 < c/4 by positivity)
  refine ⟨α,1/(4*((D : ℝ)+1)),hα,hα',by positivity,?_⟩
  filter_upwards [hb,(tendsto_logRoots f hm).eventually
    (lt_mem_nhds (show c/2 < c by linarith)),log_N_atTop.eventually_gt_atTop 0]
    with N hN hN' hL
  have hR := (lt_div_iff₀ hL).mp hN'
  have hR' : 0 < logRoots f N := (by positivity : 0 < c/2 * log N).trans hR
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hR').mp
  have h := band_sum (f := f) (N := N) (α := α)
    (D := D+1) (fun p hp j => Nat.le_succ_of_le (hD p hp j)) |>.trans
    (add_le_add_left hN _)
  rw [Nat.cast_add,Nat.cast_one] at h
  linarith

end Erdos975
