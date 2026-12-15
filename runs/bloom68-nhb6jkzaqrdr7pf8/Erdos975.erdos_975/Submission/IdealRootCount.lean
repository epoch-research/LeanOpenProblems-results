import Submission.RootCount

/-!
# Erdős Problem 975 — Divisor Rearrangement, Dirichlet Perturbation, and Ideal Root Counts
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

theorem sum_Icc_sum_divisors_mul (a h : ℕ → ℝ) (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, ∑ m ∈ d.divisors, h m * a (d / m) =
      ∑ m ∈ Finset.Icc 1 K, h m * (∑ n ∈ Finset.Icc 1 (K / m), a n) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.2, x.1 / x.2⟩) (fun y _ ↦ ⟨y.1 * y.2, y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hd1, hdK⟩, hm_dvd, hd_ne⟩
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    have hm_le : m ≤ d := Nat.le_of_dvd (by omega) hm_dvd
    have hdiv_pos : 0 < d / m := Nat.div_pos hm_le hm_pos
    have hdiv_le : d / m ≤ K / m := Nat.div_le_div_right hdK
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, hdiv_le⟩⟩
  · rintro ⟨m, n⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
    rcases hy with ⟨⟨hm1, hmK⟩, ⟨hn1, hnK⟩⟩
    have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
    have hmn_le : m * n ≤ K := by
      calc m * n ≤ m * (K / m) := Nat.mul_le_mul_left m hnK
        _ ≤ K := Nat.mul_div_le K m
    exact ⟨⟨by omega, hmn_le⟩, dvd_mul_right m n, by omega⟩
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    exact Sigma.ext (Nat.mul_div_cancel' hx.2.1) HEq.rfl
  · rintro ⟨m, n⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    have hm_pos : 0 < m := by omega
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right n hm_pos))
  · rintro ⟨d, m⟩ _
    rfl

theorem tendsto_div_const_atTop {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun K : ℕ ↦ K / m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * m, fun K hK ↦ ?_⟩
  calc b = (b * m) / m := (Nat.mul_div_cancel b (Nat.pos_of_ne_zero hm)).symm
    _ ≤ K / m := Nat.div_le_div_right hK

theorem tendsto_nat_div_cast_div_atTop {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun K : ℕ ↦ ((K / m : ℕ) : ℝ) / (K : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖((K / m : ℕ) : ℝ) / (K : ℝ) - 1 / (m : ℝ)‖ ≤ 1 / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hle : ((K / m : ℕ) : ℝ) * (m : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self K m
    have hge : (K : ℝ) - (m : ℝ) ≤ ((K / m : ℕ) : ℝ) * (m : ℝ) := by
      have hdiv := Nat.div_add_mod K m
      have hmod : K % m < m := Nat.mod_lt K (Nat.pos_of_ne_zero hm)
      have : K ≤ (K / m) * m + m := by nlinarith
      have hcast : (K : ℝ) ≤ ((K / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_le : ((K / m : ℕ) : ℝ) / (K : ℝ) ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ hK_pos hm_pos]
      linarith
    have hdiv_ge : 1 / (m : ℝ) - 1 / (K : ℝ) ≤ ((K / m : ℕ) : ℝ) / (K : ℝ) := by
      have h1 : ((K : ℝ) - (m : ℝ)) / ((K : ℝ) * (m : ℝ)) ≤
          (((K / m : ℕ) : ℝ) * (m : ℝ)) / ((K : ℝ) * (m : ℝ)) :=
        div_le_div_of_nonneg_right hge (by positivity)
      have h2 : ((K : ℝ) - (m : ℝ)) / ((K : ℝ) * (m : ℝ)) = 1 / (m : ℝ) - 1 / (K : ℝ) := by
        field_simp
      have h3 : (((K / m : ℕ) : ℝ) * (m : ℝ)) / ((K : ℝ) * (m : ℝ)) =
          ((K / m : ℕ) : ℝ) / (K : ℝ) :=
        mul_div_mul_right _ _ (ne_of_gt hm_pos)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_sum_dirichletConv_div (a h : ℕ → ℝ) (ρ : ℝ)
    (hA : Tendsto (fun K : ℕ ↦ (∑ n ∈ Finset.Icc 1 K, a n) / (K : ℝ)) atTop (𝓝 ρ))
    (h_sum : Summable (fun m : ℕ ↦ |h m| / (m : ℝ))) :
    Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, ∑ m ∈ d.divisors, h m * a (d / m)) / (K : ℝ))
      atTop (𝓝 (ρ * ∑' m : ℕ, if m = 0 then 0 else h m / (m : ℝ))) := by
  let A : ℕ → ℝ := fun Y ↦ ∑ n ∈ Finset.Icc 1 Y, a n
  have hA0 : A 0 = 0 := by simp [A]
  rcases hA.abs.bddAbove_range with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hA_bound : ∀ Y : ℕ, |A Y| ≤ C * (Y : ℝ) := by
    intro Y
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · simp [hA0]
    · have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
      have hle : |A Y / (Y : ℝ)| ≤ C := by
        refine le_trans (hC₀ ⟨Y, rfl⟩) (le_max_left C₀ 0)
      rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos] at hle
      exact hle
  let F : ℕ → ℕ → ℝ := fun K m ↦ if m = 0 then 0 else h m * (A (K / m) / (K : ℝ))
  have h_eq : ∀ K : ℕ,
      (∑ d ∈ Finset.Icc 1 K, ∑ m ∈ d.divisors, h m * a (d / m)) / (K : ℝ) = ∑' m : ℕ, F K m := by
    intro K
    rw [sum_Icc_sum_divisors_mul, Finset.sum_div]
    have htsum : ∑' m : ℕ, F K m = ∑ m ∈ Finset.Icc 1 K, F K m := by
      refine tsum_eq_sum (fun m hm ↦ ?_)
      simp only [Finset.mem_Icc, not_and, not_le] at hm
      by_cases hm0 : m = 0
      · simp [F, hm0]
      · have hKm : K < m := hm (Nat.one_le_iff_ne_zero.mpr hm0)
        have hdiv : K / m = 0 := Nat.div_eq_of_lt hKm
        simp [F, hm0, hdiv, hA0]
    rw [htsum]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    simp only [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    dsimp [F]
    rw [if_neg hm0, mul_div_assoc]
  simp_rw [h_eq]
  have h_lim_eq : ρ * (∑' m : ℕ, if m = 0 then 0 else h m / (m : ℝ)) =
      ∑' m : ℕ, (if m = 0 then 0 else ρ * (h m / (m : ℝ))) := by
    rw [← tsum_mul_left]
    congr 1
    ext m
    split_ifs <;> ring
  rw [h_lim_eq]
  refine tendsto_tsum_of_dominated_convergence (h_sum.mul_left C) (fun m ↦ ?_) ?_
  · by_cases hm0 : m = 0
    · simp [F, hm0]
    · simp only [F, if_neg hm0]
      have h1 : Tendsto (fun K : ℕ ↦ A (K / m) / ((K / m : ℕ) : ℝ)) atTop (𝓝 ρ) :=
        hA.comp (tendsto_div_const_atTop hm0)
      have h2 : Tendsto (fun K : ℕ ↦ ((K / m : ℕ) : ℝ) / (K : ℝ)) atTop (𝓝 (1 / (m : ℝ))) :=
        tendsto_nat_div_cast_div_atTop hm0
      have h3 : Tendsto (fun K : ℕ ↦ A (K / m) / (K : ℝ)) atTop (𝓝 (ρ * (1 / (m : ℝ)))) := by
        refine (h1.mul h2).congr' ?_
        filter_upwards [eventually_ge_atTop m] with K hK
        have hKm_pos : 0 < K / m := Nat.div_pos hK (Nat.pos_of_ne_zero hm0)
        have hKm_ne : ((K / m : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_mul_div_cancel₀ hKm_ne]
      have h4 := (tendsto_const_nhds (x := h m)).mul h3
      have heq_lim : h m * (ρ * (1 / (m : ℝ))) = ρ * (h m / (m : ℝ)) := by ring
      rwa [heq_lim] at h4
  · refine Eventually.of_forall (fun K m ↦ ?_)
    by_cases hm0 : m = 0
    · simp [F, hm0]
    · simp only [F, if_neg hm0, Real.norm_eq_abs, abs_mul, abs_div]
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp only [Nat.zero_div, hA0, abs_zero, zero_div, mul_zero]
        positivity
      · have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [abs_of_pos hK_pos]
        have hA_le : |A (K / m)| ≤ C * ((K : ℝ) / (m : ℝ)) := by
          calc |A (K / m)| ≤ C * ((K / m : ℕ) : ℝ) := hA_bound (K / m)
            _ ≤ C * ((K : ℝ) / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
              rw [le_div_iff₀ hm_pos]
              exact_mod_cast Nat.div_mul_le_self K m
        have hdiv_le : |A (K / m)| / (K : ℝ) ≤ C / (m : ℝ) := by
          calc |A (K / m)| / (K : ℝ) ≤ (C * ((K : ℝ) / (m : ℝ))) / (K : ℝ) :=
              div_le_div_of_nonneg_right hA_le (le_of_lt hK_pos)
            _ = C / (m : ℝ) := by
              field_simp
        calc |h m| * (|A (K / m)| / (K : ℝ))
          _ ≤ |h m| * (C / (m : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)
          _ = C * (|h m| / (m : ℝ)) := by ring

theorem tendsto_sum_dirichletConv_div_log (a h : ℕ → ℝ) (ρ : ℝ)
    (hA : Tendsto (fun K : ℕ ↦ (∑ n ∈ Finset.Icc 1 K, a n) / (K : ℝ)) atTop (𝓝 ρ))
    (h_sum : Summable (fun m : ℕ ↦ |h m| / (m : ℝ))) :
    Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (∑ m ∈ d.divisors, h m * a (d / m)) / (d : ℝ)) / Real.log (K : ℝ))
      atTop (𝓝 (ρ * ∑' m : ℕ, if m = 0 then 0 else h m / (m : ℝ))) :=
  tendsto_sum_div_log_of_tendsto_sum_div _ _ (tendsto_sum_dirichletConv_div a h ρ hA h_sum)

theorem eval₂_intCastRingHom_zmod_eq_zero_iff (f : ℤ[X]) (d : ℕ) (r : ℕ) :
    f.eval₂ (Int.castRingHom (ZMod d)) (r : ZMod d) = 0 ↔ (d : ℤ) ∣ f.eval (r : ℤ) := by
  have heval : f.eval₂ (Int.castRingHom (ZMod d)) (r : ZMod d) = ((f.eval (r : ℤ) : ℤ) : ZMod d) := by
    simp
  rw [heval, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem polyRootCount_eq_card_zmod (f : ℤ[X]) (d : ℕ) [NeZero d] :
    polyRootCount f d = Fintype.card {r : ZMod d // f.eval₂ (Int.castRingHom (ZMod d)) r = 0} := by
  rw [polyRootCount, Fintype.card_subtype]
  refine Finset.card_bij' (fun r _ ↦ (r : ZMod d)) (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hr ⊢
    exact (eval₂_intCastRingHom_zmod_eq_zero_iff f d r).mpr hr.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← eval₂_intCastRingHom_zmod_eq_zero_iff f d x.val, ZMod.natCast_zmod_val]
    exact hx
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ZMod.val_natCast_of_lt hr.1
  · intro x _
    exact ZMod.natCast_zmod_val x

theorem polyRootCount_prime_eq_card_zmod (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    polyRootCount f p = Fintype.card {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0} :=
  polyRootCount_eq_card_zmod f p

theorem polyRootCount_eq_natCard_zmod (f : ℤ[X]) (d : ℕ) [NeZero d] :
    polyRootCount f d = Nat.card {r : ZMod d // f.eval₂ (Int.castRingHom (ZMod d)) r = 0} := by
  rw [polyRootCount_eq_card_zmod, Nat.card_eq_fintype_card]

theorem ringHom_zmod_surjective {R : Type*} [Ring R] {n : ℕ} (ϕ : R →+* ZMod n) :
    Function.Surjective ϕ := by
  intro x
  rcases ZMod.intCast_surjective x with ⟨z, rfl⟩
  exact ⟨(z : R), map_intCast ϕ z⟩

theorem natCard_quotient_ker_zmod {R : Type*} [CommRing R] {n : ℕ} (ϕ : R →+* ZMod n) :
    Nat.card (R ⧸ RingHom.ker ϕ) = n := by
  have e : (R ⧸ RingHom.ker ϕ) ≃+* ZMod n :=
    RingHom.quotientKerEquivOfSurjective (ringHom_zmod_surjective ϕ)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

theorem ringHom_zmod_ker_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (fun ϕ : R →+* ZMod n ↦ RingHom.ker ϕ) := by
  intro ϕ₁ ϕ₂ hker
  dsimp at hker
  ext r
  rcases ZMod.intCast_surjective (ϕ₁ r) with ⟨z, hz⟩
  have hmem₁ : r - (z : R) ∈ RingHom.ker ϕ₁ := by
    rw [RingHom.mem_ker, map_sub, map_intCast, hz, sub_self]
  have hmem₂ : r - (z : R) ∈ RingHom.ker ϕ₂ := hker ▸ hmem₁
  rw [RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at hmem₂
  rw [← hz, hmem₂]

theorem ringHom_zmod_ker_bijective (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Function.Bijective
      (fun ϕ : R →+* ZMod p ↦ (⟨RingHom.ker ϕ, natCard_quotient_ker_zmod ϕ⟩ :
        {I : Ideal R // Nat.card (R ⧸ I) = p})) := by
  constructor
  · intro ϕ₁ ϕ₂ h
    exact ringHom_zmod_ker_injective R p (Subtype.mk.inj h)
  · rintro ⟨I, hI⟩
    have hp : p.Prime := Fact.out
    have : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (hI.symm ▸ hp.ne_zero)
    let _ : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
    have hcard : Fintype.card (R ⧸ I) = p := by
      rw [← Nat.card_eq_fintype_card, hI]
    let e : ZMod p ≃+* (R ⧸ I) := ZMod.ringEquivOfPrime (R ⧸ I) hp hcard
    let ϕ : R →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
    refine ⟨ϕ, Subtype.ext ?_⟩
    ext x
    simp only [ϕ, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def ringHomZModEquivIdealQuotPrime (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    (R →+* ZMod p) ≃ {I : Ideal R // Nat.card (R ⧸ I) = p} :=
  Equiv.ofBijective _ (ringHom_zmod_ker_bijective R p)

theorem card_ideal_quot_eq_prime_iff (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Nat.card {I : Ideal R // Nat.card (R ⧸ I) = p} = Nat.card (R →+* ZMod p) :=
  (Nat.card_congr (ringHomZModEquivIdealQuotPrime R p)).symm

end Erdos975
