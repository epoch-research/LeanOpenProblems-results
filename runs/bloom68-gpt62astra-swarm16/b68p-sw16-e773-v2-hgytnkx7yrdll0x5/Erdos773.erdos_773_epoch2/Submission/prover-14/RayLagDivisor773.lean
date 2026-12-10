import Submission.RayLagCount773

/-! # Uniform subpower bounds for the actual divisor maximum

The pointwise prime-factor argument is from `Erdos773.Fallback.divisor_bound`
(shared proof f7). It is included here to avoid a dependency on the rest of
that standalone Sidon/alteration module.
-/

namespace Erdos773.RayLag

open Finset Filter

/-- Uniform in `n`, including `n=0` (which has an empty `Nat.divisors`). -/
theorem tau_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := 2 ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let D := 1 + 1 / (r - 1)
  have hD : 1 ≤ D := by dsimp [D]; linarith [one_div_pos.mpr (sub_pos.mpr hr)]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ))
  refine ⟨D ^ T, pow_pos (zero_lt_one.trans_le hD) _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  let e := n.factorization
  let c (p : ℕ) : ℝ := if p < T then D else 1
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ) + 1 ≤ c p * ((p : ℝ) ^ ε) ^ e p := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h : p < T
    · rw [show c p = D by simp [c, h]]
      calc
        (e p : ℝ) + 1 ≤ r ^ e p / (r - 1) + r ^ e p :=
          add_le_add (Nat.cast_le_pow_div_sub hr _) (one_le_pow₀ hr.le)
        _ = D * r ^ e p := by dsimp [D]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr.le)
          (Real.rpow_le_rpow (by norm_num) hp₂ hε.le) _) (zero_le_one.trans hD)
    · rw [show c p = 1 by simp [c, h], one_mul]
      exact (show (e p : ℝ) + 1 ≤ (2 : ℝ) ^ e p by
        exact_mod_cast (Nat.lt_two_pow_self (n := e p))).trans
        (pow_le_pow_left₀ (by norm_num) (hT p (by omega)) _)
  have hconst : ∏ p ∈ n.primeFactors, c p ≤ D ^ T := by
    have hsub : (n.primeFactors.filter (· < T)) ⊆ range T := by simp [Finset.subset_iff]
    simpa [c, ← Finset.prod_filter] using
      (pow_le_pow_right₀ hD ((Finset.card_le_card hsub).trans_eq (Finset.card_range T)))
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ e p) = (n : ℝ) ^ ε := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ e p) ^ ε := by
        apply prod_congr rfl; intro p _
        rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ) + 1) := by
      simp [Nat.card_divisors hn, e]
    _ ≤ ∏ p ∈ n.primeFactors, (c p * ((p : ℝ) ^ ε) ^ e p) :=
      prod_le_prod (by intros; positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Taking a maximum on `[1,N]` costs no additional factor. -/
theorem dBound_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (dBound N : ℝ) ≤ C*(N:ℝ)^ε := by
  obtain ⟨C,hC,ht⟩ := tau_power_bound hε
  refine ⟨C,hC,fun N => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [dBound,Real.zero_rpow hε.ne']
  obtain ⟨n,hn,hm⟩ := (Icc 1 N).exists_mem_eq_sup ⟨N,mem_Icc.mpr ⟨hN,le_rfl⟩⟩
    (fun i => i.divisors.card)
  rw [dBound,hm]
  exact (ht n).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
    (by exact_mod_cast (mem_Icc.mp hn).2) hε.le) hC.le)

open Asymptotics in
/-- The usual `τ(n) = Oε(n^ε)` formulation. -/
theorem tau_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^ε) := by
  obtain ⟨C,_,hc⟩ := tau_power_bound hε
  apply isBigO_iff.mpr ⟨C,Eventually.of_forall (fun n => ?_)⟩
  simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] using hc n

/-- Constant-free eventually, simultaneously for *all* `t ≤ N^k`, with `k` fixed. -/
theorem eventually_dBound_uniform (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t ≤ N^k, (dBound t : ℝ) ≤ (N:ℝ)^ε := by
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : δ + (k:ℝ)*δ = ε := by dsimp [δ]; field_simp; ring
  obtain ⟨C,_,hc⟩ := dBound_power_bound hδ
  have hlarge : ∀ᶠ N : ℕ in atTop, C ≤ (N:ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge,eventually_ge_atTop 1] with N hC hN t ht
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ C*(t:ℝ)^δ := hc t
    _ ≤ (N:ℝ)^δ*((N:ℝ)^k)^δ := mul_le_mul hC
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ht) hδ.le) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast (N:ℝ) k,← Real.rpow_mul hx.le,← Real.rpow_add hx,he]

theorem eventually_dBound_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (dBound N : ℝ) ≤ (N:ℝ)^ε :=
  (eventually_dBound_uniform 1 hε).mono fun N h => h N (by simp)

/-- Includes, for example, the `maxτ((10N)^40)` arithmetic budget. -/
theorem eventually_dBound_scaled_pow (c k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (dBound ((c*N)^k) : ℝ) ≤ (N:ℝ)^ε := by
  filter_upwards [eventually_dBound_uniform (2*k) hε,eventually_ge_atTop c] with N h hc
  apply h
  calc
    _ ≤ (N*N)^k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) _
    _ = _ := by rw [pow_mul,pow_two]

end Erdos773.RayLag
