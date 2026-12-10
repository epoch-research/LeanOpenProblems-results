import FormalConjecturesUtil

/-! # A disc avoiding every projected exceptional root

If `α` is a closest puncture to a germ `f` at a place, normalize by the common
separation `t^s`, `s = ord (f-α)`. The first coefficient of the normalized input
has an ordinary complex disk of fixed positive radius which avoids the projections
of all punctures for every sufficiently small nonzero `t`. -/

namespace Erdos104.ShellPunctures

open Filter Set Metric Polynomial
open scoped Topology

/-- Ordinary limit of a meromorphic germ divided by its leading power. -/
theorem normalized_limit {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {n : ℤ}
    (ho : meromorphicOrderAt g 0 = n) :
    Tendsto (fun t : ℂ => g t / t^n) (𝓝[≠] 0) (𝓝 (meromorphicTrailingCoeffAt g 0)) := by
  apply hg.tendsto_nhds_meromorphicTrailingCoeffAt.congr
  intro t; simp [ho,Pi.smul_apply',Pi.pow_apply,zpow_neg,div_eq_mul_inv,mul_comm,smul_eq_mul]

/-- A nonzero germ of order at most `s` stays bounded away from zero after
normalization by `t^s`. In particular no ordering of complex leading coefficients
is needed. -/
theorem lower_at_scale {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {s : ℤ}
    (hord : meromorphicOrderAt g 0 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℂ in 𝓝[≠] 0, c * ‖t‖^s ≤ ‖g t‖ := by
  have hnt : meromorphicOrderAt g 0 ≠ ⊤ := by intro h; simp [h] at hord
  let n := (meromorphicOrderAt g 0).untop₀
  have hn : meromorphicOrderAt g 0 = n := (WithTop.coe_untop₀_of_ne_top hnt).symm
  have hns : n ≤ s := by simpa [hn] using hord
  let a := ‖meromorphicTrailingCoeffAt g 0‖
  have ha : 0 < a := norm_pos_iff.mpr (hg.meromorphicTrailingCoeffAt_ne_zero hnt)
  have h := (normalized_limit hg hn).norm.eventually_const_lt (show a/2 < a by linarith)
  refine ⟨a/2,half_pos ha,?_⟩
  have hnear : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ < 1 := by
    exact ((continuous_norm.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
  filter_upwards [h,hnear,self_mem_nhdsWithin (s := {0}ᶜ)] with t ht ht' ht₀
  have ht₀' : t ≠ 0 := ht₀
  have htpos := norm_pos_iff.mpr ht₀'
  have hp := zpow_le_zpow_right_of_le_one₀ htpos ht'.le hns
  have h1 : a/2 * ‖t‖^n ≤ ‖g t‖ := by
    apply (le_div_iff₀ (zpow_pos htpos _)).mp
    simpa only [norm_div,norm_zpow] using ht.le
  exact (mul_le_mul_of_nonneg_left hp (half_pos ha).le).trans h1

/-- Uniform disc from the nearest-puncture choice. `I` is an arbitrary finite
indexing of the projected roots; repetitions cause no problem. -/
theorem exists_safe_disc {I : Type*} [Finite I] {f α : ℂ → ℂ} {u : I → ℂ → ℂ} {s : ℤ}
    (hfa : MeromorphicAt (f-α) 0) (hu : ∀ i, MeromorphicAt (f-u i) 0)
    (hs : meromorphicOrderAt (f-α) 0 = s) (hnear : ∀ i, meromorphicOrderAt (f-u i) 0 ≤ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ z ∈ ball (meromorphicTrailingCoeffAt (f-α) 0) r,
      ∀ i, r * ‖t‖^s ≤ ‖(α t + t^s*z) - u i t‖ := by
  classical
  let := Fintype.ofFinite I
  choose c hcp hc using fun i => lower_at_scale (hu i) (hnear i)
  obtain ⟨c₀,hc₀,hcle⟩ : ∃ q : ℝ, 0 < q ∧ ∀ i, q ≤ c i := by
    cases isEmpty_or_nonempty I with
    | inl _ => exact ⟨1,one_pos,isEmptyElim⟩
    | inr H =>
      obtain ⟨i,-,hi⟩ := Finset.exists_min_image Finset.univ c (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
      exact ⟨c i,hcp i,fun j => hi j (Finset.mem_univ j)⟩
  let r := c₀/4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  let ξ := meromorphicTrailingCoeffAt (f-α) 0
  have hx := (Metric.tendsto_nhds.mp (normalized_limit hfa hs)) r hr
  filter_upwards [hx,eventually_all.mpr hc,self_mem_nhdsWithin (s := {0}ᶜ)] with t ht ht' hne z hz i
  have hn : t ≠ 0 := hne
  let x := (f t - α t)/t^s
  have hfx : dist x ξ < r := ht
  have hzx : ‖x - z‖ < 2*r := by
    rw [← dist_eq_norm_sub]
    linarith [dist_triangle_right x z ξ,mem_ball.mp hz]
  have hfi : c i * ‖t‖^s ≤ ‖f t - u i t‖ := ht' i
  have heq : f t - u i t = t^s * (x - z) + ((α t + t^s*z) - u i t) := by
    dsimp [x]; field_simp [hn]; ring
  have htri := norm_add_le (t^s*(x-z)) ((α t+t^s*z)-u i t)
  rw [← heq,norm_mul,norm_zpow] at htri
  have hpow : 0 ≤ ‖t‖^s := le_of_lt (zpow_pos (norm_pos_iff.mpr hn) _)
  have hc0i := mul_le_mul_of_nonneg_right (hcle i) hpow
  have hz' := mul_le_mul_of_nonneg_left hzx.le hpow
  dsimp [r] at *
  linarith [show 0 ≤ c₀ * ‖t‖^s from mul_nonneg hc₀.le hpow]

/-- The normalized input differs from its first coefficient by `O(|t|)` on
the punctured disk, uniformly in the parameter. The multiplicative constant may
depend on the individual germ (finitely many labels are enough). -/
theorem normalized_rate {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {n : ℤ}
    (hord : meromorphicOrderAt g 0 = n) :
    ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
      ‖g t / t^n - meromorphicTrailingCoeffAt g 0‖ ≤ C * ‖t‖ := by
  obtain ⟨h,ha,-,hrep⟩ := (meromorphicOrderAt_eq_int_iff hg).mp hord
  have heq : (fun t => g t / t^n) =ᶠ[𝓝[≠] 0] h := by
    filter_upwards [hrep,self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht ht₀
    simpa [ht,smul_eq_mul,show t ≠ 0 from ht₀,mul_div_cancel_left₀] using
      (mul_div_cancel_left₀ (h t) (zpow_ne_zero n (show t ≠ 0 from ht₀)))
  have hl := tendsto_nhds_unique (normalized_limit hg hord)
    ((ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp ha.differentiableAt.hasDerivAt.isBigO_sub
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds,heq] with t ht hte
  simpa [hte,hl] using ht

/-- Constants in a lower estimate by an arbitrary integral power can be absorbed
in one ordinary natural exponent when the parameter tends to zero. -/
private theorem power_lower {C : ℝ} (hC : 0 < C) (m : ℤ) :
    ∃ N : ℕ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖^N ≤ C*‖t‖^m := by
  refine ⟨m.toNat+1,?_⟩
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ < min 1 C := by
    apply ((continuous_norm.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds).eventually_lt_const
    simp [hC]
  filter_upwards [ht,self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)] with t ht htne
  obtain ⟨ht₁,htC⟩ := lt_min_iff.mp ht
  have htpos := norm_pos_iff.mpr (show t ≠ 0 from htne)
  have hp := zpow_le_zpow_right_of_le_one₀ htpos ht₁.le (Int.self_le_toNat m)
  simp only [zpow_natCast] at hp
  rw [pow_succ,mul_comm]
  exact mul_le_mul htC.le hp (by positivity) hC.le

/-- A completely split exceptional polynomial, with nonzero leading germ of
finite order, admits one power lower bound on the whole normalized disc. -/
theorem exceptional_lower {I : Type*} [Fintype I] {f α l : ℂ → ℂ}
    {u : I → ℂ → ℂ} {E : ℂ → ℂ[X]} {s k : ℤ}
    (hfa : MeromorphicAt (f-α) 0) (hu : ∀ i, MeromorphicAt (f-u i) 0)
    (hs : meromorphicOrderAt (f-α) 0 = s) (hnear : ∀ i, meromorphicOrderAt (f-u i) 0 ≤ s)
    (hl : MeromorphicAt l 0) (hk : meromorphicOrderAt l 0 = k)
    (hfac : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ W : ℂ, (E t).eval W = l t * ∏ i, (W-u i t)) :
    ∃ r > 0, ∃ N : ℕ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
      ∀ z ∈ ball (meromorphicTrailingCoeffAt (f-α) 0) r,
        ‖t‖^N ≤ ‖(E t).eval (α t+t^s*z)‖ := by
  obtain ⟨r,hr,hsafe⟩ := exists_safe_disc hfa hu hs hnear
  obtain ⟨c,hc,hlead⟩ := lower_at_scale hl hk.le
  let d := Fintype.card I
  obtain ⟨N,hN⟩ := power_lower (show 0 < c*r^d by positivity) (k+s*d)
  refine ⟨r,hr,N,?_⟩
  filter_upwards [hsafe,hlead,hN,hfac,self_mem_nhdsWithin (s := {(0:ℂ)}ᶜ)]
    with t hS hL hT he htne z hz
  have ht₀ := norm_pos_iff.mpr (show t ≠ 0 from htne)
  apply hT.trans
  rw [he,norm_mul,norm_prod,zpow_add₀ ht₀.ne',zpow_mul,zpow_natCast]
  have hprod := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => r * ‖t‖^s)
    (by intro i hi; positivity) (fun i _ => hS z hz i)
  simp only [Finset.prod_const, Finset.card_univ, mul_pow] at hprod
  apply le_trans _ (mul_le_mul hL hprod (by positivity) (norm_nonneg _))
  dsimp [d]; ring_nf; rfl

end Erdos104.ShellPunctures
