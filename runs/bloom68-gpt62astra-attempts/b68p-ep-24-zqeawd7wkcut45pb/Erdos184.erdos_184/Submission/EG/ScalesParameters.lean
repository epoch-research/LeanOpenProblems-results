import Submission.EG.ScalesPromotion
import Submission.EG.ScalesSparse

/-! # Uniform parameter selection and the priced order ledger -/

namespace EG.Scales
open Filter Real
noncomputable section

/-- One certificate for the two branches, independent of the stage count and
of all graphs. Use the freely specified lower bound `Y` also for the cutoff
in the potential argument. -/
structure Parameters (s Y η rStar c₀ c₁ : ℝ) (K P : ℕ) : Prop extends SparseBounds s η where
  ambient : 1 < s
  loglog : max 1 Y ≤ y s
  initial_large : 2 ≤ r₀ s
  initial_lower : rStar ≤ r₀ s
  mass_scale : (y s)^4 ≤ r₀ s
  initial_cleanup : ∀ t : ℝ, 0 ≤ t → t ≤ s → t^(92/100 : ℝ) ≤ s/r₀ s
  stop : ∀ (j : ℕ) (k₀ : ℝ), s / (y s)^4 ≤ k₀ → ((P : ℝ)^j)^8 * k₀ ≤ s →
    StopBounds s K P j rStar c₀ c₁

theorem eventually_parameters (Y η rStar c₀ c₁ : ℝ) (K P : ℕ)
    (hη : 0 < η) (hc : 0 < c₁) (hP : K+2 ≤ P) :
    ∀ᶠ s : ℝ in atTop, Parameters s Y η rStar c₀ c₁ K P := by
  filter_upwards [eventually_sparse_bounds hη, eventually_gt_atTop (1 : ℝ),
    tendsto_y.eventually_ge_atTop (max 1 Y), tendsto_r₀.eventually_ge_atTop 2,
    tendsto_r₀.eventually_ge_atTop rStar, eventually_absorb 1 0 4 (δ := 1) one_pos,
    eventually_initial_expansion (by norm_num : (92/100 : ℝ) < 1),
    eventually_stop_bounds K P hP rStar c₀ c₁ hc] with s h hs hy hr hstar hm hi hstop
  exact ⟨h, hs, hy, hr, hstar, by simpa using hm, fun _ ht hts => (rpow_le_rpow ht hts (by norm_num)).trans hi, hstop⟩

theorem parameter_cutoff (Y η rStar c₀ c₁ : ℝ) (K P : ℕ) (hη : 0 < η) (hc : 0 < c₁)
    (hP : K+2 ≤ P) : ∃ N : ℕ, ∀ n ≥ N, Parameters n Y η rStar c₀ c₁ K P :=
  eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_parameters Y η rStar c₀ c₁ K P hη hc hP))

/-- Version taking the unrearranged union growth certificate with `M=P^8`. -/
theorem Parameters.stop_of_growth {s Y η rStar c₀ c₁ : ℝ} {K P : ℕ}
    (h : Parameters s Y η rStar c₀ c₁ K P) {j : ℕ} {k₀ : ℝ} (hk : err s ≤ k₀)
    (hg : (1+(P : ℝ)^8)^j * k₀ ≤ s) : StopBounds s K P j rStar c₀ c₁ := by
  have hs := h.ambient
  have hk' : 0 ≤ k₀ := (div_nonneg (by linarith : 0 ≤ s) (by positivity : 0 ≤ (y s)^4)).trans hk
  exact h.stop j k₀ hk (power_growth hk' (by linarith) hg)

/-- The stopped proxy allowance even follows from the large-branch mass
threshold alone, without a separate lower bound on the size of a core. -/
theorem Parameters.proxy_of_mass {s Y η rStar c₀ c₁ : ℝ} {K P j : ℕ}
    (h : Parameters s Y η rStar c₀ c₁ K P) (st : StopBounds s K P j rStar c₀ c₁)
    {k : ℝ} (hk : err s ≤ k) : c₀*s/(radius s P j)^2 ≤ k/2 := by
  have hs := h.ambient
  have hy := (le_max_left 1 Y).trans h.loglog
  exact st.proxy k ((div_le_div_of_nonneg_left (by linarith) (by positivity : 0 < (y s)^4)
    (h.mass_scale.trans st.initial_le)).trans hk)

/-- Transfer the stopped expansion to the retired graph's own order. -/
theorem StopBounds.retired_expansion {s rStar c₀ c₁ N : ℝ} {K P j : ℕ}
    (h : StopBounds s K P j rStar c₀ c₁) (hs : 1 ≤ s) (hN : 0 ≤ N) (hNs : N ≤ s) :
    N^(998/1000 : ℝ) ≤ (c₁*s / radius s P j) * (s / (radius s P j)^K) / (2*s) :=
  (rpow_le_rpow hN hNs (by norm_num)).trans
    ((rpow_le_rpow_of_exponent_le hs (by norm_num)).trans h.expansion)

/-- Common pricing lemma. A fee linear in the retired mass `k` is NOT an
error at every level: it is paid with the `k/2` decrease in recursive order. -/
theorem price_ledger {C W μ ν p mass s k : ℝ} (hC : 0 < C) (hk : 0 ≤ k) (hW : 2*W ≤ C)
    (hp : p ≤ W*k + μ*err s) (hm : mass ≤ s-k/2 + ν*err s) :
    p + C*mass ≤ C*s*factor (μ/C + ν) s := by
  calc p + C*mass ≤ (W*k + μ*err s) + C*(s-k/2 + ν*err s) := by gcongr
       _ ≤ C*s + (μ+C*ν)*err s := by linarith only [mul_le_mul_of_nonneg_right hW hk]
       _ = _ := by unfold factor err; field_simp

/-- Small-union branch: just the initial interiors and the peeled cycles are
paid; *no* vertices need be removed from the sparse input. -/
theorem small_branch_price {C A p mass s v k₀ m : ℝ} (h : SparseBounds s 1) (hC : 0 < C)
    (hA : 0 ≤ A) (hk : k₀ ≤ err s) (hv : v ≤ s) (he : m ≤ m₀ s)
    (hp : p ≤ A*k₀ + m / ((q s : ℝ)+1)) (hm : mass ≤ v + 8*s*q s / b s) :
    p + C*mass ≤ C*s*factor ((A+1)/C + 1) s := by
  apply price_ledger (k := 0) (W := 0) hC le_rfl (by linarith)
  · have hf := (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (q s : ℝ)+1)).trans h.cycle_fee
    linarith only [hp, hf, mul_le_mul_of_nonneg_left hk hA]
  · linarith only [hm, hv, h.duplication]

/-- Stop branch: price *all* of the cleanup order, but only subtract `k`
minus proxies from the sparse order. In particular, high exterior vertices
need not be subtracted a second time. -/
theorem large_branch_price {C U M p mass s v k proxies retired m : ℝ} (h : SparseBounds s 1)
    (hC : 0 < C) (hW : 2*(1/2 + U*(1+M)) ≤ C) (hU : 0 ≤ U) (hk : 0 ≤ k)
    (hproxy : proxies ≤ k/2) (hv : v ≤ s-k+proxies) (hr : retired ≤ (1+M)*k)
    (he : m ≤ m₀ s) (hp : p ≤ U*retired + proxies + m / ((q s : ℝ)+1))
    (hm : mass ≤ v + 8*s*q s / b s) : p + C*mass ≤ C*s*factor (1/C + 1) s := by
  apply price_ledger hC hk hW
  · have hf := (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (q s : ℝ)+1)).trans h.cycle_fee
    linarith only [hp, hf, hproxy, mul_le_mul_of_nonneg_left hr hU]
  · linarith only [hm, hv, hproxy, h.duplication]

end
end EG.Scales
