import Submission.Schedule

/-! Dyadic localization for the prefix geometry. `site (2*N)` is the reference
site for all the integers in the upper power range of `[1, 2*N]`. -/

namespace Erdos66.Schedule.Geometry

open Filter Asymptotics
open scoped Topology

variable {C : ℝ} (G : Geometry C)

/-- Logarithmic brackets for the site of a positive integer. -/
lemma site_log_bracket {n : ℕ} (hn : 1 ≤ n) :
    G.L (G.site n) ≤ Real.log n ∧ Real.log n < G.L (G.site n + 1) := by
  constructor
  · exact Real.log_le_log (by exact_mod_cast period_pos (fun j ↦ (G.prime j).two_le) _)
      (by exact_mod_cast G.site_spec hn)
  · exact Real.log_lt_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast G.site_lt_next n)

lemma dyadic_site_tendsto : Tendsto (fun N : ℕ ↦ G.site (2*N)) atTop atTop := by
  have h : Tendsto (fun N : ℕ ↦ 2*N) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) tendsto_id
  exact G.site_tendsto.comp h

private lemma dyadic_site_log_le {N : ℕ} (hN : 1 ≤ N) :
    G.L (G.site (2*N)) ≤ Real.log 2 + Real.log N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simpa only [Nat.cast_mul, Nat.cast_two, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNR.ne']
    using (G.site_log_bracket (n := 2*N) (by omega)).1

/-- The last prefix below `2*N` has asymptotically the full log size of `N`.
This only uses the upper step and divergence of the epoch, not the budget. -/
theorem log_div_L_dyadic_site_tendsto :
    Tendsto (fun N : ℕ ↦ Real.log N / G.L (G.site (2*N))) atTop (𝓝 1) := by
  let J := fun N : ℕ ↦ G.site (2*N)
  have hJ : Tendsto J atTop atTop := G.dyadic_site_tendsto
  have hm : Tendsto (fun N ↦ (G.e (J N) : ℝ) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (G.grow_e.comp hJ)).atTop_add
      (tendsto_const_nhds (x := 1))
  have hlo : Tendsto (fun N ↦ 1 - Real.log 2 / G.L (J N)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using ((G.L_tendsto.comp hJ).const_div_atTop (Real.log 2)).const_sub 1
  have hhi : Tendsto (fun N ↦ 1 + 2*C / (G.e (J N) + 1 : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hm.const_div_atTop (2*C)).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 1, hJ.eventually_ge_atTop 1] with N hN hj
    have hL : 0 < G.L (J N) := G.L_pos hj
    rw [le_div_iff₀ hL, sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']
    have hd : G.L (J N) ≤ Real.log 2 + Real.log N := G.dyadic_site_log_le hN
    linarith only [hd]
  · filter_upwards [eventually_ge_atTop 1, hJ.eventually_ge_atTop 1,
      hJ.eventually G.upper_step] with N hN hj hs
    apply (div_le_iff₀ (G.L_pos hj)).mpr
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hd : Real.log N ≤ Real.log ((2*N : ℕ) : ℝ) :=
      Real.log_le_log hn (by exact_mod_cast (show N ≤ 2*N by omega))
    exact (hd.trans (G.site_log_bracket (n := 2*N) (by omega)).2.le).trans hs

/-- The same dyadic scale comparison in the opposite orientation. -/
theorem L_dyadic_site_div_log_tendsto :
    Tendsto (fun N : ℕ ↦ G.L (G.site (2*N)) / Real.log N) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using G.log_div_L_dyadic_site_tendsto.inv₀ one_ne_zero

private lemma sq_le_growthBudget (j : ℕ) : (G.e j + 1)^2 ≤ G.growthBudget j :=
  (Nat.pow_le_pow_right (by omega : 0 < G.e j + 1) (by decide : 2 ≤ 4)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

/-- The loss of `log 2` in passing from `2*N` to `N` fits inside one near-width. -/
private lemma log_two_le_κ_mul_L (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j in atTop, Real.log 2 ≤ G.κ j * G.L j := by
  filter_upwards [hB] with j hb
  have he : G.e j + 1 ≤ j :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < G.e j + 1)).trans
      (by simpa only [pow_two] using (G.sq_le_growthBudget j).trans hb)
  have hm : (G.e j : ℝ) + 1 ≤ G.L j := (by exact_mod_cast he : (G.e j : ℝ) + 1 ≤ j).trans (G.le_L j)
  calc
    Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ G.rate 1 j * G.L j := by
      rw [G.e_rate_one, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact hm
    _ ≤ _ := mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num : 3/4 ≤ (1 : ℝ)) j)
      (G.L_nonneg j)

/-- Above half the index, the one-step overshoot is smaller than one near-width
of the reference epoch. -/
lemma upper_step_on_half (hC : 0 ≤ C) : ∀ᶠ j in atTop, ∀ i : ℕ, j/2 ≤ i →
    G.L (i+1) ≤ (1 + G.κ j) * G.L i := by
  have hsmall : ∀ᶠ j in atTop, 4*C / (G.e j + 1 : ℝ) ≤ G.κ j := by
    have ht := (G.rate_tendsto (s := 1-3/4) (by norm_num)).const_mul (4*C)
    filter_upwards [ht.eventually_le_const (by simp : 4*C*0 < 1)] with j hj
    rw [← G.rate_ratio 1 (3/4) j, ← mul_div_assoc,
      div_le_iff₀ (G.rate_pos (3/4) j), one_mul, G.e_rate_one] at hj
    calc 4*C / (G.e j + 1 : ℝ) = 4*C*(1 / (G.e j + 1 : ℝ)) := by ring
         _ ≤ _ := hj
  obtain ⟨K, hK⟩ := eventually_atTop.mp G.upper_step
  filter_upwards [hsmall, eventually_ge_atTop (2*K)] with j hs hj
  intro i hi
  have he : (G.e j : ℝ) ≤ (G.e i : ℝ) + 1 := by
    exact_mod_cast (G.half_e j).trans (Nat.succ_le_succ (G.mono_e hi))
  have hm : (G.e j : ℝ) + 1 ≤ 2*((G.e i : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (G.e i)]
  have hc : 2*C / (G.e i + 1 : ℝ) ≤ 4*C / (G.e j + 1 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*C)]
  exact (hK i (by omega)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) (hc.trans hs)) (G.L_nonneg i))

/-- Uniform localization of every eligible integer, including its half-index
and epoch comparisons. The estimates are simultaneous in `x`, not merely
eventual along one choice of `x = x N`. -/
theorem dyadic_site_locate_with_level (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N : ℕ in atTop, let J := G.site (2*N)
      ∀ x : ℕ, x ≤ 2*N → (N : ℝ) ^ (1-G.κ J) ≤ (x : ℝ) →
        let i := G.site x
        i ≤ J ∧ J/2 ≤ i ∧ G.e J ≤ G.e i + 1 ∧ (1-4*G.κ J)*G.L J ≤ G.L i := by
  have hhalf : ∀ᶠ j in atTop, G.L (j/2) ≤ (1/2 : ℝ)*G.L j := by
    filter_upwards [G.both_brackets hC hB,
      (G.rate_tendsto (s := 1/4) (by norm_num)).eventually_le_const (by norm_num : (0 : ℝ) < 1/2)]
      with j hb hf
    exact ((G.strictMono_L.monotone hb.1).trans hb.2.2.1).trans
      (mul_le_mul_of_nonneg_right hf (G.L_nonneg j))
  have hk : ∀ᶠ j in atTop, G.κ j ≤ 1/4 :=
    (G.rate_tendsto (s := 3/4) (by norm_num)).eventually_le_const (by norm_num)
  have hJ := G.dyadic_site_tendsto
  filter_upwards [eventually_ge_atTop 1, hJ.eventually (G.log_two_le_κ_mul_L hB),
    hJ.eventually hhalf, hJ.eventually hk, hJ.eventually (G.upper_step_on_half hC)]
    with N hN htwo hhalf hk hs
  intro J x hx hpow i
  change (N : ℝ) ^ (1 - G.κ J) ≤ (x : ℝ) at hpow
  change Real.log 2 ≤ G.κ J * G.L J at htwo
  change G.κ J ≤ 1/4 at hk
  have hd : G.L J ≤ Real.log 2 + Real.log N := G.dyadic_site_log_le hN
  have hNlog : (1-G.κ J)*G.L J ≤ Real.log N := by linarith only [htwo, hd]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp := Real.rpow_pos_of_pos hn (1-G.κ J)
  have hlog := Real.log_le_log hp hpow
  rw [Real.log_rpow hn] at hlog
  have hlog' : (1-2*G.κ J)*G.L J ≤ Real.log x := calc
    _ ≤ ((1-G.κ J)*(1-G.κ J))*G.L J :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (G.κ J)]) (G.L_nonneg J)
    _ = (1-G.κ J)*((1-G.κ J)*G.L J) := mul_assoc ..
    _ ≤ (1-G.κ J)*Real.log N := mul_le_mul_of_nonneg_left hNlog (by linarith only [hk])
    _ ≤ Real.log x := hlog
  have hxpos : 0 < x := by exact_mod_cast hp.trans_le hpow
  have hxnext : Real.log x < G.L (i+1) := (G.site_log_bracket hxpos).2
  have hhalf_log : G.L (J/2) ≤ Real.log x := hhalf.trans <|
    (mul_le_mul_of_nonneg_right (by linarith only [hk] : (1/2 : ℝ) ≤ 1 - 2*G.κ J)
      (G.L_nonneg J)).trans hlog'
  have hi : J/2 ≤ i := Nat.le_of_lt_succ (G.strictMono_L.lt_iff_lt.mp (hhalf_log.trans_lt hxnext))
  have hij : i ≤ J := G.site_mono hx
  have hupper : Real.log x ≤ (1+G.κ J)*G.L i := hxnext.le.trans (hs i hi)
  have hκ : 0 ≤ G.κ J := (G.rate_pos _ _).le
  refine ⟨hij, hi, (G.half_e J).trans (Nat.succ_le_succ (G.mono_e hi)), ?_⟩
  linarith only [hupper, hlog', mul_le_mul_of_nonneg_left (G.strictMono_L.monotone hij) hκ,
    mul_nonneg hκ (G.L_nonneg J)]

/-- Uniform near-range bound in the form used by the rate estimate. -/
theorem dyadic_site_locate (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ N : ℕ in atTop, let J := G.site (2*N)
      ∀ x : ℕ, x ≤ 2*N → (N : ℝ) ^ (1-G.κ J) ≤ (x : ℝ) →
        let i := G.site x
        i ≤ J ∧ (1-4*G.κ J)*G.L J ≤ G.L i := by
  filter_upwards [G.dyadic_site_locate_with_level hC hB] with N h
  intro J x hx hpow
  exact ⟨(h x hx hpow).1, (h x hx hpow).2.2.2⟩

/-- The logarithmic cost of naming the index is negligible already at the low cut
scale. The budget gives `(e j + 1)^2 ≤ j`, so that `sqrt (j+1)` is bounded by
`2 * f j * L j` eventually. -/
theorem log_succ_isLittleO_f_mul_L (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    (fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) =o[atTop] (fun j ↦ G.f j * G.L j) := by
  have ht : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := 1))
  have hlog : (fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) =o[atTop]
      (fun j ↦ Real.sqrt ((j : ℝ) + 1)) := by
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp_tendsto ht
  apply hlog.trans_isBigO
  apply IsBigO.of_bound 2
  filter_upwards [hB, eventually_ge_atTop 1] with j hb hj
  have hm : ((G.e j : ℝ) + 1)^2 ≤ (j : ℝ) := by
    exact_mod_cast (G.sq_le_growthBudget j).trans hb
  have hroot : (G.e j : ℝ) + 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
    Real.le_sqrt_of_sq_le (by linarith only [hm])
  have hmul : Real.sqrt ((j : ℝ) + 1) * ((G.e j : ℝ) + 1) ≤ 2 * G.L j := calc
    _ ≤ Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = (j : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    _ ≤ _ := by linarith only [G.le_L j, (by exact_mod_cast hj : (1 : ℝ) ≤ j)]
  have hrate : G.rate 1 j * G.L j ≤ G.f j * G.L j :=
    mul_le_mul_of_nonneg_right (G.rate_antitone_exp (by norm_num : 1/4 ≤ (1 : ℝ)) j) (G.L_nonneg j)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
    (mul_nonneg (G.rate_pos (1/4) j).le (G.L_nonneg j))]
  calc
    Real.sqrt ((j : ℝ) + 1) ≤ 2 * G.L j / (G.e j + 1 : ℝ) := (le_div_iff₀ (by positivity)).mpr hmul
    _ = 2 * (G.rate 1 j * G.L j) := by rw [G.e_rate_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (by norm_num)

/-- Index overhead along the dyadic site map. -/
theorem log_dyadic_site_succ_isLittleO (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    (fun N : ℕ ↦ Real.log ((G.site (2*N) : ℝ) + 1)) =o[atTop]
      (fun N ↦ G.f (G.site (2*N)) * G.L (G.site (2*N))) :=
  (G.log_succ_isLittleO_f_mul_L hB).comp_tendsto G.dyadic_site_tendsto

/-- Quotient form of the dyadic little-o estimate. -/
theorem log_dyadic_site_succ_div_f_mul_L_tendsto (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    Tendsto (fun N : ℕ ↦ let J := G.site (2*N)
      Real.log ((J : ℝ) + 1) / (G.f J * G.L J)) atTop (𝓝 0) :=
  (G.log_dyadic_site_succ_isLittleO hB).tendsto_div_nhds_zero

end Erdos66.Schedule.Geometry
