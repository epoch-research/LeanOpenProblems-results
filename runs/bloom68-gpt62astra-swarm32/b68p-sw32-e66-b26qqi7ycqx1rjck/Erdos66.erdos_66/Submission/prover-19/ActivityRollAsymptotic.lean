import Submission.ActivityRoll

/-!
# Eventual Bernoulli activity on whole stages and pairs of adjacent stages

`StageReserve` contains only stage-indexed schedule tests. A profile asymptotic to a
positive multiple of `shape` need not be nonnegative at the finitely many small inputs.
`StageReserve.eventually_stage` gives exact (not asymptotic) unclamping on every realized
key and an exponential cap on *every* key of the stage. `StageActivity.weight_eq`
identifies the marginal on the entire physical interval, including holes. The near bound
uses the smaller of the two reserves: no monotonicity of the reserve is assumed.
-/

namespace Erdos66.Roll.Activity
open Filter Real Erdos66.MacroActivity
open scoped Topology

variable {c : Chart} {ρ : ℕ → ℝ} {R : ℕ → ℝ} {B v : ℝ}

/-- The frozen base cannot leave its stage downwards: the period divides the lower endpoint. -/
theorem place_le_pointBase {a : ℕ} (ha : 0 < a) : c.place (c.stage a) ≤ pointBase c a := by
  let i := c.stage a
  have hd : period c i ∣ c.place i := c.place_dvd (c.hhi i)
  change c.place i ≤ a / period c i * period c i
  calc c.place i = c.place i / period c i * period c i := (Nat.div_mul_cancel hd).symm
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_le_div_right (c.place_stage_le ha))

/-- Exponential reserve implies stage-relative period decay. -/
theorem period_place_ratio_of_reserve (hR : Tendsto R atTop atTop)
    (hper : ∀ᶠ i in atTop, (period c i : ℝ) ≤ (c.place i : ℝ) * exp (-R i)) :
    Tendsto (fun i ↦ (period c i : ℝ) / c.place i) atTop (𝓝 0) := by
  have he : Tendsto (fun i ↦ exp (-R i)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp hR
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' he
  · filter_upwards with i; positivity
  · filter_upwards [hper] with i hi
    exact (div_le_iff₀ (by exact_mod_cast c.place_pos i)).2 (by simpa only [mul_comm] using hi)

/-- All input tests are eventual in the *stage*, independent of the key or target. -/
structure StageReserve (c : Chart) (R : ℕ → ℝ) (B : ℝ) : Prop where
  grows : Tendsto R atTop atTop
  period_le : ∀ᶠ i in atTop, (period c i : ℝ) ≤ (c.place i : ℝ) * exp (-R i)
  live_count : ∀ᶠ i in atTop, ∀ j ∈ c.active i, (c.slot j).r ≤ (live (c.slot j)).card ^ 2
  overhead : ∀ᶠ i in atTop, 2 * B * √(log (c.place (i+1))) ≤ exp (R i / 8)

theorem StageReserve.period_ratio (h : StageReserve c R B) :
    Tendsto (fun i ↦ (period c i : ℝ) / c.place i) atTop (𝓝 0) :=
  period_place_ratio_of_reserve h.grows h.period_le

/-- A phase may use any profile eventually between zero and `B * shape` for unclamping.
The positive ratio limit is a sufficient condition, with any fixed `B > v`. -/
theorem eventually_profile_bounds (hv : 0 < v) (hB : v < B)
    (hρ : Tendsto (fun a ↦ ρ a / shape a) atTop (𝓝 v)) :
    ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ B * shape a := by
  filter_upwards [hρ.eventually_const_lt hv, hρ.eventually_lt_const hB,
    eventually_gt_atTop (1 : ℕ)] with a hpos hlt ha
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hs : 0 < shape a := sqrt_pos.2 (div_pos (log_pos ha') (by positivity))
  exact ⟨(div_pos_iff_of_pos_right hs).1 hpos, ((div_lt_iff₀ hs).1 hlt).le⟩

/-- A stage certificate. The bound applies even to ambient keys with empty fibers; only
realized keys are asserted to agree with the unclamped rate. -/
structure StageActivity (c : Chart) (ρ R : ℕ → ℝ) (i : ℕ) : Prop where
  prob_le : ∀ k : Key, k.i = i → prob c ρ k ≤ exp (-R i / 4)
  unclamped : ∀ {k : Key} {a : ℕ}, c.inFiber k a → k.i = i → prob c ρ k = raw c ρ k

/-- The exact factorization holds everywhere in the stage, not just on valid digits. -/
theorem StageActivity.weight_eq {i a : ℕ} (hs : StageActivity c ρ R i)
    (hlo : c.place i ≤ a) (hhi : a < c.place (i+1)) :
    pointWeight c ρ a = ρ (pointBase c a) * mask c i a := by
  have ha : 0 < a := (c.place_pos i).trans_le hlo
  have hi := (c.stage_eq_iff ha).2 ⟨hlo,hhi⟩
  rw [← hi]
  apply pointWeight_eq ha
  intro k hk
  rw [← hs.unclamped hk ((c.stage_of_mem_fiber hk).symm.trans hi)]
  exact prob_mem_Icc ..

/-- Version for maps of `keyAt` on the support, e.g. a physical near-mean adapter. -/
theorem StageActivity.prob_keyAt {a : ℕ} (hs : StageActivity c ρ R (c.stage a))
    (ha : c.support a) : prob c ρ (c.keyAt (c.stage a) a) =
      ρ (pointBase c a) / density c (c.stage a) := by
  have hk : c.inFiber (c.keyAt (c.stage a) a) a := c.key_eq_some.2 ⟨ha,rfl⟩
  rw [hs.unclamped hk rfl, raw, period_mul_top_eq hk]; rfl

/-- Main stage estimate with just an eventual pointwise profile majorant. The threshold
for the majorant is uniform in the stage since `place i ≤ pointBase c a` there. -/
theorem StageReserve.eventually_stage_of_profile (h : StageReserve c R B) (hB : 0 ≤ B)
    (hρ : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ B * shape a) :
    ∀ᶠ i in atTop, StageActivity c ρ R i := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hρ
  have hhalf := h.period_ratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [h.period_le, h.live_count, h.overhead, h.grows.eventually_ge_atTop 0,
    hhalf, eventually_ge_atTop M] with i hper hcnt hov hR hh hMi
  have hpi : (0 : ℝ) < c.place i := by exact_mod_cast c.place_pos i
  have ht := (div_lt_iff₀ hpi).1 hh
  have htwo : 2 * period c i ≤ c.place i := by
    exact_mod_cast (show 2 * (period c i : ℝ) ≤ c.place i by linarith)
  have hbnd (k : Key) (hk : k.i = i) (a : ℕ) (hf : c.inFiber k a) :
      raw c ρ k ∈ Set.Icc 0 (exp (-R i / 4)) := by
    have ha := (c.key_eq_some.1 hf).1.1
    have hi := (c.stage_of_mem_fiber hf).trans hk
    obtain ⟨hlo,hhi⟩ := (c.stage_eq_iff ha).1 hi
    have hbase : c.place i ≤ pointBase c a := hi ▸ place_le_pointBase (c := c) ha
    obtain ⟨hb0,hb⟩ := hM _ ((hMi.trans (c.strictMono_place.id_le i)).trans hbase)
    constructor
    · rw [raw, period_mul_top_eq hf]; exact div_nonneg hb0 (density_nonneg ..)
    · rw [raw_fiber hf ρ, hk]
      apply intensity_le_reserve (period_pos c i) (htwo.trans hlo)
        (inv_nonneg.2 (density_nonneg ..)) hB (R := R i)
      · simpa only [pointBase, hi] using hb
      · exact hper.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (exp_pos _).le)
      · exact (inv_density_le_sqrt_period hcnt).trans <|
          le_mul_of_one_le_right (sqrt_nonneg _) (one_le_exp (by linarith))
      · exact (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (log_le_log (by exact_mod_cast ha) (by exact_mod_cast hhi.le)))
          (by positivity)).trans hov
  have he : exp (-R i / 4) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hu {k : Key} {a : ℕ} (hf : c.inFiber k a) (hk : k.i = i) : prob c ρ k = raw c ρ k := by
    have hb := hbnd k hk a hf
    exact prob_eq_raw ⟨a,hf⟩ hb.1 (hb.2.trans he)
  refine ⟨?_, hu⟩
  intro k hk
  by_cases hr : ∃ a, c.inFiber k a
  · obtain ⟨a,ha⟩ := hr
    rw [hu ha hk]; exact (hbnd k hk a ha).2
  · simpa [prob, hr] using (exp_pos (-R i / 4)).le

/-- Positive shape-ratio limit discharges both frozen profile bounds. No hypothesis
on any finite prefix of `ρ` is required. -/
theorem StageReserve.eventually_stage (h : StageReserve c R B) (hv : 0 < v) (hB : v < B)
    (hρ : Tendsto (fun a ↦ ρ a / shape a) atTop (𝓝 v)) :
    ∀ᶠ i in atTop, StageActivity c ρ R i :=
  h.eventually_stage_of_profile (hv.trans hB).le <|
    (eventually_profile_bounds hv hB hρ).mono fun _ ha ↦ ⟨ha.1.le, ha.2⟩

/-- Global singleton version, with the exact on-support equation in `keyAt` form. -/
theorem eventually_point_of_stage (hs : ∀ᶠ i in atTop, StageActivity c ρ R i) :
    ∀ᶠ a in atTop,
      pointWeight c ρ a = ρ (pointBase c a) * mask c (c.stage a) a ∧
      (c.support a → prob c ρ (c.keyAt (c.stage a) a) = ρ (pointBase c a) / density c (c.stage a)) ∧
      ∀ k, c.inFiber k a → prob c ρ k ≤ exp (-R (c.stage a) / 4) := by
  filter_upwards [c.tendsto_stage.eventually hs, eventually_gt_atTop (0 : ℕ)] with a h ha
  exact ⟨h.weight_eq (c.place_stage_le ha) (c.lt_place_succ_stage a), h.prob_keyAt,
    fun k hk ↦ h.prob_le k (c.stage_of_mem_fiber hk).symm⟩

/-- The same parameter with the codomain expected by a Bernoulli product law. -/
noncomputable def unitProb (c : Chart) (ρ : ℕ → ℝ) (k : Key) : unitInterval :=
  ⟨prob c ρ k, prob_mem_Icc c ρ k⟩

@[simp] theorem coe_unitProb (c : Chart) (ρ : ℕ → ℝ) (k : Key) :
    (unitProb c ρ k : ℝ) = prob c ρ k := rfl

/-- Common reserve for the entire near band `[place (i-1), place (i+1))`. -/
def nearReserve (R : ℕ → ℝ) (i : ℕ) : ℝ := min (R (i-1)) (R i)

theorem nearReserve_tendsto (hR : Tendsto R atTop atTop) : Tendsto (nearReserve R) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(hR.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop b,
    hR.eventually_ge_atTop b] with i h₁ h₂
  exact le_min h₁ h₂

theorem nearCap_tendsto_zero (hR : Tendsto R atTop atTop) :
    Tendsto (fun i ↦ exp (-nearReserve R i / 4)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_div] using tendsto_exp_neg_atTop_nhds_zero.comp
    ((nearReserve_tendsto hR).atTop_div_const (by norm_num : (0:ℝ) < 4))

/-- One `pmax` for every key of either near stage, even if not realized. -/
theorem eventually_near_prob_of_stage (hs : ∀ᶠ i in atTop, StageActivity c ρ R i) :
    ∀ᶠ i in atTop, ∀ k : Key, k.i = i-1 ∨ k.i = i → prob c ρ k ≤ exp (-nearReserve R i / 4) := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually hs, hs] with i hprev hnow k hk
  rcases hk with hk | hk
  · refine (hprev.prob_le k hk).trans (exp_le_exp.2 ?_)
    have := min_le_left (R (i-1)) (R i); unfold nearReserve; linarith
  · refine (hnow.prob_le k hk).trans (exp_le_exp.2 ?_)
    have := min_le_right (R (i-1)) (R i); unfold nearReserve; linarith

private theorem stage_near {a i : ℕ} (hlo : c.place (i-1) ≤ a) (hhi : a < c.place (i+1)) :
    c.stage a = i-1 ∨ c.stage a = i := by
  have ha := (c.place_pos _).trans_le hlo
  by_cases h : c.place i ≤ a
  · exact Or.inr ((c.stage_eq_iff ha).2 ⟨h,hhi⟩)
  · have hi : i ≠ 0 := by rintro rfl; exact h hlo
    have he : i - 1 + 1 = i := by omega
    exact Or.inl ((c.stage_eq_iff ha).2 ⟨hlo, by rw [he]; exact lt_of_not_ge h⟩)

/-- Simultaneously for **every** near argument of a target and every key on the two
near stages. The error threshold is chosen once per tolerance, not once per argument. -/
theorem StageReserve.eventually_near (h : StageReserve c R B) (hv : 0 < v) (hB : v < B)
    (hρ : Tendsto (fun a ↦ ρ a / shape a) atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ k : Key, k.i = c.stage n-1 ∨ k.i = c.stage n →
        prob c ρ k ≤ exp (-nearReserve R (c.stage n) / 4)) ∧
      ∀ a ∈ Set.Ico (c.place (c.stage n-1)) (c.place (c.stage n+1)),
        pointWeight c ρ a = ρ (pointBase c a) * mask c (c.stage a) a ∧
        |ρ (pointBase c a) / ρ a - 1| < ε ∧
        pointWeight c ρ a ≤ exp (-nearReserve R (c.stage n) / 4) := by
  have hs := h.eventually_stage hv hB hρ
  have hr := (Metric.tendsto_nhds.1 (pointBase_ratio h.period_ratio hv.ne' hρ)) ε hε
  filter_upwards [c.tendsto_stage.eventually (eventually_near_prob_of_stage hs),
    near_everywhere (c := c) (eventually_point_of_stage hs), near_everywhere (c := c) hr]
    with n hcap hw hratio
  refine ⟨hcap, ?_⟩
  intro a ha
  refine ⟨(hw a ha.1).1, by simpa only [Real.dist_eq] using hratio a ha.1, ?_⟩
  cases hk : c.key a with
  | none => simpa only [pointWeight, hk, Option.elim_none] using (exp_pos (-nearReserve R (c.stage n) / 4)).le
  | some k =>
    have hki : k.i = c.stage n-1 ∨ k.i = c.stage n := c.stage_of_mem_fiber hk ▸ stage_near ha.1 ha.2
    simpa only [pointWeight, hk, Option.elim_some] using hcap k hki

/-- Relative error against the *unfrozen* masked profile, uniformly on the near tail.
This division-free estimate remains meaningful at holes (both weights vanish there). -/
theorem StageReserve.eventually_near_weight_error (h : StageReserve c R B)
    (hv : 0 < v) (hB : v < B) (hρ : Tendsto (fun a ↦ ρ a / shape a) atTop (𝓝 v))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≥ c.place (c.stage n-1),
      |pointWeight c ρ a - ρ a * mask c (c.stage a) a| ≤ ε * (ρ a * mask c (c.stage a) a) := by
  apply near_everywhere
  have hr := Metric.tendsto_nhds.1 (pointBase_ratio h.period_ratio hv.ne' hρ) ε hε
  filter_upwards [eventually_point_of_stage (h.eventually_stage hv hB hρ),
    eventually_profile_bounds hv hB hρ, hr] with a hpt hp hclose
  have hm : 0 ≤ mask c (c.stage a) a := by
    classical
    unfold mask
    split_ifs <;> first | exact inv_nonneg.2 (density_nonneg ..) | exact le_rfl
  have hw := mul_nonneg hp.1.le hm
  have he : ρ (pointBase c a) * mask c (c.stage a) a - ρ a * mask c (c.stage a) a =
      (ρ (pointBase c a) / ρ a - 1) * (ρ a * mask c (c.stage a) a) := by
    field_simp [hp.1.ne']
  rw [hpt.1, he, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using hclose.le) hw

end Erdos66.Roll.Activity
