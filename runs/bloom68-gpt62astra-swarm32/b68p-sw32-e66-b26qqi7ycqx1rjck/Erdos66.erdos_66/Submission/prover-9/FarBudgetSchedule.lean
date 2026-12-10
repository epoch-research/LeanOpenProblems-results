import Submission.FarBounds
import Submission.ChosenScalar11
import Submission.ChartLimit

/-! # Physical far moments on the repeated-radix schedule

The log scale is the log of the *left* endpoint of the target window,
not an assumed estimate for `log n`. All mass estimates here are for
`log (c.slot j).r`, including the slot immediately preceding a block start.
-/

namespace Erdos66.Roll.FarBudgetSchedule

open Filter Finset Real
open scoped Topology

noncomputable section

/-- Definitionally the scale `Chart.scale` of `Submission.ChartLimit`. -/
abbrev L (c : Chart) (k : ℕ) : ℝ := c.scale k

abbrev slotMass (c : Chart) (j : ℕ) : ℝ := log ((c.slot j).r : ℝ)

/-- The current block's level, as used in the probability exponents. -/
abbrev G (g b : ℕ → ℕ) (k : ℕ) : ℝ := (g (b k) : ℝ)

variable {c : Chart} {g st b : ℕ → ℕ} {A K : ℝ}

theorem L_eq (c : Chart) (k : ℕ) : L c k = Mass.L (slotMass c) k :=
  Mass.log_natProd_eq_L (r := fun j => (c.slot j).r) (fun j _ => (c.slot j).pos)

theorem L_succ (c : Chart) (k : ℕ) : L c (k+1) = L c k + slotMass c k := by
  simp only [L_eq, Mass.L, sum_range_succ]

theorem L_top (c : Chart) : Tendsto (L c) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.strictMono_place.tendsto_atTop)

theorem G_top (hs : Mass.Schedule g st b) (hg : Tendsto g atTop atTop) :
    Tendsto (G g b) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (hg.comp (BlockIndices.block_tendsto hs))

theorem stage_subpower (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ (L c k)^ε := by
  simpa only [L_eq] using BlockIndices.stage_subpower hs hm hε

theorem G_le_sqrt (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c)) :
    ∀ᶠ k : ℕ in atTop, G g b k ≤ √(L c k) := by
  filter_upwards [eventually_ge_atTop (g 0), stage_subpower hs hm (by norm_num : 0 < (1/4 : ℝ)),
    FarBounds.const_slack (L_top c) (by norm_num : 0 < (1/4 : ℝ)) 2,
    (L_top c).eventually_gt_atTop 0] with k hk hpow htwo hL
  have hbk : b k ≤ k := ((BlockIndices.starts_strict hs).id_le _).trans (BlockIndices.block_interval hs k).1
  have hlin := BlockIndices.level_linear hs (b k)
  have hlev : g (b k) ≤ 2*k := by omega
  calc
    G g b k ≤ 2*(k:ℝ) := by exact_mod_cast hlev
    _ ≤ (L c k)^(1/4:ℝ) * (L c k)^(1/4:ℝ) :=
      mul_le_mul htwo hpow (Nat.cast_nonneg _) (by positivity)
    _ = √(L c k) := by rw [← Real.rpow_add hL, Real.sqrt_eq_rpow]; norm_num

/-- The previous full block dominates the cost of the target slot when
its level exceeds `2*K+1`. This also covers the first slot of a new block. -/
theorem eventually_L_succ_le_two (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    (hg : Tendsto g atTop atTop) : ∀ᶠ k in atTop, L c (k+1) ≤ 2 * L c k := by
  filter_upwards [(BlockIndices.block_tendsto hs).eventually_ge_atTop 1,
    (G_top hs hg).eventually_ge_atTop (2*K+1)] with k hbk hr
  obtain ⟨hlo,hhi⟩ := BlockIndices.block_interval hs k
  have hl := (Mass.L_in_block_bounds hs hm hbk hlo hhi).1
  rw [← L_eq] at hl
  have hp := Mass.w_pos hm.A_pos (b k)
  have hd : 0 ≤ (g (b k):ℝ) - 1 - 2*K := by change 2*K+1 ≤ (g (b k):ℝ) at hr; linarith
  rw [L_succ]
  linarith only [hl, hm.upper k, mul_nonneg hd hp.le]

/-- Uniform upper bound over the target window; its right-endpoint analogue is `eventually_L_succ_le_two`. -/
theorem eventually_log_le_two (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    (hg : Tendsto g atTop atTop) :
    ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)), log n ≤ 2 * L c k := by
  filter_upwards [eventually_L_succ_le_two hs hm hg] with k hk n hn
  have h := mem_Ico.mp hn
  have hn0 := (c.place_pos _).trans_le h.1
  exact (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast h.2.le)).trans hk

/-- Dropping only the last slot saves at least `L/(4*K*g)` in log scale.
`Mass.L_recent_bounds` handles the transition to the next dyadic weight. -/
theorem log_gap (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    {k : ℕ} (hk : 1 ≤ k) :
    (1/(4*K)) * (L c k / G g b k) ≤ L c k - L c (k-1) := by
  obtain ⟨hlo,hhi⟩ := BlockIndices.block_interval hs k
  have hf := (Mass.L_recent_bounds hs hm (C := 1) (hs.g_pos _) hlo hhi hk).1
  have hu := Mass.L_le_two_blocks hs hm hhi.le
  simp only [Nat.cast_one, one_mul, ← L_eq] at hf
  rw [← L_eq] at hu
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hm.one_le_K
  have hg : 0 < G g b k := by exact_mod_cast hs.g_pos (b k)
  have hdiv : L c k / G g b k ≤ 2*K*Mass.w A (b k) := (div_le_iff₀ hg).mpr (by
    change L c k ≤ 2*K*Mass.w A (b k)*(g (b k):ℝ)
    linarith only [hu])
  calc
    _ ≤ (1/(4*K)) * (2*K*Mass.w A (b k)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = Mass.w A (b k) / 2 := by field_simp; ring
    _ ≤ _ := hf

/-- A positive slot delay suffices for *both* possible active periods:
they are no later than the place already covered by the one-slot estimate. -/
theorem gap (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    {C : ℕ} (hC : 1 ≤ C) (hhi : ∀ j, c.hi j = j-C) {k n : ℕ} (hk : 1 ≤ k) (hn : c.place k ≤ n) :
    (c.place (k-1):ℝ) ≤ n * exp (-((1/(4*K)) * (L c k / G g b k))) ∧
      ∀ j ∈ FarSlices.recent k, (c.place (c.hi j):ℝ) ≤ n * exp (-((1/(4*K)) * (L c k / G g b k))) := by
  set R := (1/(4*K)) * (L c k / G g b k)
  have hg : R ≤ L c k - L c (k-1) := log_gap hs hm hk
  have he := Real.exp_le_exp.mpr (show L c (k-1) ≤ L c k + -R by linarith)
  dsimp only [L, Chart.scale] at he
  rw [Real.exp_add, Real.exp_log (by exact_mod_cast c.place_pos (k-1)),
    Real.exp_log (by exact_mod_cast c.place_pos k)] at he
  have hbase := he.trans (mul_le_mul_of_nonneg_right (show (c.place k:ℝ) ≤ n by exact_mod_cast hn) (exp_pos _).le)
  refine ⟨hbase, fun j hj => ?_⟩
  have hjk : j ≤ k := by simp only [FarSlices.recent, mem_insert, mem_singleton] at hj; omega
  have hj' : c.hi j ≤ k-1 := by rw [hhi]; omega
  exact (show (c.place (c.hi j):ℝ) ≤ c.place (k-1) by exact_mod_cast c.strictMono_place.monotone hj').trans hbase

/-- The supplied subpower estimate is the only structural input. The stage
count and the bound on the current level come from the actual schedule. -/
theorem budget (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    {X : ℕ → ℝ} (hcost : ∀ᶠ k in atTop, X k ≤ (L c k)^(1/40:ℝ)) :
    FarBounds.Budget (L c) (G g b) X where
  Ltop := L_top c
  gpos := Eventually.of_forall fun k => by exact_mod_cast hs.g_pos (b k)
  g_le := G_le_sqrt hs hm
  stage := stage_subpower hs hm (by norm_num)
  cost := hcost

/-- Direct application of the post-slab physical moment theorem. In
particular `K=22` gives the universal gap constant `1/88` and the
universal final exponent coefficient `1/352`. -/
theorem moments (hs : Mass.Schedule g st b) (hm : Mass.Bounds b A K (slotMass c))
    (hg : Tendsto g atTop atTop) {C : ℕ} (hC : 1 ≤ C) (hhi : ∀ j, c.hi j = j-C)
    {X : ℕ → ℝ} (hX : ∀ᶠ k in atTop, 0 ≤ X k) (hcost : ∀ᶠ k in atTop, X k ≤ (L c k)^(1/40:ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)),
      FarBounds.Inputs c k n (B * L c k * X k) (B * √(L c k) * X k)) :
    ∀ᶠ k in atTop, ∀ n ∈ Ico (c.place k) (c.place (k+1)),
      FarBounds.Moments c k n (exp (-(((1/(4*K))/4) * (L c k / G g b k)))) ((L c k)^(3/5:ℝ)) := by
  have hK : 0 < K := zero_lt_one.trans_le hm.one_le_K
  apply FarBounds.budget_moments (budget hs hm hcost) hB (by positivity) hX (eventually_log_le_two hs hm hg) _ hrows
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk n hn
  exact gap hs hm hC hhi hk (mem_Ico.mp hn).1


section Funded

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Funding.Chosen D guard err extra floor)

/-- The actual target log is bracketed by the physical probability scale
and twice that scale, uniformly on the *same* f147 window. -/
theorem chosen_log_window (C : ℕ) : ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k,
    (a.chart C).scale k ≤ log n ∧ log n ≤ 2 * (a.chart C).scale k := by
  filter_upwards [eventually_log_le_two a.cal.schedule (a.mass_bounds C) a.cal.grow] with k hk n hn
  exact ⟨(a.chart C).scale_le hn, hk n hn⟩

/-- The cutoff saving is absolute, rather than level- or chart-dependent. -/
theorem chosen_gap {C : ℕ} (hC : 1 ≤ C) {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ (a.chart C).window k) :
    ((a.chart C).place (k-1):ℝ) ≤ n * exp (-((1/88) * ((a.chart C).scale k / (a.level k:ℝ)))) ∧
      ∀ j ∈ FarSlices.recent k, ((a.chart C).place ((a.chart C).hi j):ℝ) ≤
        n * exp (-((1/88) * ((a.chart C).scale k / (a.level k:ℝ)))) := by
  simpa only [L, G, Funding.Chosen.level, show (4*(22:ℝ)) = 88 by norm_num] using
    gap a.cal.schedule (a.mass_bounds C) hC (fun _ => rfl) hk (mem_Ico.mp hn).1

/-- Point of entry when the row constructions already supply a subpower
bound on their cost. No scale, reserve, or counting obligations remain. -/
theorem chosen_moments_of_subpower {C : ℕ} (hC : 1 ≤ C) {X : ℕ → ℝ}
    (hX : ∀ᶠ k in atTop, 0 ≤ X k)
    (hcost : ∀ᶠ k in atTop, X k ≤ ((a.chart C).scale k)^(1/40:ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k,
      FarBounds.Inputs (a.chart C) k n (B * (a.chart C).scale k * X k) (B * √((a.chart C).scale k) * X k)) :
    ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Moments (a.chart C) k n
      (exp (-(1/352:ℝ) * (a.chart C).scale k / a.level k)) (((a.chart C).scale k)^(3/5:ℝ)) := by
  simpa only [L, G, Funding.Chosen.level, Chart.window,
    show (1/(4*(22:ℝ)))/4 = 1/352 by norm_num, mul_div_assoc, ← neg_mul] using
    moments a.cal.schedule (a.mass_bounds C) a.cal.grow hC (fun _ => rfl) hX hcost hB hrows

/-- Structural multiplier from the actual selected physical tiles through `k`. -/
abbrev X (k : ℕ) : ℝ := (a.farXi k : ℝ) ^ (2*D (a.level k)+2)

/-- Charge to be included in the level threshold *before* choosing the chart.
This is exactly the charge in `Chosen.farXi_pow_le_rpow_scale`; there is no
assumption on the structural costs of previously chosen levels. -/
abbrev Charged : Prop := ∀ r,
  (Budget.structuralDelay (fun l => 2*D l+2) (Funding.Chosen.farLevelCost a.K guard) r : ℝ) ≤ extra a.K r

/-- Including the structural charge by `max` discharges the threshold input,
regardless of what other estimates are funded on this same chart. -/
theorem charged_max (other : (ℕ → ℕ) → ℕ → ℝ)
    (u : Funding.Chosen D guard err (fun K r => max (other K r)
      (Budget.structuralDelay (fun l => 2*D l+2) (Funding.Chosen.farLevelCost K guard) r : ℝ)) floor) :
    Charged u := fun _ => le_max_right ..

/-- Pointwise dictionary for the slab counter: a union of *any two past*
active sets costs at most `X a k`; no monotonicity of the raw caps or `D`
and no same-block assumption on `i,j` are needed. -/
theorem union_pow_le_X (C : ℕ) (hd : ∀ r, (r+1)*r ≤ D r) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (a.farXi k : ℝ) ^ (((a.chart C).active i ∪ (a.chart C).active j).card + 1) ≤ X a k := by
  have hw (p : ℕ) (hp : p ≤ k) := (a.card_active_le C p).trans
    ((Nat.mul_le_mul (Nat.succ_le_succ (a.level_mono hp)) (a.level_mono hp)).trans (hd (a.level k)))
  have h := (card_union_le ((a.chart C).active i) ((a.chart C).active j)).trans (Nat.add_le_add (hw _ hi) (hw _ hj))
  apply pow_le_pow_right₀ _ (show ((a.chart C).active i ∪ (a.chart C).active j).card + 1 ≤ 2*D (a.level k)+2 by omega)
  exact_mod_cast (show 1 ≤ a.farXi k from (by decide : 1 ≤ 2).trans (a.two_le_farXi k))

/-- All five fields against the canonical scale and the actual structural multiplier. -/
theorem chosen_budget (C : ℕ) (hcharge : Charged a) :
    FarBounds.Budget (a.chart C).scale (fun k => (a.level k:ℝ)) (X a) :=
  budget a.cal.schedule (a.mass_bounds C) (a.farXi_pow_le_rpow_scale C hcharge (by norm_num))

/-- The only hypotheses after funding and a positive lag are the physical
row bounds. `1/352` is written in the exact `exp (-γ*L/g)` convention of
the fringe probability bound. -/
theorem chosen_moments {C : ℕ} (hC : 1 ≤ C) (hcharge : Charged a) {B : ℝ} (hB : 0 ≤ B)
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Inputs (a.chart C) k n
      (B * (a.chart C).scale k * X a k) (B * √((a.chart C).scale k) * X a k)) :
    ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Moments (a.chart C) k n
      (exp (-(1/352:ℝ) * (a.chart C).scale k / a.level k)) (((a.chart C).scale k)^(3/5:ℝ)) :=
  chosen_moments_of_subpower a hC (Eventually.of_forall fun _ => pow_nonneg (Nat.cast_nonneg _) _)
    (a.farXi_pow_le_rpow_scale C hcharge (by norm_num)) hB hrows

/-- Monotonicity in both row envelopes, including the bracket in the new-key star. -/
theorem inputs_mono {c : Chart} {k n : ℕ} {z t Z T : ℝ} (h : FarBounds.Inputs c k n z t)
    (hz : z ≤ Z) (ht : t ≤ T) : FarBounds.Inputs c k n Z T where
  mean S hS i hi e he j hj := (h.mean S hS i hi e he j hj).trans (mul_le_mul_of_nonneg_right hz (sqrt_nonneg _))
  old S hS u hu i hi j hj := (h.old S hS u hu i hi j hj).trans ht
  new S hS v hv i hi e he j hj := (h.new S hS v hv i hi e he j hj).trans (mul_le_mul_of_nonneg_right ht
    (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

/-- Normalize a single target or upper-window row envelope to the left
endpoint scale. The mean and star may start with different constants. -/
theorem inputs_at_scale {c : Chart} {k n : ℕ} {U Y B₀ B₁ : ℝ} (hU : U ≤ 2 * c.scale k)
    (hY : 0 ≤ Y) (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (h : FarBounds.Inputs c k n (B₀ * U * Y) (B₁ * √U * Y)) :
    FarBounds.Inputs c k n ((2*max B₀ B₁) * c.scale k * Y) ((2*max B₀ B₁) * √(c.scale k) * Y) := by
  have hc := c.scale_nonneg k
  have hroot : √U ≤ 2 * √(c.scale k) := by
    calc
      _ ≤ √(2 * c.scale k) := sqrt_le_sqrt hU
      _ = √2 * √(c.scale k) := sqrt_mul (by norm_num : (0:ℝ) ≤ 2) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr (by norm_num)) (sqrt_nonneg _)
  apply inputs_mono h <;> apply mul_le_mul_of_nonneg_right _ hY
  · calc
      _ ≤ B₀ * (2 * c.scale k) := mul_le_mul_of_nonneg_left hU h₀
      _ ≤ max B₀ B₁ * (2 * c.scale k) := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ B₁ * (2 * √(c.scale k)) := mul_le_mul_of_nonneg_left hroot h₁
      _ ≤ max B₀ B₁ * (2 * √(c.scale k)) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      _ = _ := by ring

/-- Drop-in version when the slab proofs use the *target* logarithm. -/
theorem chosen_moments_log {C : ℕ} (hC : 1 ≤ C) (hcharge : Charged a) {B₀ B₁ : ℝ}
    (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Inputs (a.chart C) k n
      (B₀ * log n * X a k) (B₁ * √(log n) * X a k)) :
    ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Moments (a.chart C) k n
      (exp (-(1/352:ℝ) * (a.chart C).scale k / a.level k)) (((a.chart C).scale k)^(3/5:ℝ)) := by
  apply chosen_moments a hC hcharge (B := 2*max B₀ B₁) (by positivity)
  filter_upwards [chosen_log_window a C, hrows] with k hw hr n hn
  exact inputs_at_scale (hw n hn).2 (pow_nonneg (Nat.cast_nonneg _) _) h₀ h₁ (hr n hn)

end Funded

end
end Erdos66.Roll.FarBudgetSchedule
