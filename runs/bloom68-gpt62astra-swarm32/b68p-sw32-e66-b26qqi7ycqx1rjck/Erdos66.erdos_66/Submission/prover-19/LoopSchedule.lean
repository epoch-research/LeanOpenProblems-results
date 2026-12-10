import Submission.LoopNear
import Submission.TileSection7
import Submission.Physical
import Submission.FundedChart

/-! # The deterministic loop budget on the funded rolling chart

The local costs contain neither the prime size nor the number of refined labels.
The two near windows are charged separately, using the *same* past maximum and
level. In particular, no bound on the number of retired digits enters the product.
-/

namespace Erdos66.NearRows

open Finset Filter Roll

/-- A deterministic budget in the units of `NearRows.loops`. -/
noncomputable def loopBudget (c : Chart) (k : ℕ) (v : ℕ → ℕ) : ℝ :=
  ∑ i ∈ ({k-1,k} : Finset ℕ), 2 * ∏ j ∈ c.active i, (v j : ℝ)

/-- A physical local cost. The constant also works when only a normalized flat
law with error at most one is known. -/
def loopTileCost (t : Tile) : ℕ := 16*t.s^2*t.K^2

/-- Identify the support of the *entire digit*, including both guards. -/
theorem card_digits_le_of_tile (c : Chart) (j : ℕ) (t : Tile)
    (hslot : c.slot j = t.toSlot) {e : ℝ} (hg : t.Good e) :
    #(ChartMean.digits c j) ≤ 2*t.K*t.p*t.s^2 := by
  have hid : ChartMean.digits c j = t.allowedDigits := by
    unfold ChartMean.digits; rw [hslot]; rfl
  rw [hid,t.card_allowedDigits]
  simpa only [mul_right_comm 2 t.p t.K] using Nat.mul_le_mul_right (t.s^2) (t.card_points_le hg)

/-- The existing normalized physical law yields the budget directly. The only
error caps needed are on slots active in the two windows of this stage. -/
theorem loops_le_tileBudget_of_laws (c : Chart) {raw ε θ} (law : ChartMean.Laws c raw ε θ)
    (tile : ℕ → Tile) (slot : ∀ j, c.slot j = (tile j).toSlot) {e : ℕ → ℝ}
    (good : ∀ j, (tile j).Good (e j)) (k n : ℕ)
    (he : ∀ i ∈ ({k-1,k}:Finset ℕ), ∀ j ∈ c.active i, ε j ≤ 1) :
    loops c k n ≤ loopBudget c k (fun j => loopTileCost (tile j)) := by
  have H := loops_le_structural c law k n (fun j => (tile j).p) (fun j => (tile j).s)
    (fun j => (tile j).K) (fun i hi j hj => ⟨he i hi j hj,
      by rw [slot j]; rfl, card_digits_le_of_tile c j (tile j) (slot j) (good j)⟩)
  simpa only [loopBudget,loopTileCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using H

/-- For actual supplied tiles, the absolute physical row cap is available even
without a normalized law or a restriction on its error. -/
theorem loops_le_tileBudget (c : Chart) (tile : ℕ → Tile)
    (slot : ∀ j, c.slot j = (tile j).toSlot) {e : ℕ → ℝ}
    (good : ∀ j, (tile j).Good (e j)) (k n : ℕ) :
    loops c k n ≤ loopBudget c k (fun j => loopTileCost (tile j)) := by
  let U j := 8*(tile j).s^2*(tile j).K^2
  have hU (j : ℕ) (z : ℤ) : #(ChartMean.hits c j z) ≤ U j := by
    let t := tile j
    have hid : ChartMean.hits c j z = t.livePairs z := by
      unfold ChartMean.hits ChartMean.digits; rw [slot j,filter_filter]; rfl
    rw [hid]
    apply (t.fullHit_cap (good j) z).trans
    have hs : t.s+1 ≤ 2*t.s := by have := t.hs; omega
    calc t.s*(t.s+1)*(2*t.K^2) ≤ t.s*(2*t.s)*(2*t.K^2) := by gcongr
         _ ≤ 8*t.s^2*t.K^2 := by ring_nf; omega
  have H := loops_le_prod c k n U (fun _ _ j _ z => hU j z)
  convert H using 1
  apply sum_congr rfl; intro i _; congr 1
  apply prod_congr rfl; intro j _; dsimp [loopTileCost,U]; push_cast; ring

/-- Compress both near windows into one past power, including the case `k=0`
where the two-element stage finset is a singleton. -/
theorem loopBudget_le_past_power (c : Chart) (k : ℕ) (v : ℕ → ℕ) {d : ℕ}
    (hwidth : ∀ i ∈ ({k-1,k}:Finset ℕ), #(c.active i) ≤ d) :
    loopBudget c k v ≤ 4*((max 1 ((range (k+1)).sup v) : ℕ) : ℝ)^d := by
  let X := max 1 ((range (k+1)).sup v)
  have hx : 1 ≤ X := le_max_left ..
  have hw (i : ℕ) (hi : i ∈ ({k-1,k}:Finset ℕ)) :
      (∏ j ∈ c.active i, (v j : ℝ)) ≤ (X:ℝ)^d := by
    have hik : i ≤ k := by simp only [mem_insert,mem_singleton] at hi; omega
    have hle (j : ℕ) (hj : j ∈ c.active i) : v j ≤ X := by
      have hjk := ((mem_Ico.mp hj).2.trans_le (c.hhi i)).le.trans hik
      exact (Finset.le_sup (f:=v) (mem_range.mpr (Nat.lt_succ_of_le hjk))).trans (le_max_right ..)
    exact_mod_cast ((c.active i).prod_le_pow_card v X hle).trans (pow_le_pow_right₀ hx (hwidth i hi))
  have hcard : (({k-1,k}:Finset ℕ).card : ℝ) ≤ 2 := by exact_mod_cast (card_le_two (a:=k-1) (b:=k))
  calc loopBudget c k v ≤ ∑ _i ∈ ({k-1,k}:Finset ℕ), 2*(X:ℝ)^d :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi) (by norm_num)
       _ = (({k-1,k}:Finset ℕ).card : ℝ)*(2*(X:ℝ)^d) := by simp only [sum_const,nsmul_eq_mul]
       _ ≤ 2*(2*(X:ℝ)^d) := mul_le_mul_of_nonneg_right hcard (by positivity)
       _ = _ := by ring

/-- Apply the funded *level* delay, not an assumed bound on physical loops. -/
theorem loopBudget_le_root (c : Chart) {g st b dim cap v : ℕ → ℕ}
    (hs : Mass.Schedule g st b) (k : ℕ) {L : ℝ}
    (hc : ∀ j ≤ k, v j ≤ cap (g (b j)))
    (hw : ∀ i ∈ ({k-1,k}:Finset ℕ), #(c.active i) ≤ dim (g (b k)))
    (hL : (Budget.structuralDelay dim cap (g (b k)) : ℝ) ≤ L) :
    loopBudget c k v ≤ 4*L^(((g (b k):ℝ)+1)⁻¹) :=
  (loopBudget_le_past_power c k v hw).trans <|
    mul_le_mul_of_nonneg_left (BlockBudget.past_power_le_root hs hc hL) (by norm_num)

/-- The common far/near structural charge: the far span pays `2*D+2`
positions at cost `16*(K+1)^2*s^2`. No extra charge is needed for loops. -/
def commonLoopCharge (D guard K : ℕ → ℕ) (r : ℕ) : ℝ :=
  Budget.structuralDelay (fun l => 2*D l+2) (fun l => 16*(K l+1)^2*(guard l)^2) r

end Erdos66.NearRows

namespace Erdos66.Roll.Funding.Chosen

open Finset Filter NearRows
variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- The exact deterministic stage budget on the chosen chart. -/
noncomputable def nearLoopBudget (C k : ℕ) : ℝ :=
  loopBudget (a.chart C) k (fun j => loopTileCost (a.tile j))

theorem loops_le_nearLoopBudget (C k n : ℕ) :
    loops (a.chart C) k n ≤ a.nearLoopBudget C k :=
  loops_le_tileBudget (a.chart C) a.tile (fun _ => rfl) (fun j => (a.supplied j).good) k n

/-- `dim` and `cap` may be the *larger* common dimension and costs used to pay
for other estimates. Only elementary pointwise comparisons of level functions
are needed, not bounds on the selected tile sizes or on the realized products. -/
theorem nearLoopBudget_le_root (C : ℕ) {dim cap : ℕ → ℕ}
    (hd : ∀ r, (r+1)*r ≤ dim r)
    (hc : ∀ r, 16*(guard r)^2*(a.K r)^2 ≤ cap r)
    (hcharge : ∀ r, (Budget.structuralDelay dim cap r : ℝ) ≤ extra a.K r) :
    ∀ᶠ k : ℕ in atTop, a.nearLoopBudget C k ≤
      4*(Real.log ((a.chart C).place k))^(((a.level k:ℝ)+1)⁻¹) := by
  filter_upwards [a.eventually_charge_log_place C] with k hk
  apply loopBudget_le_root _ a.cal.schedule k _ _ ((hcharge _).trans hk)
  · intro j _; apply le_trans _ (hc _)
    unfold loopTileCost; rw [(a.supplied j).guard_eq]
    gcongr; exact (a.supplied j).cap
  · intro i hi
    have hik : i ≤ k := by simp only [mem_insert,mem_singleton] at hi; omega
    apply (a.card_active_le C i).trans <| le_trans _ (hd _)
    have hlev := a.level_mono hik
    change (a.level i+1)*a.level i ≤ (a.level k+1)*a.level k
    gcongr

private theorem log_place_top (c : Chart) : Tendsto (fun k => Real.log (c.place k)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.strictMono_place.tendsto_atTop)

/-- A single eventually-small deterministic envelope; taking the stage cutoff
here is uniform over *all* targets, not just the stage's target interval. -/
theorem nearLoopBudget_vanish (C : ℕ) {dim cap : ℕ → ℕ}
    (hd : ∀ r, (r+1)*r ≤ dim r)
    (hc : ∀ r, 16*(guard r)^2*(a.K r)^2 ≤ cap r)
    (hcharge : ∀ r, (Budget.structuralDelay dim cap r : ℝ) ≤ extra a.K r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, a.nearLoopBudget C k ≤ η*Real.log ((a.chart C).place k) := by
  let L (k : ℕ) := Real.log ((a.chart C).place k)
  have hL : Tendsto L atTop atTop := log_place_top _
  filter_upwards [a.nearLoopBudget_le_root C hd hc hcharge, hL.eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop (4/η)] with k hroot h1 hbig
  have hlev : (1:ℝ) ≤ a.level k := by exact_mod_cast a.cal.schedule.g_pos (a.cal.b k)
  have hexp : ((a.level k:ℝ)+1)⁻¹ ≤ 1/2 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc a.nearLoopBudget C k ≤ 4*(L k)^(((a.level k:ℝ)+1)⁻¹) := hroot
       _ ≤ 4*(L k)^(1/2:ℝ) :=
         mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp) (by norm_num)
       _ = 4*Real.sqrt (L k) := by rw [Real.sqrt_eq_rpow]
       _ ≤ (Real.sqrt (L k)*η)*Real.sqrt (L k) :=
         mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hbig) (Real.sqrt_nonneg _)
       _ = η*(Real.sqrt (L k))^2 := by ring
       _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans h1)]

/-- Deterministic loops are uniformly `o(log place)` on one funded chart. -/
theorem loops_uniform_o (C : ℕ) {dim cap : ℕ → ℕ}
    (hd : ∀ r, (r+1)*r ≤ dim r)
    (hc : ∀ r, 16*(guard r)^2*(a.K r)^2 ≤ cap r)
    (hcharge : ∀ r, (Budget.structuralDelay dim cap r : ℝ) ≤ extra a.K r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      loops (a.chart C) k n ≤ η*Real.log ((a.chart C).place k) := by
  intro η hη
  filter_upwards [a.nearLoopBudget_vanish C hd hc hcharge hη] with k hk n
  exact (a.loops_le_nearLoopBudget C k n).trans hk

/-- Filter little-o formulation for the *single* envelope which dominates every
choice of target (even a target not in the given stage). -/
theorem nearLoopBudget_isLittleO (C : ℕ) {dim cap : ℕ → ℕ}
    (hd : ∀ r, (r+1)*r ≤ dim r)
    (hc : ∀ r, 16*(guard r)^2*(a.K r)^2 ≤ cap r)
    (hcharge : ∀ r, (Budget.structuralDelay dim cap r : ℝ) ≤ extra a.K r) :
    a.nearLoopBudget C =o[atTop] (fun k => Real.log ((a.chart C).place k)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro η hη
  filter_upwards [a.nearLoopBudget_vanish C hd hc hcharge hη] with k hk
  have hb : 0 ≤ a.nearLoopBudget C k := by
    unfold nearLoopBudget loopBudget; apply sum_nonneg; intros; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg (Real.log_natCast_nonneg _)] using hk

/-- Specialization to the common level charge. The `cap` comparison of the
more general `loops_uniform_o` is discharged here for the actual formula. -/
theorem loops_uniform_o_of_common_charge (C : ℕ) (hd : ∀ r, (r+1)*r ≤ D r)
    (hcharge : ∀ r, commonLoopCharge D guard a.K r ≤ extra a.K r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      loops (a.chart C) k n ≤ η*Real.log ((a.chart C).place k) := by
  apply a.loops_uniform_o C (dim := fun r => 2*D r+2)
      (cap := fun r => 16*(a.K r+1)^2*(guard r)^2) _ _ hcharge
  · intro r; have := hd r; omega
  · intro r
    rw [mul_right_comm 16]
    gcongr; omega

end Erdos66.Roll.Funding.Chosen

namespace Erdos66.Roll.Funding

open Filter NearRows

/-- Realizability: fund the common structural delay alongside an arbitrary
other level requirement. The chart is selected once, *before* the window cutoff
`C`, the precision `η`, and the targets. The tile supply alone suffices. -/
theorem exists_chosen_with_loop_control (supply : FixedRawSupply) (D guard : ℕ → ℕ)
    (err : ℕ → ℝ) (other : (ℕ → ℕ) → ℕ → ℝ) (floor : ℕ)
    (hd : ∀ r, (r+1)*r ≤ D r) (hg : ∀ r, 2 ≤ guard r) (he : ∀ r, 0 < err r) :
    ∃ a : Chosen D guard err (fun K r => max (other K r) (commonLoopCharge D guard K r)) floor,
      ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
        loops (a.chart C) k n ≤ η*Real.log ((a.chart C).place k) := by
  obtain ⟨a⟩ := choose_all supply D guard err (fun K r => max (other K r) (commonLoopCharge D guard K r))
    floor hg he
  exact ⟨a,fun C => a.loops_uniform_o_of_common_charge C hd (fun _ => le_max_right ..)⟩

end Erdos66.Roll.Funding
