import Submission.BlockBudget
import Submission.LevelLadder11

/-! # Choosing a single chart after budgeting every accuracy level

The analytic estimates never change the slots after this choice. Delayed calendars
are produced for arbitrary threshold functions.
All structural multiplicities can be supplied to the threshold after fixing the
raw caps, while the refined palettes are charged at `Budget.rate`.
-/

namespace Erdos66.Roll.Funding

open Finset Filter Budget
open scoped Topology

/-- A delayed calendar of levels. No tile is used in this definition. -/
structure Calendar (floor : ℕ) (T : ℕ → ℝ) where
  A : ℝ
  pos : 0 < A
  g : ℕ → ℕ
  st : ℕ → ℕ
  b : ℕ → ℕ
  schedule : Mass.Schedule g st b
  ge : ∀ t, floor ≤ g t
  grow : Tendsto g atTop atTop
  nearby : ∀ t, g t ≤ g (t - g t - 2)+1
  delayed : ∀ t, T (g t) ≤ Mass.w A t

/-- An arbitrary block calendar (of the kind used by the proof) can be delayed
sufficiently to honor any fixed level requirements. -/
def CalendarsExist : Prop := ∀ floor : ℕ, ∀ T : ℕ → ℝ, Nonempty (Calendar floor T)

/-- The block starts and the inverse lookup can be constructed by prefix sums. -/
private theorem funding_schedule_exists (g : ℕ → ℕ) (hpos : ∀ t, 0 < g t) (hm : Monotone g)
    (hstep : ∀ t, g (t+1) ≤ g t + 1) : ∃ st b, Mass.Schedule g st b := by
  classical
  let st (t : ℕ) := ∑ j ∈ range t, g j
  have h0 : st 0 = 0 := by simp [st]
  have hstep' (t : ℕ) : st (t+1) = st t + g t := sum_range_succ ..
  have mono : StrictMono st := strictMono_nat_of_lt_succ fun t => hstep' t ▸ Nat.lt_add_of_pos_right (hpos _)
  let b (j : ℕ) := Nat.findGreatest (fun t => st t ≤ j) j
  refine ⟨st,b,hpos,hm,hstep,h0,hstep',?_⟩
  intro j t hlo hhi
  apply Nat.le_antisymm _ (Nat.le_findGreatest ((mono.id_le _).trans hlo) hlo)
  by_contra! h
  have hb : st (b j) ≤ j := Nat.findGreatest_spec (P:=fun t => st t ≤ j)
    (Nat.zero_le _) (by simp [h0] : st 0 ≤ j)
  exact hhi.not_ge ((mono.monotone h).trans hb)

/-- Effective at all blocks including the first; no later change of charts is needed. -/
theorem calendars_exist : CalendarsExist := by
  intro floor T
  obtain ⟨g,A,hA,_,hmin,hm,hgrow,hstep,hclose,_,hdelay⟩ :=
    LevelLadder.exists_level (floor+1) 2 (by omega) T
  obtain ⟨st,b,hs⟩ := funding_schedule_exists g (fun t => Nat.succ_pos _ |>.trans_le (hmin t)) hm hstep
  exact ⟨A,zero_lt_one.trans_le hA,g,st,b,hs,fun t => (Nat.le_succ _).trans (hmin t),hgrow,
    fun t => hclose t _ (by omega),hdelay⟩

/-- Actual tile choice for *all* positions, before any random Bernoulli key activations. -/
structure Chosen (D guard : ℕ → ℕ) (err : ℕ → ℝ) (extra : (ℕ → ℕ) → ℕ → ℝ) (floor : ℕ) where
  K : ℕ → ℕ
  T : ℕ → ℝ
  cal : Calendar floor T
  tile : ℕ → Tile
  charged : ∀ r, extra K r ≤ T r
  supplied : ∀ j, SuppliedAt D K guard err (cal.g (cal.b j)) (Mass.w cal.A (cal.b j)) (tile j)

/-- Select one chart for every required precision, not a new infinite set per precision. -/
theorem choose_all (hsupply : FixedRawSupply) 
    (D guard : ℕ → ℕ) (err : ℕ → ℝ) (extra : (ℕ → ℕ) → ℕ → ℝ) (floor : ℕ)
    (hg : ∀ r, 2 ≤ guard r) (he : ∀ r, 0 < err r) :
    Nonempty (Chosen D guard err extra floor) := by
  classical
  obtain ⟨K,T,_,hT,h⟩ := exists_level_supply hsupply D guard err hg he extra
  obtain ⟨cal⟩ := calendars_exist floor T
  choose tile htile using fun j => h (cal.g (cal.b j)) (Mass.w cal.A (cal.b j)) (cal.delayed _)
  exact ⟨⟨K,T,cal,tile,hT,htile⟩⟩

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}

namespace Calendar

theorem tendsto_block {T : ℕ → ℝ} (s : Calendar floor T) : Tendsto s.b atTop atTop := by
  apply tendsto_atTop.mpr; intro r
  filter_upwards [eventually_ge_atTop (s.st r)] with j hj
  by_contra! h
  have mono : Monotone s.st := monotone_nat_of_le_succ fun t => s.schedule.st_succ t ▸ Nat.le_add_right ..
  exact (BlockBudget.in_block s.schedule j).2.not_ge ((mono h).trans hj)

theorem tendsto_level {T : ℕ → ℝ} (s : Calendar floor T) :
    Tendsto (fun j => s.g (s.b j)) atTop atTop := s.grow.comp s.tendsto_block

theorem weak_slow {T : ℕ → ℝ} (s : Calendar floor T) (t : ℕ) :
    s.g t ≤ s.g (t-s.g t)+1 := (s.nearby t).trans
      (Nat.succ_le_succ (s.schedule.g_mono (Nat.sub_le ..)))

end Calendar

namespace Chosen

variable (a : Chosen D guard err extra floor)

def chart (C : ℕ) : Chart where
  slot j := (a.tile j).toSlot
  hi i := i-C
  lo i := min (a.cal.st (a.cal.b i - a.cal.g (a.cal.b i))) (i-C)
  hlo _ := min_le_right ..
  hhi _ := Nat.sub_le ..

noncomputable def w (i : ℕ) : ℝ := Mass.w a.cal.A (a.cal.b i)
def level (i : ℕ) : ℕ := a.cal.g (a.cal.b i)

protected theorem level_mono : Monotone a.level :=
  a.cal.schedule.g_mono.comp (BlockBudget.block_mono a.cal.schedule)

protected theorem level_tendsto : Tendsto a.level atTop atTop := a.cal.tendsto_level

lemma w_pos (i : ℕ) : 0 < a.w i := Mass.w_pos a.cal.pos _

lemma charge_le (i : ℕ) : extra a.K (a.level i) ≤ a.w i :=
  (a.charged (a.level i)).trans (a.cal.delayed _)

lemma mass_bounds (C : ℕ) : Mass.Bounds a.cal.b a.cal.A 22 (fun j => Real.log ((a.chart C).slot j).r) :=
  ⟨a.cal.pos,by norm_num,fun j => (a.supplied j).radix.1,fun j => (a.supplied j).radix.2⟩

lemma log_place (C k : ℕ) : Real.log ((a.chart C).place k) =
    Mass.L (fun j => Real.log ((a.chart C).slot j).r) k :=
  Mass.log_natProd_eq_L (fun j _ => ((a.chart C).slot j).pos)

lemma log_place_bounds (C : ℕ) {k : ℕ} (hk : 1 ≤ a.cal.b k) :
    ((a.level k : ℝ)-1)*a.w k/2 ≤ Real.log ((a.chart C).place k) ∧
      Real.log ((a.chart C).place k) ≤ 44*(a.level k:ℝ)*a.w k := by
  have hb := BlockBudget.in_block a.cal.schedule k
  simpa only [log_place, level, w, show (44:ℝ)=2*22 by norm_num] using
    Mass.L_in_block_bounds a.cal.schedule (a.mass_bounds C) hk hb.1 hb.2

/-- For every early-stage requirement charged before choosing the prime sizes,
the threshold holds not just at the dyadic scale but at `log(place k)` eventually. -/
lemma eventually_charge_log_place (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    extra a.K (a.level k) ≤ Real.log ((a.chart C).place k) := by
  filter_upwards [a.cal.tendsto_block.eventually_ge_atTop 1, a.level_tendsto.eventually_ge_atTop 3] with k hb hk
  apply (a.charge_le k).trans
  have hl := (a.log_place_bounds C hb).1
  have hg : (3:ℝ) ≤ a.level k := by exact_mod_cast hk
  linarith only [hl, mul_nonneg (by linarith : 0 ≤ (a.level k:ℝ)-3) (a.w_pos k).le]


lemma near_costs (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) (C : ℕ) {i k : ℕ}
    (hik : i ≤ k) (hki : k ≤ i+1) (I : Finset ℕ) (hI : I ⊆ (a.chart C).active i) :
    (∑ j ∈ I, Real.log (a.tile j).labelCost) ≤ a.w k / 2 ∧
    (∑ j ∈ I, Real.log (a.tile j).descriptorCost) ≤ a.w k / (2*((a.level k:ℝ)+1)) :=
  BlockBudget.active_sums (a.chart C) a.cal.schedule a.cal.weak_slow a.cal.pos.le hD hd
    a.supplied hik hki le_rfl I hI

lemma card_active_le (C i : ℕ) : ((a.chart C).active i).card ≤ (a.level i+1)*a.level i := by
  apply BlockBudget.card_span a.cal.schedule
  · exact fun _ hj => BlockBudget.active_lag_lower (a.chart C)
      (f := fun i => a.cal.st (a.cal.b i - a.level i)) le_rfl hj
  · exact fun _ hj => (mem_Ico.mp hj).2.le.trans ((a.chart C).hhi _)

/-- The strong calendar drift (two spare blocks) is enough for the one-level
tolerance in `WindowProduct`, even for the preceding window at a block boundary. -/
lemma near_age (C : ℕ) {i k : ℕ} (hik : i ≤ k) (hki : k ≤ i+1)
    {j : ℕ} (hj : j∈(a.chart C).active i) : a.level k ≤ a.level j + 1 := by
  let s := a.cal.schedule
  have hst : StrictMono a.cal.st := strictMono_nat_of_lt_succ
    (fun t => s.st_succ t ▸ Nat.lt_add_of_pos_right (s.g_pos t))
  have hb := BlockBudget.in_block s
  have hb' : a.cal.b k ≤ a.cal.b i+1 := by
    by_contra! h
    have := (hb i).2
    have h₂ := hst h
    have := (hb k).1
    omega
  have hlo := BlockBudget.active_lag_lower (a.chart C)
    (f := fun i => a.cal.st (a.cal.b i-a.level i)) le_rfl hj
  have hb₀ : a.cal.b i-a.level i ≤ a.cal.b j := by
    by_contra! h
    exact (hb j).2.not_ge ((hst.monotone h).trans hlo)
  have he : a.cal.b k-a.level k-2 ≤ a.cal.b j := by
    have := a.level_mono hik
    omega
  exact (a.cal.nearby _).trans (Nat.succ_le_succ (s.g_mono he))

end Chosen
end Erdos66.Roll.Funding
