import FormalConjecturesUtil

/-! A slow and unbounded clock with finite lookahead and arbitrarily long dwell time.
The clock is indexed by factor number, not by the integers within a factor's chart. -/

namespace Erdos66.SlowClock9

open Filter

/-- `cost j` is the minimum factor index before entering stage `j`; `radius j` bounds
the number of neighbouring factors that any window can see from stage `j`. -/
def start (cost radius : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (cost (j+1))
      (start cost radius j + radius (j-1) + radius j + radius (j+1) + 1)

/-- Last stage whose starting index does not exceed `t`. -/
def stage (cost radius : ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun j => start cost radius j ≤ t) t

variable (cost radius : ℕ → ℕ)

@[simp] theorem start_zero : start cost radius 0 = 0 := rfl

theorem start_succ_ge (j : ℕ) : start cost radius j + radius (j-1) + radius j +
    radius (j+1) + 1 ≤ start cost radius (j+1) := le_max_right ..

theorem cost_le_start {j : ℕ} (hj : 0 < j) : cost j ≤ start cost radius j := by
  cases j with
  | zero => omega
  | succ j => exact le_max_left ..

theorem start_strictMono : StrictMono (start cost radius) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := start_succ_ge cost radius j
  omega

theorem id_le_start (j : ℕ) : j ≤ start cost radius j := (start_strictMono cost radius).id_le j

theorem start_stage_le (t : ℕ) : start cost radius (stage cost radius t) ≤ t :=
  Nat.findGreatest_spec (P := fun j => start cost radius j ≤ t) (Nat.zero_le t) (Nat.zero_le t)

@[simp] theorem le_stage_iff {t j : ℕ} : j ≤ stage cost radius t ↔ start cost radius j ≤ t := by
  constructor
  · exact fun hj => ((start_strictMono cost radius).monotone hj).trans (start_stage_le cost radius t)
  · exact fun hj => Nat.le_findGreatest ((id_le_start cost radius j).trans hj) hj

@[simp] theorem stage_lt_iff {t j : ℕ} : stage cost radius t < j ↔ t < start cost radius j := by
  exact lt_iff_lt_of_le_iff_le (le_stage_iff cost radius)

@[simp] theorem stage_start (j : ℕ) : stage cost radius (start cost radius j) = j := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((stage_lt_iff cost radius).mpr ((start_strictMono cost radius) (Nat.lt_succ_self j)))
  · exact (le_stage_iff cost radius).mpr le_rfl

theorem mem_round (t : ℕ) : start cost radius (stage cost radius t) ≤ t ∧
    t < start cost radius (stage cost radius t + 1) :=
  ⟨start_stage_le .., (stage_lt_iff cost radius).mp (Nat.lt_succ_self _)⟩

theorem stage_mono : Monotone (stage cost radius) := by
  intro s t hst
  exact (le_stage_iff cost radius).mpr ((start_stage_le cost radius s).trans hst)

theorem tendsto_stage : Tendsto (stage cost radius) atTop atTop :=
  (stage_mono cost radius).tendsto_atTop_atTop fun b => ⟨_, (stage_start cost radius b).ge⟩

theorem radius_width_end {r t : ℕ} (h : stage cost radius r + 1 < stage cost radius t) :
    r + radius (stage cost radius t) < t := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show stage cost radius t ≠ 0 by omega)
  have h₀ : r < start cost radius j := (stage_lt_iff cost radius).mp (by omega)
  have h₁ := start_succ_ge cost radius j
  have h₂ := start_stage_le cost radius t
  rw [hj] at h₂ ⊢
  change start cost radius (j+1) ≤ t at h₂
  change r + radius (j+1) < t
  omega

theorem radius_width_begin {r t : ℕ} (h : stage cost radius r + 1 < stage cost radius t) :
    r + radius (stage cost radius r) < t := by
  let i := stage cost radius r
  have h₀ : r < start cost radius (i+1) := (mem_round cost radius r).2
  have h₁ := start_succ_ge cost radius (i+1)
  have h₂ : start cost radius (i+2) ≤ t := (le_stage_iff cost radius).mp (by omega)
  simp only [Nat.add_sub_cancel] at h₁
  change start cost radius ((i+1)+1) ≤ t at h₂
  change r + radius i < t
  omega

/-- A window whose width is bounded by the radius at either endpoint visits at most two
consecutive stages. -/
theorem local_stage {r t : ℕ}
    (h : t ≤ r + max (radius (stage cost radius r)) (radius (stage cost radius t))) :
    stage cost radius t ≤ stage cost radius r + 1 := by
  by_contra! hh
  have := radius_width_end cost radius hh
  have := radius_width_begin cost radius hh
  omega

theorem cost_le_index (t : ℕ) (ht : start cost radius 1 ≤ t) :
    cost (stage cost radius t) ≤ t :=
  (cost_le_start cost radius ((le_stage_iff cost radius).mpr ht)).trans (start_stage_le ..)

/-- At most one round can begin in one tick, including when `radius` is zero. -/
theorem stage_succ_le (t : ℕ) : stage cost radius (t+1) ≤ stage cost radius t + 1 := by
  by_contra! h
  let j := stage cost radius t
  have h₀ : t < start cost radius (j+1) := (mem_round cost radius t).2
  have h₁ : start cost radius (j+1) < start cost radius (j+2) :=
    (start_strictMono cost radius) (Nat.lt_succ_self (j+1))
  have h₂ : start cost radius (j+2) ≤ t+1 := (le_stage_iff cost radius).mp (by omega)
  omega

/-- Every factor in a trailing active window comes from this stage or its predecessor. -/
theorem stage_le_add_one_of_window {s t : ℕ} (h : t - radius (stage cost radius t) ≤ s) :
    stage cost radius t ≤ stage cost radius s + 1 :=
  local_stage cost radius (by omega)

/-- If the desired window lengths grow by at most 1 per round, their left endpoints
are nondecreasing. -/
theorem left_mono (hmono : Monotone radius) (hstep : ∀ i, radius (i+1) ≤ radius i + 1) :
    Monotone (fun t => t - radius (stage cost radius t)) := by
  apply monotone_nat_of_le_succ
  intro t
  have h₁ := hmono (stage_succ_le cost radius t)
  have h₂ := hstep (stage cost radius t)
  omega

/-- Label layers have compatible sizes differing by a factor at most `2` in a window. -/
theorem layer_le_double {s t : ℕ} (h : t - radius (stage cost radius t) ≤ s) :
    2^(stage cost radius t) ≤ 2 * 2^(stage cost radius s) := by
  calc
    2^(stage cost radius t) ≤ (2:ℕ)^(stage cost radius s + 1) :=
      Nat.pow_le_pow_right (by decide) (stage_le_add_one_of_window cost radius h)
    _ = _ := by rw [pow_succ, Nat.mul_comm]

section Diagonal

/-- Every finite family of rows that are eventually true is eventually true
simultaneously; the row length may depend arbitrarily on the stage. -/
private theorem exists_prefix_threshold {P : ℕ → ℕ → Prop}
    (hp : ∀ j, ∀ᶠ t in atTop, P j t) (K : ℕ) :
    ∃ bound : ℕ, ∀ t ≥ bound, ∀ j ≤ K, P j t := by
  induction K with
  | zero =>
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hp 0)
    exact ⟨b, fun t hbt j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hb t hbt⟩
  | succ K ih =>
    obtain ⟨b₀, hb₀⟩ := ih
    obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 (hp (K+1))
    refine ⟨max b₀ b₁, fun t ht j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | h
    · exact hb₁ t ((le_max_right ..).trans ht)
    · exact hb₀ t ((le_max_left ..).trans ht) j (Nat.le_of_lt_succ h)

/-- Tail bounds can be chosen *before* running a recursive factor schedule. Pass all the
individually thresholds (e.g. AP-prime availability and hue cost) through `P` as a
single predicate. `look j` can include any number of future stages. The cost clock
ensures that all these rows have already stabilized on entering `j`, and remain true
for the whole tail. Thus arbitrary durations of earlier rounds are harmless. -/
theorem exists_cost_with_lookahead (look window : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (hp : ∀ j, ∀ᶠ t in atTop, P j t) :
    ∃ C : ℕ → ℕ, ∀ j > 0, ∀ t ≥ start C window j, ∀ i ≤ j + look j, P i t := by
  choose C hC using fun j => exists_prefix_threshold hp (j + look j)
  exact ⟨C, fun j hj t ht i hi => hC j t ((cost_le_start C window hj).trans ht) i hi⟩

/-- A nondecreasing, surjective, unbounded stage assignment with a prescribed window
radius and arbitrary slow-growth requirements. For any integer `t` large enough, the
whole tail `u ≥ t` is safe for every problem row up to the preannounced lookahead. -/
theorem exists_slow_stage (look window : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (hp : ∀ j, ∀ᶠ t in atTop, P j t) :
    ∃ σ : ℕ → ℕ, Monotone σ ∧ Function.Surjective σ ∧ Tendsto σ atTop atTop ∧
      (∀ s t, t ≤ s + max (window (σ s)) (window (σ t)) → σ t ≤ σ s + 1) ∧
      (∀ᶠ t in atTop, ∀ u ≥ t, ∀ j ≤ σ t + look (σ t), P j u) := by
  obtain ⟨C, hC⟩ := exists_cost_with_lookahead look window P hp
  refine ⟨stage C window, stage_mono C window, fun j => ⟨_, stage_start C window j⟩,
    tendsto_stage C window, fun _ _ => local_stage C window, ?_⟩
  filter_upwards [eventually_ge_atTop (start C window 1)] with t ht
  have hj : 0 < stage C window t := (le_stage_iff C window).mpr ht
  intro u hu j hju
  exact hC (stage C window t) hj u ((start_stage_le C window t).trans hu) j hju

end Diagonal

end Erdos66.SlowClock9
