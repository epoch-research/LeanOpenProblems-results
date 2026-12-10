import Submission.DesignSchedule
import Submission.PrimeGap
import Submission.E66World

/-! # From local AP supply to one scheduled world -/

namespace Erdos66.DesignSchedule

open Filter

/-- A fixed reduced AP gives an admissible layer in each sufficiently large
logarithmic window `(R, 32 * R)`. The prime threshold is allowed to depend on the
precision, but neither the AP nor the tag modulus depends on `R`. -/
theorem gapSupply32_of_apSupply (h : APSupply) : GapSupply 32 := by
  intro eps heps
  obtain ⟨q, a, t, hq, ha, had⟩ := h eps heps
  let _ : NeZero q := ⟨hq⟩
  obtain ⟨P, hP⟩ := eventually_atTop.mp had
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Primes.eventually_exists_prime_log_interval a ha)
  let l := Real.log (10 / 9 : ℝ)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have h32 : Real.log 10 < 32 * l := by
    have hpow : (10 : ℝ) < (10 / 9 : ℝ) ^ 32 := by norm_num
    simpa only [Real.log_pow, Nat.cast_ofNat, l] using Real.log_lt_log (by norm_num) hpow
  refine ⟨t, ?_⟩
  filter_upwards [eventually_ge_atTop (B * l), eventually_ge_atTop (P : ℝ),
    eventually_gt_atTop (0 : ℝ)] with R hBR hPR hR
  obtain ⟨p, hp, hpa, hlo, hhi⟩ := hB (R / l) ((le_div_iff₀ hl).2 hBR)
  have hcancel : l * (R / l) = R := by field_simp
  change l * (R / l) < Real.log p at hlo
  rw [hcancel] at hlo
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hPp : (P : ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hpR]
  refine ⟨p, hp, hP p (by exact_mod_cast hPp) hp hpa, hlo, hhi.trans ?_⟩
  simpa only [mul_assoc, hcancel] using mul_lt_mul_of_pos_right h32 (div_pos hR hl)

/-- Choose a single run at the requested schedule of precisions and overheads. -/
theorem exists_run_of_AP (h : APSupply) (eps : ℕ → ℝ) (heps : ∀ m, 0 < eps m)
    (H : ℕ → ℕ) : Nonempty (Run 32 eps H) :=
  exists_run_of_gap (gapSupply32_of_apSupply h) eps heps H

namespace Run

variable {C : ℝ} {eps : ℕ → ℝ} {H : ℕ → ℕ} (R : Run C eps H)

/-- The same layer `R.D j` is used by every operand whose window contains site `j`.
The ordinary product window for era `i` is exactly `[R.G.lo i, R.G.hi i)`,
including at the preliminary sites. -/
noncomputable def world : World where
  D := R.D
  lo := R.G.lo
  len i := R.G.hi i - R.G.lo i
  ends_le i := by rw [Nat.add_sub_of_le (R.G.lo_le_hi i)]; exact R.G.hi_le i

@[simp] theorem world_D (j : ℕ) : R.world.D j = R.D j := rfl
@[simp] theorem world_p (j : ℕ) : R.world.p j = R.G.p j := R.prime_eq j
@[simp] theorem world_lo (i : ℕ) : R.world.lo i = R.G.lo i := rfl
@[simp] theorem world_len (i : ℕ) : R.world.len i = R.G.hi i - R.G.lo i := rfl
@[simp] theorem world_hi (i : ℕ) : R.world.hi i = R.G.hi i :=
  Nat.add_sub_of_le (R.G.lo_le_hi i)

@[simp] theorem world_activeSlots (i : ℕ) :
    R.world.activeSlots i = Finset.Ico (R.G.lo i) (R.G.hi i) :=
  congrArg (Finset.Ico (R.G.lo i)) (R.world_hi i)

@[simp] theorem world_scale (i : ℕ) :
    R.world.scale i = ∏ j ∈ Finset.Ico (R.G.lo i) (R.G.hi i), R.G.p j := by
  simp only [World.scale, world_activeSlots, world_p]

@[simp] theorem world_base (j : ℕ) : R.world.radix.base j = R.G.p j ^ 2 :=
  congrArg (fun p : ℕ ↦ p ^ 2) (R.prime_eq j)

@[simp] theorem world_P (j : ℕ) : R.world.P j = Schedule.period R.G.p j := by
  change (∏ k ∈ Finset.range j, R.world.p (0 + k) ^ 2) = _
  simp only [Nat.zero_add, world_p, Schedule.period]

@[simp] theorem world_L (i : ℕ) : R.world.L i = Schedule.period R.G.p (R.G.lo i) :=
  R.world_P _

@[simp] theorem world_U (i : ℕ) : R.world.U i = Schedule.period R.G.p (R.G.hi i) := by
  change R.world.P (R.world.hi i) = _
  rw [world_hi, world_P]

/-- The two era finders agree: the world takes the first upper endpoint above `n`,
whereas the schedule takes the last lower endpoint at most `n`. Both give zero at zero. -/
@[simp] theorem world_era (n : ℕ) : R.world.radix.era R.world.layout.big n = R.G.site n := by
  cases n with
  | zero =>
    change Nat.find _ = 0
    exact (Nat.find_eq_zero _).2 (R.world.radix.width_pos 0 1)
  | succ n =>
    apply R.world.radix.era_eq_of_mem
    · change R.world.P (R.G.site (n + 1)) ≤ n + 1
      rw [world_P]
      exact R.G.site_spec (Nat.succ_pos n)
    · change n + 1 < R.world.P (R.G.site (n + 1) + 1)
      rw [world_P]
      exact R.G.site_lt_next _

@[simp] theorem world_ctx_era (n : ℕ) : (R.world.ctx n).era = R.G.site n := R.world_era n

@[simp] theorem world_ctx_low (n : ℕ) :
    (R.world.ctx n).low = n % Schedule.period R.G.p (R.G.lo (R.G.site n)) := by
  change n % R.world.L (R.world.radix.era R.world.layout.big n) = _
  rw [world_era, world_L]

@[simp] theorem world_ctx_top (n : ℕ) :
    (R.world.ctx n).top = n / Schedule.period R.G.p (R.G.hi (R.G.site n)) := by
  change n / R.world.U (R.world.radix.era R.world.layout.big n) = _
  rw [world_era, world_U]

end Run
end Erdos66.DesignSchedule
