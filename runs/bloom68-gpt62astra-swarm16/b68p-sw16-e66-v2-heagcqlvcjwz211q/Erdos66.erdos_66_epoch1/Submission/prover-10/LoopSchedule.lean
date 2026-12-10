import Submission.StreamLoop
import Submission.ScheduleEnvelope

/-!
# Deterministic equal-key loops in a scheduled target cell

A family of ordered loops is supported on a *single* physical stage: the stage
of the integer midpoint of the target. Thus a target-cell bound uses neither a
sum over stages nor a cutoff on the individual summands.
-/

namespace Erdos66.Stream

/-- Any subfamily of ordered equal-key pairs at `n`. Membership in `loopPairs`
already includes the sum equation, via membership in `Configuration.rawPairs`. -/
abbrev IsLoopFamily (C : Configuration) (n : ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ z ∈ A, ∃ i j, z ∈ loopPairs C i j n

/-- To use a global stream's equal-key filter, take the two stages from its
index function. No validity condition on that function outside `A` is needed. -/
theorem isLoopFamily_of_index {C : Configuration} (idx : ℕ → ℕ) {n : ℕ} {A : Finset (ℕ × ℕ)}
    (hraw : ∀ z ∈ A, z ∈ C.rawPairs (idx z.1) (idx z.2) n)
    (hkey : ∀ z ∈ A, C.key (idx z.1) z.1 = C.key (idx z.2) z.2) : IsLoopFamily C n A :=
  fun z hz ↦ ⟨idx z.1, idx z.2, Finset.mem_filter.mpr ⟨hraw z hz, hkey z hz⟩⟩

end Erdos66.Stream

namespace Erdos66.Sliding.Chain

open Erdos66.Stream Finset Filter Topology

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

/-- The per-digit cover is required only on positive physical slots. In particular
there is no cover hypothesis on the dummy calibration radix in slot zero. -/
abbrev LoopCovers16 : Prop :=
  ∀ k ≥ 1, LoopCoverable ((s.config S c).B k) ((s.config S c).S k) ((s.config S c).color k) 16

theorem loopCovers16_iff : s.LoopCovers16 S c ↔
    ∀ i, LoopCoverable (s.B i) (S i) (c i) 16 := by
  constructor
  · intro h i
    exact h (i+1) (Nat.succ_pos _)
  · intro h k hk
    cases k with
    | zero => omega
    | succ i => exact h i

/-- Both indices of every loop equal the unique physical stage of the midpoint,
including when that stage is zero. -/
theorem loop_indices_eq_midpoint {i j n : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ Stream.loopPairs (s.config S c) i j n) :
    i = s.stage (n/2) ∧ j = s.stage (n/2) := by
  have hij : i = j := congrArg Key.stage (mem_filter.mp hz).2
  subst j
  have hm := midpoint_mem_cell_of_loopPairs_nonempty (s.config S c) ⟨z, hz⟩
  have hi := ((s.mem_cell S c).mp hm).2.symm
  exact ⟨hi, hi⟩

theorem exists_mem_loopPairs_iff_midpoint {n : ℕ} {z : ℕ × ℕ} :
    (∃ i j, z ∈ Stream.loopPairs (s.config S c) i j n) ↔
      z ∈ Stream.loopPairs (s.config S c) (s.stage (n/2)) (s.stage (n/2)) n := by
  constructor
  · rintro ⟨i, j, hz⟩
    obtain ⟨hi, hj⟩ := s.loop_indices_eq_midpoint S c hz
    simpa only [hi, hj] using hz
  · intro hz
    exact ⟨_, _, hz⟩

/-- Exact midpoint restriction before estimating the number of loops. -/
theorem loop_card_le_midpoint {n : ℕ} {A : Finset (ℕ × ℕ)}
    (hA : IsLoopFamily (s.config S c) n A) :
    A.card ≤ (Stream.loopPairs (s.config S c) (s.stage (n/2)) (s.stage (n/2)) n).card :=
  card_le_card fun z hz ↦ (s.exists_mem_loopPairs_iff_midpoint S c).mp (hA z hz)

/-- The exact active-width estimate for one positive physical stage, i.e. stage
`j+1` for chain index `j`. The additive shifts of the two cuts cancel. -/
theorem loops_card_succ_le (hcover : s.LoopCovers16 S c) {j n : ℕ}
    (hcuts : s.lo j ≤ s.hi j) :
    (Stream.loopPairs (s.config S c) (j+1) (j+1) n).card ≤ 2 * 32 ^ (s.hi j - s.lo j) := by
  have h := loops_card (s.config S c) (i := j+1) (n := n) (M := 16)
    (fun k ↦ Nat.zero_lt_one.trans (s.aug_pos k)) (Nat.succ_le_succ hcuts) (by
      intro k hk
      have hk' : s.lo j + 1 ≤ k := (mem_Ico.mp hk).1
      exact hcover k (by omega))
  change _ ≤ 2 * 32 ^ ((s.hi j + 1) - (s.lo j + 1)) at h
  simpa only [Nat.add_sub_add_right] using h

/-- A pointwise bound for a loop family, with no assumptions on the individual
summands apart from their loop membership. -/
theorem loop_card_le_of_midpoint_mem (hcover : s.LoopCovers16 S c) {j n : ℕ}
    {A : Finset (ℕ × ℕ)} (hm : n/2 ∈ (s.config S c).cell (j+1)) (hcuts : s.lo j ≤ s.hi j)
    (hA : IsLoopFamily (s.config S c) n A) : A.card ≤ 2 * 32 ^ (s.hi j - s.lo j) := by
  have h := s.loop_card_le_midpoint S c hA
  rw [((s.mem_cell S c).mp hm).2] at h
  exact h.trans (s.loops_card_succ_le S c hcover hcuts)

/-- If the target cell starts at or beyond twice `Q M`, every midpoint is in a
positive physical stage `j+1` with `M ≤ j ≤ J`. -/
theorem midpoint_epoch_on_cell {M J n : ℕ} (hQ : 2 * s.Q M ≤ s.Q J)
    (hn : n ∈ (s.config S c).cell (J+1)) :
    M ≤ s.epoch (n/2) ∧ s.epoch (n/2) ≤ J ∧ n/2 ∈ (s.config S c).cell (s.epoch (n/2)+1) := by
  rw [s.config_cell_succ, mem_Ico] at hn
  have hm : s.Q M ≤ n/2 := by omega
  have h0 := (s.Qmono.monotone (Nat.zero_le M)).trans hm
  refine ⟨?_, (s.epoch_mono (Nat.div_le_self n 2)).trans_eq (s.epoch_eq_of_bounds hn.1 hn.2), ?_⟩
  · calc
      M = s.epoch (s.Q M) := (s.epoch_eq_of_bounds le_rfl (s.Qmono (Nat.lt_succ_self M))).symm
      _ ≤ s.epoch (n/2) := s.epoch_mono hm
  · rw [s.config_cell_succ, mem_Ico]
    exact s.epoch_bounds h0

/-- Explicit single-target-cell estimate: the width and ordered-cut hypotheses
are needed only for the possible midpoint epochs, not for earlier summands. -/
theorem loop_card_le_on_cell (hcover : s.LoopCovers16 S c) {M J n : ℕ}
    (hQ : 2 * s.Q M ≤ s.Q J)
    (hwidth : ∀ j, M ≤ j → j ≤ J → s.lo j ≤ s.hi j ∧ j - s.lo j ≤ (s.r j)^2)
    (hn : n ∈ (s.config S c).cell (J+1)) {A : Finset (ℕ × ℕ)}
    (hA : IsLoopFamily (s.config S c) n A) : A.card ≤ 2 * 32 ^ ((s.r J)^2) := by
  let j := s.epoch (n/2)
  obtain ⟨hM, hJ, hm⟩ := s.midpoint_epoch_on_cell S c hQ hn
  obtain ⟨hcuts, hw⟩ := hwidth j hM hJ
  have hs : s.hi j ≤ j := Nat.sub_le ..
  have hexp : s.hi j - s.lo j ≤ (s.r J)^2 :=
    ((Nat.sub_le_sub_right hs _).trans hw).trans (Nat.pow_le_pow_left (s.rank_mono hJ) 2)
  exact (s.loop_card_le_of_midpoint_mem S c hcover hm hcuts hA).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 32) hexp))

/-- Uniformly on every sufficiently late target cell, all equal-key loops together
cost at most `2 * 32^(r_J²)`, regardless of how many stages precede the cell. -/
theorem eventually_loop_card_le_on_cell (hcover : s.LoopCovers16 S c) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S c).cell (J+1), ∀ A : Finset (ℕ × ℕ),
      IsLoopFamily (s.config S c) n A → A.card ≤ 2 * 32 ^ ((s.r J)^2) := by
  obtain ⟨M, hM⟩ := (s.prefix_bounds.and s.suffix_bounds).exists_forall_of_atTop
  filter_upwards [s.Qmono.tendsto_atTop.eventually_ge_atTop (2 * s.Q M)] with J hQ n hn A hA
  refine s.loop_card_le_on_cell S c hcover hQ (fun j hj _ ↦ ?_) hn hA
  obtain ⟨hp, hs⟩ := hM j hj
  exact ⟨hs.2.2, hp.2.2.2⟩

/-- The corresponding bound eventually in the natural target `n`. -/
theorem eventually_loop_card_le_epoch (hcover : s.LoopCovers16 S c) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (ℕ × ℕ), IsLoopFamily (s.config S c) n A →
      A.card ≤ 2 * 32 ^ ((s.r (s.epoch n))^2) := by
  filter_upwards [s.epoch_tendsto.eventually (s.eventually_loop_card_le_on_cell S c hcover),
    eventually_ge_atTop (s.Q 0)] with n h h0
  apply h n
  rw [s.config_cell_succ, mem_Ico]
  exact s.epoch_bounds h0

/-- The loop term alone needs only `32^(k²)` in the rank ledger. -/
theorem loop_budget_le_two_X (hF : ∀ k : ℕ, (32 : ℝ) ^ (k^2) ≤ F k) (J : ℕ) :
    (2 : ℝ) * 32 ^ ((s.r J)^2) ≤ 2 * s.X J :=
  mul_le_mul_of_nonneg_left ((hF _).trans (s.dom J)) zero_le_two

theorem loop_budget_div_L (hF : ∀ k : ℕ, (32 : ℝ) ^ (k^2) ≤ F k) :
    Tendsto (fun J ↦ (2 : ℝ) * 32 ^ ((s.r J)^2) / s.L J) atTop (𝓝 0) := by
  refine squeeze_zero (fun J ↦ div_nonneg (by positivity) (s.Lpos J).le)
    (fun J ↦ div_le_div_of_nonneg_right (s.loop_budget_le_two_X hF J) (s.Lpos J).le) ?_
  simpa only [mul_div_assoc, mul_zero] using s.X_div_L.const_mul 2

/-- The loss is `o(L_J)` uniformly in both target and choice of loop family. -/
theorem eventually_loop_card_le_eps_L (hcover : s.LoopCovers16 S c)
    (hF : ∀ k : ℕ, (32 : ℝ) ^ (k^2) ≤ F k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S c).cell (J+1), ∀ A : Finset (ℕ × ℕ),
      IsLoopFamily (s.config S c) n A → (A.card : ℝ) ≤ ε * s.L J := by
  filter_upwards [s.eventually_loop_card_le_on_cell S c hcover,
    (s.loop_budget_div_L hF).eventually_lt_const hε] with J hcard hsmall n hn A hA
  have h : (A.card : ℝ) ≤ 2 * (32 : ℝ) ^ ((s.r J)^2) := by exact_mod_cast hcard n hn A hA
  exact h.trans ((div_lt_iff₀ (s.Lpos J)).mp hsmall).le

end Erdos66.Sliding.Chain
