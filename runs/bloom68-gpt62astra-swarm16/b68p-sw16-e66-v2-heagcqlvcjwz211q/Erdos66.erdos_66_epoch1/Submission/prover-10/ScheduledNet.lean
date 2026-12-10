import Submission.ProfileEdges
import Submission.ProfileEntropy
import Submission.ScheduleResidual
import Submission.CutRows

/-! # The realized profile net on a scheduled target slice

The profile records `CutRows.TStage` (definitionally `ScheduledHalf.TStage`),
not both orientations. Its symmetric closure is the predicate on the *actual*
key graph. The finite horizon restricts which codes are realized, but does
not enter the budget or the threshold on the epoch.
-/

namespace Erdos66.ScheduledNet
open Finset Filter Erdos66.Stream Erdos66.Sliding Erdos66.Stream.Profiles Erdos66.ScheduleEntropy
open scoped Topology
noncomputable section

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- The frozen upper-triangular list of physical rows from `ScheduledHalf`. -/
abbrev TStage := CutRows.TStage s

/-- Retain either orientation of one of the frozen rows. -/
abbrev Near (J : ℕ) (u : ℕ × ℕ) := u ∈ TStage s J ∨ u.swap ∈ TStage s J

theorem near_swap {J i j : ℕ} : Near s J (i,j) → Near s J (j,i) := Or.symm

private theorem epoch_Q (J : ℕ) : s.epoch (s.Q J) = J :=
  s.epoch_eq_of_bounds le_rfl (s.Qmono (Nat.lt_succ_self J))

private theorem rows_at (J : ℕ) {u : ℕ × ℕ} (hu : u ∈ TStage s J) :
    ∃ i j, (i,j) ∈ s.nearList (s.Q J) ∧ u = (i+1,j+1) := by
  obtain ⟨ij, hij, rfl⟩ := mem_image.mp hu
  refine ⟨ij.1, ij.2, ?_, rfl⟩
  simpa only [Chain.nearList, epoch_Q] using (mem_filter.mp hij).1

private theorem rowSet_stage (J : ℕ) : RowSet s J (TStage s J) := by
  have hr : RowSet s (s.epoch (s.Q J)) (TStage s J) := by
    apply rowSet_of_nearList
    intro u hu
    obtain ⟨i,j,hij,he⟩ := rows_at s J hu
    exact ⟨i,j,hij,Or.inl he⟩
  simpa only [epoch_Q] using hr

variable (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)
local notation "C" => s.config S col

private theorem covers (J n : ℕ) : CoversLiveRows C (TStage s J) (Near s J) n := by
  apply coversLiveRows_symm
  intro u hu
  obtain ⟨i,j,hij,rfl⟩ := rows_at s J hu
  exact Nat.succ_le_succ (nearList_shape s hij).2.1

private theorem stage_valid : (C).ValidIndex s.stage :=
  fun _ _ hx ↦ ((s.mem_cell S col).mp hx.1).2

variable (h : Law (s.config S col))

/-- Exact graphs on every fiber of the actual code map, and their f114
representative decodings. The latter are the code-indexed graph functions
used by the finite-stage certificate. Both equalities of functions hold on
*all* key supports, not just those selected in a particular outcome. -/
structure GraphCode (J N : ℕ) : Prop where
  congr : ∀ n ∈ s.targetSlice J N, ∀ m ∈ s.targetSlice J N,
    code h (TStage s J) n = code h (TStage s J) m →
      (C).graphKeys s.stage (Near s J) n = (C).graphKeys s.stage (Near s J) m ∧
      (C).keyMult s.stage (Near s J) n = (C).keyMult s.stage (Near s J) m ∧
      (C).extra s.stage (Near s J) n = (C).extra s.stage (Near s J) m
  decode : ∀ n ∈ s.targetSlice J N,
    edgesFor h s.stage (Near s J) (s.targetSlice J N) (code h (TStage s J) n) =
      (C).graphKeys s.stage (Near s J) n ∧
    multFor h s.stage (Near s J) (s.targetSlice J N) (code h (TStage s J) n) =
      (C).keyMult s.stage (Near s J) n ∧
    extraFor h s.stage (Near s J) (s.targetSlice J N) (code h (TStage s J) n) =
      (C).extra s.stage (Near s J) n

/-- Graph congruence needs no entropy or local cyclic-count hypothesis. -/
theorem eventually_graph : ∀ᶠ J : ℕ in atTop, ∀ N, GraphCode s S col h J N := by
  filter_upwards [ProfileEntropy.eventual_windows s S col] with J hw N
  have hwin : RowWindows C (TStage s J) := hw _ (rowSet_stage s J)
  have hc := covers s S col J
  exact ⟨fun n _ m _ he ↦ graph_eq_of_code_eq h s.stage (stage_valid s S col) he hwin (hc n) (hc m),
    fun _ hn ↦ graph_at_code h s.stage (stage_valid s S col) _ hwin (fun n _ ↦ hc n) hn⟩

/-- Uniform image-cardinality bound, including an empty target slice. The
size is that of the *realized* joint codes of `n` in the slice. -/
theorem eventually_card_le {G : ℕ → ℕ} (hg : CyclicBound C G) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hsmall : SmallSlots s (slotCost C G) δ) :
    ∀ᶠ J : ℕ in atTop, ∀ N,
      ((realizedCodes h (TStage s J) (s.targetSlice J N)).card : ℝ) ≤ budget s δ J := by
  filter_upwards [ProfileEntropy.image_le_budget_of_nearList s S col h hg hδ hsmall] with J him N
  have hrows : ∀ u ∈ TStage s J, ∃ i j, (i,j) ∈ s.nearList (s.Q J) ∧
      (u = (i+1,j+1) ∨ u = (j+1,i+1)) := by
    intro u hu
    obtain ⟨i,j,hij,he⟩ := rows_at s J hu
    exact ⟨i,j,hij,Or.inl he⟩
  have hN : ∀ n ∈ s.targetSlice J N, n < s.Q (J+1) := by
    intro n hn
    have he : s.epoch n = J := (mem_filter.mp hn).2
    by_cases hl : s.Q 0 ≤ n
    · simpa only [he] using (s.epoch_bounds hl).2
    · exact (lt_of_not_ge hl).trans_le (s.Qmono.monotone (Nat.zero_le _))
  exact him (s.Q J) (epoch_Q s J) (TStage s J) (s.Q (J+1)) (s.targetSlice J N) hrows (by omega) hN

/-- Simultaneous ledger for every horizon beyond one epoch threshold. To
use a realized code as an index, `codeRep_spec h` supplies its representative
*in this same target slice*. -/
theorem eventually_slice {G : ℕ → ℕ} (hg : CyclicBound C G) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hsmall : SmallSlots s (slotCost C G) δ) :
    ∀ᶠ J : ℕ in atTop, ∀ N, GraphCode s S col h J N ∧
      ((realizedCodes h (TStage s J) (s.targetSlice J N)).card : ℝ) ≤ budget s δ J := by
  filter_upwards [eventually_graph s S col h, eventually_card_le s S col h hg hδ hsmall] with J hg' hb N
  exact ⟨hg' N, hb N⟩

/-- Exactly `Certificate.realize`'s `hc` with `B J = budget s δ J` and
`m J = s.L J / 4` (including the additive epoch index). -/
theorem entropy_limit {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun J : ℕ ↦ (Real.log (3 * budget s δ J + 1) + J + 1) / (s.L J / 4)) atTop (𝓝 0) :=
  budget_limit s hδ hlim (by norm_num : (0 : ℝ) < 4)


/-- The same entropy limit for the *actual* image sizes, even along an
arbitrary choice of a different finite horizon at each epoch. -/
theorem realized_entropy_limit {G : ℕ → ℕ} (hg : CyclicBound C G) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hsmall : SmallSlots s (slotCost C G) δ)
    (hlim : Tendsto δ atTop (𝓝 0)) (Nmax : ℕ → ℕ) :
    Tendsto (fun J : ℕ ↦ (Real.log (3 * ((realizedCodes h (TStage s J)
      (s.targetSlice J (Nmax J))).card : ℝ) + 1) + J + 1) / (s.L J / 4)) atTop (𝓝 0) := by
  let k (J : ℕ) := (realizedCodes h (TStage s J) (s.targetSlice J (Nmax J))).card
  change Tendsto (fun J : ℕ ↦ (Real.log (3 * (k J : ℝ) + 1) + J + 1) / (s.L J / 4)) _ _
  apply squeeze_zero' _ _ (entropy_limit s hδ hlim)
  · apply Eventually.of_forall
    intro J
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 3 * (k J : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (k J)])
    positivity [s.Lpos J]
  · filter_upwards [eventually_card_le s S col h hg hδ hsmall] with J hb
    have hk : (k J : ℝ) ≤ budget s δ J := hb (Nmax J)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 3 * (k J : ℝ) + 1)
      (show 3 * (k J : ℝ) + 1 ≤ 3 * budget s δ J + 1 by linarith)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity [s.Lpos J])

end
end Erdos66.ScheduledNet
