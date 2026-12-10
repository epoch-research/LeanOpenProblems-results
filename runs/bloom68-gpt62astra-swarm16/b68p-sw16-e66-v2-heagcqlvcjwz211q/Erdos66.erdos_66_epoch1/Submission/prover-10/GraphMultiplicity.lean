import Submission.GraphGround
import Submission.StreamMultiplicity
import Submission.ScheduledSlots

/-!
# The small multiplicity budget on the entire graph

The small budget used by the exponential tilt pays only a factor two per
shared physical slot. No retained-row restriction is needed: for a target
below the end of stage `J`, every nonempty ordered row has at most `r J ^ 2`
shared slots, uniformly once the rank has absorbed the finitely many warm-up
windows.
-/

namespace Erdos66.Stream.GraphMultiplicity
open Finset Filter Sliding Stream.Multiplicity ScheduledSlots
noncomputable section

variable {P : ℕ → ℕ → Prop} {D : ℕ → ℝ}

theorem windows_le (s : Chain P D) : ∀ᶠ J : ℕ in atTop,
    ∀ i ≤ J, s.hi i - s.lo i ≤ (s.r J)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp s.prefix_bounds
  filter_upwards [s.rank_tendsto.eventually_ge_atTop M] with J hJ i hi
  have hhi : s.hi i ≤ i := Nat.sub_le ..
  by_cases hm : M ≤ i
  · exact (Nat.sub_le_sub_right hhi _).trans ((hM i hm).2.2.2.trans (Nat.pow_le_pow_left (s.rank_mono hi) _))
  · have hr : s.r J ≤ (s.r J)^2 := Nat.le_self_pow (by decide) _
    exact (Nat.sub_le ..).trans (hhi.trans ((by omega : i ≤ M).trans (hJ.trans hr)))

/-- If any first endpoint can appear before `Q(J+1)`, its whole active window
has at most `r J ^ 2` slots; slot zero of the physical stream is always free. -/
theorem shared_le_of_live (s : Chain P D) (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)
    {J : ℕ} (h : ∀ i ≤ J, s.hi i - s.lo i ≤ (s.r J)^2) {n i j : ℕ} (hn : n < s.Q (J+1))
    (ha : ((s.config S col).rawPairs i j n).Nonempty) :
    (shared (s.config S col) i j).card ≤ (s.r J)^2 := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨hsum,hx,_⟩ := Configuration.mem_rawPairs.mp hz
  apply (card_le_card (inter_subset_left (s₂:=Ico ((s.config S col).lo j) ((s.config S col).hi j)))).trans
  rw [Nat.card_Ico]
  cases i with
  | zero => exact Nat.zero_le _
  | succ t =>
    have hx' := hx.1
    rw [s.config_cell_succ S col t] at hx'
    have hQ : s.Q t < s.Q (J+1) := ((mem_Ico.mp hx').1.trans (by omega : z.1 ≤ n)).trans_lt hn
    have ht := s.Qmono.lt_iff_lt.mp hQ
    exact (by simpa [Sliding.Chain.config] using h t (by omega))

variable (s : Chain SlotCertificate.Good D)

theorem fiber_cap : ∀ᶠ J : ℕ in atTop, ∀ n < s.Q (J+1), ∀ i j (K : Key × Key),
    (fiber (C s) i j n K).card ≤ RankBudget.nearWeight (s.r J) := by
  filter_upwards [windows_le s] with J hJ n hn i j K
  by_cases ha : ((C s).rawPairs i j n).Nonempty
  · exact (card_fiber_le_pow (counts s).base_pos (fun r _ => pinned s r) (fun r _ => fiber_le s r) K).trans
      (Nat.pow_le_pow_right (by decide) (shared_le_of_live s (mask s) (color s) hJ hn ha))
  · simp only [not_nonempty_iff_eq_empty] at ha
    simp [fiber,ha]

theorem validIndex : (C s).ValidIndex s.stage :=
  fun _ _ ha => ((s.mem_cell (mask s) (color s)).mp ha.1).2

theorem graph_cap : ∀ᶠ J : ℕ in atTop, ∀ n < s.Q (J+1), ∀ (R : ℕ×ℕ → Prop),
    ∀ e ∈ (C s).graphKeys s.stage R n, (C s).keyMult s.stage R n e ≤ RankBudget.nearWeight (s.r J) := by
  filter_upwards [fiber_cap s] with J hJ n hn R e he
  exact Ground.graph_mult_bound (validIndex s) (fun i j _ _ K => hJ n hn i j K) he

/-- Same statement with the exact physical cell and the real cast in the
hypothesis `hW` of the pointwise witness. -/
theorem graph_cap_on_cell : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (C s).cell (J+1), ∀ (R : ℕ×ℕ → Prop),
    ∀ e ∈ (C s).graphKeys s.stage R n,
      ((C s).keyMult s.stage R n e : ℝ) ≤ (RankBudget.nearWeight (s.r J) : ℝ) := by
  filter_upwards [graph_cap s] with J hJ n hn R e he
  change n ∈ (s.config _ _).cell (J+1) at hn
  rw [s.config_cell_succ] at hn
  exact_mod_cast hJ n (mem_Ico.mp hn).2 R e he

end
end Erdos66.Stream.GraphMultiplicity
