import Submission.StreamEdges
import Submission.ScheduleResidual
import Submission.LoopSchedule

/-! # Pointwise error budgets for the graph of near key pairs

The `loopPairs` in all conclusions are the actual graph loops, after the choice
of the retained row predicate. No hypotheses on that predicate or index are
needed for their uniform bound.
-/
namespace Erdos66.Sliding.Chain
open Erdos66.Stream Filter Finset Topology
noncomputable section

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

/-- The rank charge bounds the number of graph loops (ordered representatives). -/
def loopCharge (k : ℕ) : ℕ := 2*32^(k^2)

theorem eventually_loopPairs (hcov : s.LoopCovers16 S c) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S c).cell (J+1), ∀ idx : ℕ → ℕ, ∀ R : ℕ×ℕ → Prop,
      ((s.config S c).loopPairs idx R n).card ≤ loopCharge (s.r J) := by
  filter_upwards [s.eventually_loop_card_le_on_cell S c hcov] with J h n hn idx R
  apply h n hn
  apply Stream.isLoopFamily_of_index idx
  · exact fun z hz ↦ (s.config S c).raw_of_rows idx R n (mem_filter.mp hz).1
  · exact fun z hz ↦ (mem_filter.mp hz).2

def loopFrac (J : ℕ) : ℝ := (1 + (loopCharge (s.r J):ℝ)) / s.L J

theorem loopFrac_nonneg (J : ℕ) : 0 ≤ s.loopFrac J := by unfold loopFrac; positivity [s.Lpos J]

theorem loopFrac_tendsto (hF : ∀ k, (32:ℝ)^(k^2) ≤ F k) : Tendsto s.loopFrac atTop (𝓝 0) := by
  have h1 : Tendsto (fun J ↦ (1:ℝ)/s.L J) atTop (𝓝 0) := tendsto_const_nhds.div_atTop s.L_tendsto
  have h2 := s.loop_budget_div_L hF
  unfold loopFrac loopCharge
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_div,zero_add] using h1.add h2

/-- A ledger that already pays the full trim charge also pays the loop charge
needed by `loopFrac_tendsto`. -/
theorem loopFrac_tendsto_of_charge {W : ℕ → ℕ}
    (hF : ∀ k, (trimCharge W loopCharge k)^2 ≤ F k) : Tendsto s.loopFrac atTop (𝓝 0) := by
  apply s.loopFrac_tendsto
  intro k
  apply le_trans _ (hF k)
  have hcharge : (2:ℝ)*32^(k^2) ≤ trimCharge W loopCharge k := by
    unfold trimCharge loopCharge
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have h1 : (1:ℝ) ≤ 32^(k^2) := one_le_pow₀ (by norm_num)
  have h1' : 1 ≤ trimCharge W loopCharge k := by linarith only [h1,hcharge]
  exact (by linarith only [h1,hcharge] : (32:ℝ)^(k^2) ≤ trimCharge W loopCharge k).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ h1' (by decide : 1≤2))

/-- The exact normalised loop term in the graph's lower expected-mass estimate. -/
theorem eventually_loopFrac (hcov : s.LoopCovers16 S c) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S c).cell (J+1), ∀ idx : ℕ → ℕ, ∀ R : ℕ×ℕ → Prop,
      (1 + (((s.config S c).loopPairs idx R n).card:ℝ)) / Real.log n ≤ s.loopFrac J := by
  filter_upwards [s.eventually_loopPairs S c hcov] with J h n hn idx R
  have hnQ : s.Q J ≤ n := (mem_Ico.mp ((s.config_cell_succ S c J) ▸ hn)).1
  exact div_le_div₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr (h n hn idx R)) 1)
    (s.Lpos J) (Real.log_le_log (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))) (Nat.cast_le.mpr hnQ))

/-- The *exact* error expression from `Stream.Residual.pass` is at most the
vanishing scheduled trim tolerance times the target logarithm. -/
theorem eventually_pass_loss (W : ℕ → ℕ) (hcov : s.LoopCovers16 S c) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S c).cell (J+1), ∀ (idx : ℕ → ℕ) (R : ℕ×ℕ → Prop),
    ∀ cut w : ℕ, w ≤ W (s.r J) →
      (((s.config S c).loopPairs idx R n).card:ℝ) + 2*((4*s.ldPower J*s.ldPower J:ℕ):ℝ)*w +
        2*((s.farList cut J).card:ℝ)*(((4*s.ldPower J*s.ldPower J+s.ldPower J)*w:ℕ):ℝ) ≤
      s.trimTolerance W loopCharge J * Real.log n := by
  filter_upwards [s.eventually_loopPairs S c hcov] with J h n hn idx R cut w hw
  have hnQ : s.Q J ≤ n := (mem_Ico.mp ((s.config_cell_succ S c J) ▸ hn)).1
  have h' := s.trimTolerance_loss W loopCharge hnQ (s.card_farList_le cut J) hw
    (Nat.cast_le.mpr (h n hn idx R))
  push_cast at *
  linarith only [h']

/-- Size premise for the union of far-row roots at any target in the cell.
Also bounds graph vertices by taking the smaller bound `n+1`. -/
theorem twice_target_le_power {J n : ℕ} (hn : n < s.Q (J+1)) :
    2*((n:ℝ)+1) ≤ s.ldRoot J ^ s.ldPower J := by
  set Q := (s.Q (J+1):ℝ)
  have hQ : (2:ℝ) ≤ Q := Nat.cast_le.mpr (s.posQ _)
  have hnn : (n:ℝ)+1 ≤ Q := by dsimp [Q]; exact_mod_cast hn
  calc 2*((n:ℝ)+1) ≤ Q*Q := by gcongr
       _ = Q^2 := (pow_two Q).symm
       _ ≤ Q^32 := pow_le_pow_right₀ (by linarith only [hQ]) (by omega)
       _ ≤ _ := s.ldPower_lower J

end
end Erdos66.Sliding.Chain
