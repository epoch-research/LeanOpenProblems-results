import Submission.CostRowSchedule
import Submission.LiveTail
import Submission.StreamLoopRows
import Submission.GraphLoss
import Submission.StreamResidual

/-! # The selected upper estimate on a scheduled near graph

Once the rare residual fails, trimming the activated near supports leaves a matching
that carries every selected representation up to `o(log n)`.  This estimate refers
only to the actual finite row predicate and applies on every finite target slice.
-/
namespace Erdos66.Stream.ScheduledSelected
open Finset Erdos66.Sliding Filter Topology ProductBernoulli AdditiveCombinatorics
noncomputable section

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Definitionally the same list as `ScheduledHalf.TStage`. -/
def stageRows (J : ℕ) : Finset (ℕ × ℕ) :=
  ((((range 2) ×ˢ (range 2049)).image (fun de ↦ (J-de.1-de.2,J-de.1))).filter
    (fun ij ↦ s.hi ij.2 ≤ ij.1)).image (fun ij ↦ (ij.1+1,ij.2+1))

/-- Retain exactly the finite list and its transposition. -/
def near (J : ℕ) (u : ℕ×ℕ) : Prop := u ∈ stageRows s J ∨ u.swap ∈ stageRows s J

variable (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)

theorem farHits_le {J n cut : ℕ} (hp : J ≠ 0) (hn : s.epoch n = J) (A : Finset Key)
    (hcut : ∀ a ∈ A, cut+1 ≤ a.stage) :
    (s.config S col).farHits s.stage (near s J) n A ≤
      2 * ∑ u ∈ s.farList cut J, (((s.config S col).selectedRow u.1 u.2 n A).card : ℝ) := by
  let T := stageRows s J
  let R := near s J
  have hT : ((s.nearList n).filter (fun u ↦ s.hi u.2 ≤ u.1)).image
      (fun u ↦ (u.1+1,u.2+1)) = T := by
    change stageRows s (s.epoch n) = stageRows s J
    rw [hn]
  have hj : (s.config S col).ValidIndex s.stage := fun _ _ hx ↦ ((s.mem_cell S col).mp hx.1).2
  have hRsym (i l : ℕ) : R (i,l) ↔ R (l,i) := or_comm
  have href : ∀ i ≥ cut+1, ((s.config S col).rawPairs i i n).Nonempty → R (i,i) := by
    intro i _ hlive
    left
    change (i,i) ∈ T
    rw [←hT]
    exact s.costRow_live_diagonal S col (by rwa [hn]) hlive
  have hcover : ∀ i l, cut+1 ≤ i → i < l → ¬R (i,l) →
      ((s.config S col).rawPairs i l n).Nonempty → (i,l) ∈ s.farList cut J := by
    intro i l hci hil hnot hlive
    have h := s.costRow_cover S col hci hil.le hlive
    rw [hT,hn] at h
    exact h.resolve_left (fun hnear ↦ hnot (Or.inl hnear))
  exact (s.config S col).farHits_le_of_live s.stage n R hj hRsym href A hcut (s.farList cut J) hcover

/-- The residual is written at the actual `n` and not at a profile
representative.  There is only one such event for an entire target slice. -/
abbrev residual (p : Key → ℝ) (hp : Legal p) (U : Finset Key) (cut J N w : ℕ) : Set (Finset Key) :=
  Residual.bad (s.config S col) U p hp (s.targetSlice J N) (fun _ ↦ s.farList cut J)
    ((s.config S col).graphKeys s.stage (near s J)) (s.ldPower J) w

/-- Actual-graph input to `PointWitness.of_profiles_le`. The sole input about
the magnitudes of edges is needed only on this target, after `n` is known. -/
theorem selected_hi (W : ℕ → ℕ) (hcov : s.LoopCovers16 S col) :
    ∀ᶠ J : ℕ in atTop, ∀ (cut N : ℕ) (U : Finset Key) (p : Key → ℝ) (hp : Legal p),
      (∀ a ∈ U, cut+1 ≤ a.stage) → ∀ (x : Finset Key), x ⊆ U →
        x ∉ residual s S col p hp U cut J N (W (s.r J)) → ∀ n ∈ s.targetSlice J N,
      (∀ e ∈ (s.config S col).graphKeys s.stage (near s J) n, 1+(s.config S col).extra s.stage (near s J) n e ≤ W (s.r J)) →
      ∃ M ⊆ (s.config S col).graphKeys s.stage (near s J) n, (∀ e ∈ M, e ⊆ x) ∧
        (M : Set (Finset Key)).PairwiseDisjoint id ∧
        (sumRep ((s.config S col).toSet x) n : ℝ) ≤ 2*(∑ e ∈ M, (1+(s.config S col).extra s.stage (near s J) n e)) +
          s.trimTolerance W Chain.loopCharge J * Real.log n := by
  filter_upwards [s.eventually_pass_loss S col W hcov, eventually_gt_atTop 0] with
    J hbudget hJ cut N U p hp hU x hx hgood n hn hwt
  let R := near s J
  have hn' : s.epoch n = J := (mem_filter.mp hn).2
  have hcell : n ∈ (s.config S col).cell (J+1) := by
    rw [s.config_cell_succ, mem_Ico]
    exact s.target_bounds hJ.ne' hn'
  have hfar := farHits_le s S col hJ.ne' hn' x (fun a ha ↦ hU a (hx ha))
  have hj : (s.config S col).ValidIndex s.stage := fun _ _ ha ↦ ((s.mem_cell S col).mp ha.1).2
  have hrepr := (s.config S col).sumRep_le_weighted_hits s.stage R n hj (fun i l ↦ or_comm.mp) x le_rfl hfar
  obtain ⟨M,hM,hactive,hdisj,hs⟩ := Residual.pass (s.config S col) U p hp hn hgood ((s.config S col).extra s.stage R n) hwt hrepr
  exact ⟨M,hM,hactive,hdisj,hs.trans (add_le_add_right (hbudget n hcell s.stage R cut _ le_rfl) _)⟩

end
end Erdos66.Stream.ScheduledSelected
