import Submission.CostRowSchedule
import Submission.ResidualGround
import Submission.StreamCost
import Submission.CutRows

/-! # Residual probability and neighborhood mass in a scheduled stream

Every tail is applied in the finite Bernoulli model, with a large but fixed
horizon that can be unrelated to the slice containing the target of the tail.
The `Inputs` only concern deterministic masks and one-sided scalar caps. -/
namespace Erdos66.ScheduledRisk
open Finset Filter Real Erdos66.Stream Sliding ProductBernoulli
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ}
variable (s : Chain Good F) (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)

/-- The retained ordered rows are the symmetrization of the sorted near list. -/
abbrev Near (J : ℕ) (u : ℕ × ℕ) : Prop := u ∈ CutRows.TStage s J ∨ u.swap ∈ CutRows.TStage s J

abbrev edges (J n : ℕ) := (s.config S col).graphKeys s.stage (Near s J) n

/-- Local deterministic inputs. The cutoff and the rank parameter `W` here
are for the residual loss; `W` need not be the sharp near-edge bound. -/
structure Inputs (G : ℕ → ℕ) (θ : ℕ → ℝ) (cut : ℕ) (W : ℕ → ℕ) : Prop where
  counts : CountsHyp (s.config S col) G
  rank : ∀ k : ℕ, ((k:ℝ)+1)^2 ≤ F k
  theta_nonneg : ∀ i, 0 ≤ θ i
  admissible : ∀ i, Cost.admissible (s.config S col) i (θ i)
  envelope : ∀ i ≥ cut, Cost.Envelope (s.config S col) G (i+1) (s.X i)
  loss : ∀ i ≥ cut, weightLoss G ((s.config S col).lo (i+1)) ((i+1)+1) ≤ W (s.r i)
  weight_mono : Monotone W

/-- Exponent slack in a form usable with integer-power graph estimates. -/
private theorem exp_slack {X Z : ℝ} (hX : 1 ≤ X) (hZ : log X ≤ Z) (k : ℕ) (hk : k ≤ 10) :
    exp ((-10)*Z) ≤ (X^k)⁻¹ := by
  have hx : 0 < X := by linarith
  calc exp ((-10)*Z) ≤ exp (-(k*log X)) := by
         apply exp_le_exp.mpr
         have hc : (k:ℝ) ≤ 10 := by exact_mod_cast hk
         linarith only [hZ, mul_le_mul_of_nonneg_right hc (log_nonneg hX)]
       _ = _ := by rw [exp_neg, exp_nat_mul, exp_log hx]

private lemma filterL (C : Configuration) (i j n : ℕ) (v : Key) :
    (C.rawPairs i j n).filter (fun z => C.key i z.1 = v) = C.fiber i j n (some v) none := by
  ext z; simp [Configuration.mem_fiber]

private lemma filterR (C : Configuration) (i j n : ℕ) (v : Key) :
    (C.rawPairs i j n).filter (fun z => C.key j z.2 = v) = C.fiber i j n none (some v) := by
  ext z; simp [Configuration.mem_fiber]

private lemma filterLR (C : Configuration) (i j n : ℕ) (e : Key × Key) :
    (C.rawPairs i j n).filter (fun z => C.pairKey i j z = e) = C.fiber i j n (some e.1) (some e.2) := by
  ext z; simp [Configuration.mem_fiber,Configuration.pairKey,Prod.ext_iff]

private lemma target_size {n J : ℕ} (hn : n < s.Q (J+1)) :
    2*((n:ℝ)+1) ≤ s.ldRoot J ^ s.ldPower J := by
  let Q := (s.Q (J+1):ℝ)
  have hQ : 2 ≤ Q := Nat.cast_le.mpr (s.posQ _)
  have hnq : (n:ℝ)+1 ≤ Q := by dsimp [Q]; exact_mod_cast (show n+1 ≤ s.Q (J+1) from hn)
  calc
    _ ≤ Q*Q := by apply mul_le_mul hQ hnq <;> positivity
    _ = Q^2 := by ring
    _ ≤ Q^32 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := s.ldPower_lower J

private lemma cut_T {J n : ℕ} (hn : s.epoch n = J) :
    CutRows.TStage s J = ((s.nearList n).filter (fun ij ↦ s.hi ij.2 ≤ ij.1)).image (fun ij ↦ (ij.1+1,ij.2+1)) :=
  by simp only [CutRows.TStage,Chain.nearList,hn]

private lemma cut_T_card (J : ℕ) : (CutRows.TStage s J).card ≤ 4098 := by
  unfold CutRows.TStage
  exact card_image_le.trans ((card_filter_le ..).trans (card_image_le.trans_eq (by norm_num)))

variable {s S col} {θ : ℕ → ℝ} {G W : ℕ → ℕ} {cut : ℕ}
variable (D : Inputs s S col G θ cut W) (p : Key → ℝ) (hp : Legal p)
variable (hθ : ∀ i x, x ∈ (s.config S col).cell i → p ((s.config S col).key i x) ≤ θ i)
include D hp hθ

/-- Both directional fiber costs, summed over every retained row, uniformly
in the choice of the (possibly huge) ground of the Bernoulli sample. -/
theorem neighbor_tenth : ∀ᶠ J : ℕ in atTop, ∀ n, s.epoch n = J → ∀ (U : Finset Key) (v : Key),
    (selLaw U p hp).neighbor (edges s S col J n) id v ≤ (s.ldRoot J ^ 3)⁻¹ := by
  let C := s.config S col
  filter_upwards [s.costRow_nearList_physical S col cut, (s.ldRoot_tendsto D.rank).eventually_ge_atTop 8196] with J hnear hX n hn U v
  have hX1 := s.ldRoot_ge_one J
  have hcs (u) (hu : u ∈ CutRows.TStage s J) (v : Key) :
      ((C.rawPairs u.1 u.2 n).filter (fun z => C.key u.1 z.1 = v)).card * θ u.2 ≤ (s.ldRoot J ^ 10)⁻¹ ∧
      ((C.rawPairs u.1 u.2 n).filter (fun z => C.key u.2 z.2 = v)).card * θ u.1 ≤ (s.ldRoot J ^ 10)⁻¹ := by
    obtain ⟨i,j,rfl,r⟩ := hnear hn ((cut_T s hn) ▸ hu)
    rw [filterL,filterR]
    exact ⟨(Cost.left_cost D.counts n v r.lows r.highs (D.admissible _) (D.envelope i r.cut_le)
      (D.envelope j (r.cut_le.trans r.ordered)) r.scales).trans (exp_slack hX1 r.root_right 10 le_rfl),
        (Cost.right_cost D.counts n v r.lows r.old_top (D.admissible _) (D.envelope i r.cut_le)).trans
          (exp_slack hX1 r.root_left 10 le_rfl)⟩
  refine Residual.near_neighbor C U p hp (Ground.graph_in_symmetrization _) θ D.theta_nonneg
    (fun u hu z hz => hθ _ _ (Configuration.mem_rawPairs.mp hz).2.1.1)
    (fun u hu z hz => hθ _ _ (Configuration.mem_rawPairs.mp hz).2.2.1)
    _ hX1 ?_ (fun u hu v => (hcs u hu v).1) (fun u hu v => (hcs u hu v).2) v
  have hcard : ((CutRows.TStage s J).card:ℝ) ≤ 4098 := by exact_mod_cast cut_T_card s J
  calc
    _ ≤ s.ldRoot J := by linarith
    _ = (s.ldRoot J)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hX1 (by decide)

/-- The bound on incident mass required by the lower-tail graph inequality. -/
theorem neighbor_half : ∀ᶠ J : ℕ in atTop, ∀ n, s.epoch n = J → ∀ (U : Finset Key) (v : Key),
    (selLaw U p hp).neighbor (edges s S col J n) id v ≤ 1/2 := by
  filter_upwards [neighbor_tenth D p hp hθ, (s.ldRoot_tendsto D.rank).eventually_ge_atTop 2] with J h hX n hn U v
  apply (h n hn U v).trans
  have h1 := s.ldRoot_ge_one J
  have h3 : (2:ℝ) ≤ s.ldRoot J ^ 3 := hX.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)))
  simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) h3

/-- Trivial-size versus small-neighbor split on each of the genuinely distant
old/new pairs. -/
theorem far_risk : ∀ᶠ J : ℕ in atTop, ∀ n, n < s.Q (J+1) → ∀ (U : Finset Key) u, u ∈ s.farList cut J →
    let q := s.ldPower J
    let C := s.config S col
    prob U p {x | (4*q*q+q)*W (s.r J) < (C.selectedRow u.1 u.2 n x).card} ≤ 3/(s.ldRoot J ^ q)^2 := by
  let C := s.config S col
  filter_upwards [s.costRow_farList_physical S col cut, (s.ldRoot_tendsto D.rank).eventually_ge_atTop 2] with J hrows hX n hn U u hu
  obtain ⟨i,j,rfl,r⟩ := hrows hu
  let q := s.ldPower J
  have hq : 1 ≤ q := by change 0<4096*(s.r J+1)^2; positivity
  have hX1 := s.ldRoot_ge_one J
  have hEi := D.envelope i r.cut_le
  have hEj := D.envelope j (r.cut_le.trans r.ordered)
  apply C.prob_far_row r.distinct n q (W (s.r J)) U p hp (D.theta_nonneg _) (D.theta_nonneg _) hq hX
    (fun z hz => hθ _ _ (Configuration.mem_rawPairs.mp hz).2.1.1)
    (fun z hz => hθ _ _ (Configuration.mem_rawPairs.mp hz).2.2.1)
  · exact (Cost.far_cost D.counts n r.lows r.old_top r.far_top (D.admissible _) (D.admissible _)
      hEi hEj r.scales).trans (exp_slack hX1 r.root_right 2 (by decide))
  · intro v; right; rw [filterL]
    exact (Cost.left_cost D.counts n v r.lows r.highs (D.admissible _) hEi hEj r.scales).trans
      (exp_slack hX1 r.root_right 3 (by decide))
  · intro v; rw [filterR]
    rcases r.pinned_or_slack with h | h
    · exact Or.inl (D.counts.right_fiber_le_one n v h)
    · exact Or.inr ((Cost.right_cost D.counts n v r.lows r.old_top (D.admissible _) hEi).trans
        (exp_slack hX1 h 3 (by decide)))
  · intro e _; rw [filterLR]
    exact (D.counts.weight_le n e.1 e.2 r.lows).trans ((D.loss i r.cut_le).trans
      (D.weight_mono (s.rank_mono (r.ordered.trans r.right_le))))
  · exact target_size s hn

/-- Actual, uncompressed bad event passed to the stage certificate. -/
abbrev residual (U : Finset Key) (cap : ℕ) (J N : ℕ) (WJ : ℕ) : Set (Finset Key) :=
  Residual.bad (s.config S col) U p hp (s.targetSlice J N) (fun _ => s.farList cap J)
    (edges s S col J) (s.ldPower J) WJ

/-- Probability bound for the far contribution and the matching loss, with
only the previously established rough *upper* calibration needed here. -/
theorem residual_risk : ∀ᶠ J : ℕ in atTop, ∀ (N : ℕ) (U : Finset Key),
    (∀ n ∈ s.targetSlice J N, (∑ e ∈ edges s S col J n, coeff p e) * 2 ≤ 2*log n) →
    prob U p (residual (s:=s) (S:=S) (col:=col) p hp U cut J N (W (s.r J))) ≤ exp (-(J:ℝ)) := by
  let C := s.config S col
  filter_upwards [neighbor_tenth D p hp hθ, far_risk D p hp hθ,
    s.ldRoot_dominates D.rank 2 (by norm_num), eventually_ge_atTop 1] with J hneigh hfar hlog h1 N U hsum
  have shapes n (hn : n ∈ s.targetSlice J N) : s.epoch n=J ∧ n < s.Q (J+1) :=
    let hs := (mem_filter.mp hn).2
    ⟨hs,(s.target_bounds (by omega) hs).2⟩
  have hq : 1 ≤ s.ldPower J := by change 0<4096*(s.r J+1)^2; positivity
  apply le_trans (Residual.stage_bound C U p hp (s.targetSlice J N) (fun _ => s.farList cut J) (edges s S col J)
    (L:=(s.farList cut J).card) (s.ldRoot_ge_one J) hq (fun n _ _ he => (C.edge_size _ _ _ he).le) ?_ ?_
    (fun n hn v => hneigh n (shapes n hn).1 U v) (fun _ _ => le_rfl)
    (fun n hn u hu => hfar n (shapes n hn).2 U u hu)) (s.residual_decay _ (s.card_targetSlice J N) (s.card_farList_le cut J))
  · intro n hn
    apply Residual.graph_size C
    have ht := target_size s (shapes n hn).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro n hn
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (lt_trans Nat.zero_lt_one (s.posQ _))
      (s.target_bounds (by omega) (shapes n hn).1).1)
    have hnl : log n ≤ s.L (J+1) := log_le_log hnp (Nat.cast_le.mpr (shapes n hn).2.le)
    linarith [hsum n hn]

end
end Erdos66.ScheduledRisk
