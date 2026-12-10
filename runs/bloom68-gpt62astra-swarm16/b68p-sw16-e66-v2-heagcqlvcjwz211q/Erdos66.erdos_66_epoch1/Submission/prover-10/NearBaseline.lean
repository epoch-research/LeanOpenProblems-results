import Submission.ArchHalf
import Submission.ScheduledHalf

/-! # Uniform half-antidiagonal baseline on the near rows

Every retained row lies in the lower half, rows are disjoint, and the only
possibly omitted part has first summand below the enlarged period `Q(hi J)`.
Thus the arcsine convolution controls the baseline without any hypotheses on
the masks, colors, or the selector law.
-/

namespace Erdos66.Stream.NearBaseline

open Filter Finset Erdos66.Sliding HalfRows ScheduledHalf
open scoped Topology

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
  (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)

noncomputable section

local notation "Cₛ" => s.config S col

private def unionRows (T : Finset (ℕ × ℕ)) (n : ℕ) :=
  T.biUnion (fun z ↦ row Cₛ z.1 z.2 n)

private theorem rows_sum (T : Finset (ℕ × ℕ)) (n : ℕ) :
    ∑ a ∈ unionRows s S col T n, kernel n a = baseline Cₛ T n := by
  apply sum_biUnion
  intro u hu v hv huv
  apply Finset.disjoint_left.mpr
  intro a hau hav
  obtain ⟨_,ha,hb⟩ := (mem_row Cₛ).mp hau
  obtain ⟨_,hc,hd⟩ := (mem_row Cₛ).mp hav
  rw [s.mem_cell S col] at ha hb hc hd
  exact huv (Prod.ext (ha.2.symm.trans hc.2) (hb.2.symm.trans hd.2))

private theorem unionRows_upper (T : Finset (ℕ × ℕ)) (n : ℕ) :
    unionRows s S col T n ⊆ range (n / 2 + 1) := by
  intro a ha
  obtain ⟨ij,_,h⟩ := mem_biUnion.mp ha
  exact mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_row Cₛ).mp h).1)

/-- The baseline of any family of physical rows is part of one arcsine convolution. -/
theorem baseline_mem_Icc (T : Finset (ℕ × ℕ)) (n : ℕ) :
    baseline Cₛ T n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ kernel_nonneg ..)),?_⟩
  rw [← rows_sum s S col T n]
  have hsub : unionRows s S col T n ⊆ range (n+1) :=
    (unionRows_upper s S col T n).trans (range_mono (by omega))
  calc
    _ ≤ ∑ a ∈ range (n+1),kernel n a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ kernel_nonneg n a)
    _ = 1 := by simpa only [kernel,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using Arch.arc_conv n

/-- Every central summand of the lower half has its physical stages in the fixed list. -/
theorem row_cover {a n J : ℕ} (hn : n ∈ (Cₛ).cell (J+1))
    (hmin : s.Q (s.hi J) ≤ a) (hmax : a ≤ n/2) :
    ∃ ij ∈ TStage s J, a ∈ row Cₛ ij.1 ij.2 n := by
  have hn' := Finset.mem_Ico.mp (s.config_cell_succ S col J ▸ hn)
  have he := s.epoch_eq_of_bounds hn'.1 hn'.2
  have hab : a ≤ n-a := by omega
  have hs : a+(n-a)=n := by omega
  have h0a := (s.Qmono.monotone (Nat.zero_le (s.hi J))).trans hmin
  have h0b := h0a.trans hab
  have hj : s.epoch (n-a) ≤ J := he ▸ s.epoch_mono (Nat.sub_le n a)
  have hiJ : s.hi J ≤ s.epoch a := Nat.le_findGreatest ((s.prefix_lt_index _).le.trans hmin) hmin
  have hnear : s.hi (s.epoch (n-a)) ≤ s.epoch a := (Nat.sub_le_sub_right hj 2048).trans hiJ
  refine ⟨(s.epoch a+1,s.epoch (n-a)+1),?_, (mem_row _).mpr ⟨hmax,?_,?_⟩⟩
  · rw [← T_eq_TStage_of_mem_cell s S col hn]
    exact (mem_T_succ s).mpr ⟨s.mem_nearList hab hs h0b hnear,hnear⟩
  · simpa only [s.config_cell_succ,mem_Ico] using s.epoch_bounds h0a
  · simpa only [s.config_cell_succ,mem_Ico] using s.epoch_bounds h0b

/-- A stagewise envelope for the difference from half the full normalized mass. -/
noncomputable def budget (J : ℕ) : ℝ :=
  2 * Real.sqrt (2 * ((s.Q (s.hi J) : ℝ) / s.Q J)) + 1 / ((s.Q J / 2 : ℕ) + 1 : ℝ)

theorem budget_nonneg (J : ℕ) : 0 ≤ budget s J := by unfold budget; positivity

theorem budget_tendsto : Tendsto (budget s) atTop (𝓝 0) := by
  have h₁ := (s.period_ratio_tendsto.const_mul 2).sqrt.const_mul 2
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
    ((Nat.tendsto_div_const_atTop (by decide : 2 ≠ (0:ℕ))).comp s.Qmono.tendsto_atTop)
  unfold budget
  simpa only [Function.comp_apply, mul_zero, Real.sqrt_zero, add_zero] using h₁.add h₂

/-- No assumption of large `J` is needed for this explicit bound. -/
theorem stage_bound {n J : ℕ} (hn : n ∈ (Cₛ).cell (J+1)) :
    |baseline Cₛ (TStage s J) n - 1/2| ≤ budget s J := by
  classical
  let U := unionRows s S col (TStage s J) n
  let q := min (s.Q (s.hi J)) (n/2+1)
  have hq : q ≤ n/2+1 := min_le_right ..
  have hu : Ico q (n/2+1) ⊆ U := by
    intro a ha
    have hl : q ≤ a := (Finset.mem_Ico.mp (show a ∈ Ico q (n/2+1) from ha)).1
    have hah : a<n/2+1 := (mem_Ico.mp (show a ∈ Ico q (n/2+1) from ha)).2
    have hm : s.Q (s.hi J) ≤ a := by change min _ _ ≤ a at hl; omega
    change a ∈ (TStage s J).biUnion (fun z ↦ row Cₛ z.1 z.2 n)
    rw [Finset.mem_biUnion]
    exact row_cover s S col hn hm (by omega)
  have hQn := (mem_Ico.mp (s.config_cell_succ S col J ▸ hn)).1
  have hn0 : 0 < n := (lt_trans Nat.zero_lt_one (s.posQ J)).trans_le hQn
  have hpre := Arch.arc_conv_prefix_le_sqrt hn0 hq
  have hfrac : (q:ℝ)/n ≤ (s.Q (s.hi J):ℝ)/s.Q J := by
    apply div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_left ..))
      (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))) (Nat.cast_le.mpr hQn)
  have hpre' : ∑ a ∈ range q, kernel n a ≤ 2 * Real.sqrt (2 * ((s.Q (s.hi J):ℝ)/s.Q J)) :=
    hpre.trans (by gcongr)
  have hupper := sum_le_sum_of_subset_of_nonneg (unionRows_upper s S col (TStage s J) n)
    (fun a _ _ ↦ kernel_nonneg n a)
  have hlower := sum_le_sum_of_subset_of_nonneg hu (fun a _ _ ↦ kernel_nonneg n a)
  have hid := sum_range_add_sum_Ico (kernel n) hq
  have hhalf := Arch.arc_conv_half n
  change (∑ a ∈ range (n/2+1),kernel n a) = _ at hhalf
  have hdiag := Arch.arc_diag_le n
  have hrec : 1/((n/2 : ℕ)+1:ℝ) ≤ 1/((s.Q J/2 : ℕ)+1:ℝ) := by
    exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      (add_le_add_left (Nat.cast_le.mpr (Nat.div_le_div_right (c:=2) hQn)) 1)
  have hd0 : 0 ≤ (if Even n then Arch.arc (n/2)^2 else 0) := by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hsum : (∑ a ∈ U,kernel n a) = baseline Cₛ (TStage s J) n := rows_sum ..
  change (∑ a ∈ U,kernel n a) ≤ _ at hupper
  rw [hsum] at hupper hlower
  unfold budget
  apply abs_le.mpr
  constructor
  · have : 0 ≤ 1/((s.Q J/2 : ℕ)+1:ℝ) := one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    linarith only [hlower,hid,hhalf,hpre',hd0,this]
  · have : 0 ≤ 2 * Real.sqrt (2 * ((s.Q (s.hi J):ℝ)/s.Q J)) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    linarith only [hupper,hhalf,hdiag,hrec,this,hd0]

/-- Convenience version for a target-indexed list. -/
theorem target_bound {n J : ℕ} (hn : n ∈ (Cₛ).cell (J+1)) :
    |baseline Cₛ (T s n) n - 1/2| ≤ budget s J := by
  rw [T_eq_TStage_of_mem_cell s S col hn]
  exact stage_bound s S col hn

/-- Bound the full symmetrized baseline, uniformly in a cell. -/
theorem stage_double_bound {n J : ℕ} (hn : n ∈ (Cₛ).cell (J+1)) :
    |2 * baseline Cₛ (TStage s J) n - 1| ≤ 2 * budget s J := by
  rw [show (2:ℝ)*baseline Cₛ (TStage s J) n - 1 =
        2 * (baseline Cₛ (TStage s J) n - 1/2) by ring,abs_mul,abs_of_pos zero_lt_two]
  gcongr
  exact stage_bound s S col hn

end
end Erdos66.Stream.NearBaseline
