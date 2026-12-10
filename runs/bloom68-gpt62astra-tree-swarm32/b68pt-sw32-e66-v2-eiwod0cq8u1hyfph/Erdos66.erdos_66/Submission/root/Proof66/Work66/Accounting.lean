import Submission.Proof66.Work66.Stats
import Submission.Proof66.Work66.StageAccounting

/-! End-to-end deterministic comparison of the true convolution and the random observables. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout
open Finset Filter AdditiveCombinatorics
open scoped Topology
variable (L : Layout)

theorem acc_middlePairs (i j n : ℕ) : Account.middlePairs L i j n = L.midPairs i j n := by
  ext ⟨a,b⟩; simp [Account.middlePairs,Account.farPairs,midPairs]; tauto

/-- The only loss beyond the three observables is the single central stage, the pin-small
pairs, and the possible diagonal representation. -/
theorem sumRep_account (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ L.lateIdx n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n) ≤ (sumRep (L.realization ω) n : ℝ) ∧
    (sumRep (L.realization ω) n : ℝ) ≤
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n) + 4*K+9 := by
  have hk' : ∀ i ∈ Account.lateIDs L n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K := by
    intro i hi h g u v
    by_cases hin : i∈L.lateIdx n
    · exact hk i hin h g u v
    · have hz : L.truePairs i i n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨a,b⟩ hp
        obtain ⟨hn,ha,hb,_⟩ := L.mem_truePairs.mp hp
        simp only [Account.lateIDs,mem_insert,mem_singleton] at hi
        exact hin (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
          mem_Ico.mpr ⟨ha.1.trans (by omega),by have := ha.2; have := hb.2; omega⟩⟩)
      simp [pairKernel,hz]
  have h := Account.sandwich L ω n K hk' 
  dsimp only at h
  simp_rw [acc_middlePairs] at h
  unfold Account.nearVal Account.farVal Account.targetStages at h
  unfold nearby distant goodObs badObs midObs lateIdx targets nearIdx farIdx
  exact_mod_cast h

theorem sumRep_sandwich (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ L.lateIdx n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    2 * L.nearby (L.goodObs ω) n ≤ (sumRep (L.realization ω) n : ℝ) ∧
    (sumRep (L.realization ω) n : ℝ) ≤
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n) + 4*K+9 := by
  have h := L.sumRep_account ω n K hk
  have hb : 0 ≤ L.nearby (L.badObs ω) n := by unfold nearby badObs; positivity
  have hm : 0 ≤ L.distant (L.midObs ω) n := by unfold distant midObs; positivity
  exact ⟨by linarith [h.1],h.2⟩

/-- Convert the four normalized observable bounds, all valid for one realization, to
the normalized ordered sum representation asymptotic. -/
theorem tendsto_of_observables (ω : L.Sample) (K : ℕ → ℕ) (c : ℝ)
    (hk : ∀ᶠ n : ℕ in atTop, ∀ i ∈ L.lateIdx n, ∀ h g u v,
      L.pairKernel i i (L.truePairs i i n) h g u v ≤ K n)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / Real.log n) atTop (𝓝 0))
    (hG : Tendsto (fun n : ℕ ↦ L.nearby (L.goodObs ω) n / Real.log n) atTop (𝓝 c))
    (hB : Tendsto (fun n : ℕ ↦ L.nearby (L.badObs ω) n / Real.log n) atTop (𝓝 0))
    (hM : Tendsto (fun n : ℕ ↦ L.distant (L.midObs ω) n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (sumRep (L.realization ω) n : ℝ)/Real.log n) atTop (𝓝 (2*c)) := by
  have h9 : Tendsto (fun n : ℕ ↦ (9:ℝ)/Real.log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul 9
  have hu := (((hG.add hB).add hM).const_mul 2).add ((hK.const_mul 4).add h9)
  simp only [add_zero,mul_zero] at hu
  apply (hG.const_mul 2).squeeze' hu
  · filter_upwards [hk] with n hn
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (L.sumRep_sandwich ω n (K n) hn).1 (Real.log_natCast_nonneg n)
  · filter_upwards [hk] with n hn
    simpa only [mul_div_assoc,add_div,Pi.add_apply,add_assoc] using
      div_le_div_of_nonneg_right (L.sumRep_sandwich ω n (K n) hn).2 (Real.log_natCast_nonneg n)

theorem abs_sumRep_error (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ L.lateIdx n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    |(sumRep (L.realization ω) n : ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n)| ≤ 4*K+9 := by
  have h := L.sumRep_account ω n K hk
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

/-- It suffices to majorize the degree for `i = stage (n/2)`. Outside the central stage
there are no equal-stage candidates at all, even prior to fixing the two cell states. -/
theorem kernel_cap_of_center (n K : ℕ)
    (hk : let k := L.stage (n/2); ∀ h g u v, L.pairKernel k k (L.truePairs k k n) h g u v ≤ K) :
    ∀ i h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K := by
  intro i h g u v
  by_cases he : i = L.stage (n/2)
  · subst i; exact hk h g u v
  · have hz : L.truePairs i i n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hp
      obtain ⟨hn,ha,hb,_⟩ := L.mem_truePairs.mp hp
      apply he
      symm; apply L.stage_eq_of_inStage
      rcases le_total a b with hor | hor
      · exact ⟨ha.1.trans (by omega),lt_of_le_of_lt (by omega) hb.2⟩
      · exact ⟨hb.1.trans (by omega),lt_of_le_of_lt (by omega) ha.2⟩
    simp [pairKernel,hz]

/-- No concentration hypotheses are involved here: after fixing a sample, the entire
accounting error is controlled deterministically by the central cell kernel. -/
theorem tendsto_accounting (ω : L.Sample) (K : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, ∀ i ∈ L.lateIdx n, ∀ h g u v,
      L.pairKernel i i (L.truePairs i i n) h g u v ≤ K n)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((sumRep (L.realization ω) n : ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n))/Real.log n)
      atTop (𝓝 0) := by
  have h9 : Tendsto (fun n : ℕ ↦ (9:ℝ)/Real.log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul 9
  have hu := (hK.const_mul 4).add h9
  simp only [mul_zero,add_zero] at hu
  apply (tendsto_const_nhds (x:=(0:ℝ))).squeeze' hu
  · filter_upwards [hk] with n hn
    exact div_nonneg (sub_nonneg.mpr (L.sumRep_account ω n (K n) hn).1) (Real.log_natCast_nonneg n)
  · filter_upwards [hk] with n hn
    have h := L.abs_sumRep_error ω n (K n) hn
    simpa only [mul_div_assoc,add_div,Pi.add_apply] using div_le_div_of_nonneg_right
      ((le_abs_self _).trans h) (Real.log_natCast_nonneg n)

/-- Convenient schedule input: an eventual square-root-log upper bound suffices. -/
theorem tendsto_accounting_of_sqrt (ω : L.Sample) (K : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, ∀ i ∈ L.lateIdx n, ∀ h g u v,
      L.pairKernel i i (L.truePairs i i n) h g u v ≤ K n)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ Real.sqrt (Real.log n)) :
    Tendsto (fun n ↦ ((sumRep (L.realization ω) n : ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n))/Real.log n)
      atTop (𝓝 0) := by
  apply L.tendsto_accounting ω K hk
  have hs : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log n))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))
  apply (tendsto_const_nhds (x:=(0:ℝ))).squeeze' hs
  · exact Eventually.of_forall (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  · filter_upwards [hK,eventually_ge_atTop (2:ℕ)] with n hkn hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast Nat.lt_of_succ_le hn)
    have hgt := Real.sqrt_pos.mpr hlog
    calc (K n : ℝ)/Real.log n ≤ Real.sqrt (Real.log n)/Real.log n :=
        div_le_div_of_nonneg_right hkn hlog.le
      _ = _ := by field_simp; nlinarith [Real.sq_sqrt hlog.le]

end E66.Layout
