import Submission.Proof66.Work66.WeightedHalf
import Submission.Proof66.Work66.NearGeom
import Submission.Proof66.Work66.Stage

/-! The unmasked geometric baseline has half the full antidiagonal mass. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset HasAntidiagonal Real Filter
open scoped Topology Classical
namespace E66.Layout
variable (L : Layout)

/-- Fractional baseline of one near component. No masks or gates enter this sum. -/
def baseMass (w : ℕ→ℝ) (i j n : ℕ) : ℝ := E66.WeightedHalf.total w (L.basePairs i j n)

/-- Nonnegative weights make every base component a subsum of the full convolution. -/
lemma baseMass_le_sumConv {w : ℕ→ℝ} {i j : ℕ} (n : ℕ) (hij : i ≤ j) (hw : ∀ a, 0 ≤ w a) :
    L.baseMass w i j n ≤ AdditiveCombinatorics.sumConv w w n := by
  apply E66.WeightedHalf.total_mono hw
  rintro ⟨a,b⟩ h; exact HasAntidiagonal.mem_antidiagonal.2 ((L.mem_basePairs hij).1 h).1

namespace Baseline
variable {L}

private lemma near_le {a j : ℕ} (h : a ∈ nearIdx j) : a ≤ j := Nat.lt_succ_iff.1 ((Finset.mem_Ico.1 h).2)

private def geoms (L : Layout) (n j : ℕ) : Finset (ℕ×ℕ) := (nearIdx j).biUnion fun i => L.basePairs i j n
/-- Full oriented baseline. -/
def geom (L : Layout) (n : ℕ) : Finset (ℕ×ℕ) := (L.lateIdx n).biUnion fun j => geoms L n j

lemma nearby_baseMass_eq (w : ℕ→ℝ) (n : ℕ) : L.nearby (L.baseMass w) n = E66.WeightedHalf.total w (geom L n) := by
  unfold nearby baseMass E66.WeightedHalf.total geom; rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold geoms; rw [Finset.sum_biUnion]; intro a ha b hb hab
    refine Finset.disjoint_left.mpr (fun q h₁ h₂ => hab ?_)
    exact (L.stage_eq_of_inStage ((L.mem_basePairs (near_le ha)).1 h₁).2.1).symm.trans (L.stage_eq_of_inStage ((L.mem_basePairs (near_le hb)).1 h₂).2.1)
  · intro a ha b hb hab
    refine Finset.disjoint_left.mpr (fun q h₁ h₂ => hab ?_)
    obtain ⟨i,hia,hi⟩ := Finset.mem_biUnion.1 h₁; obtain ⟨k,hkb,hk⟩ := Finset.mem_biUnion.1 h₂
    exact (L.stage_eq_of_inStage ((L.mem_basePairs (near_le hia)).1 hi).2.2.1).symm.trans (L.stage_eq_of_inStage ((L.mem_basePairs (near_le hkb)).1 hk).2.2.1)

/-- Away from a strip of total width `2*m`, the center-cell cut accepts every ordered summand. -/
private lemma cut_center {a b n m : ℕ} (hm : 0 < m) (hab : a≤b) (hs : a+b=n)
    (hh : 2*a+2*m<n) : a/m<n/m/2 ∧ n/m/2≤b/m := by
  let k := n/m/2
  have h₁ : 2*k≤n/m := by simpa [k,Nat.mul_comm] using Nat.div_mul_le_self (n/m) 2
  have h₂ : n/m≤2*k+1 := by dsimp [k]; omega
  have hm₁ := Nat.mul_le_mul_right m h₁
  have hk₁ : 2*k*m≤n := hm₁.trans (Nat.div_mul_le_self n m)
  have hmax : n < (2*k+2)*m := by
    apply (Nat.div_lt_iff_lt_mul hm).1; omega
  constructor
  · apply (Nat.div_lt_iff_lt_mul hm).2
    change a<k*m; rw [add_mul, Nat.mul_assoc] at hmax; omega
  · apply (Nat.le_div_iff_mul_le hm).2
    change k*m≤b; rw [Nat.mul_assoc] at hk₁; omega

private lemma order_of_stages {a b i j : ℕ} (ha : L.InStage i a) (hb : L.InStage j b) (hij : i<j) : a<b :=
  ha.2.trans_le ((L.N_strictMono.monotone hij).trans hb.1)

/-- The only missing oriented pairs have a small endpoint or lie in the center band. -/
theorem covers_geom (n : ℕ) :
    E66.WeightedHalf.Covers n (max (L.N 0) (L.M (L.stage n))) (L.M (L.stage n)) (geom L n) := by
  constructor
  · rintro ⟨a,b⟩ hh; obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.1 hh
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨hab,hai,hbj,_,hcase⟩ := (L.mem_basePairs (near_le hi)).mp hp
    exact Finset.mem_filter.2 ⟨HasAntidiagonal.mem_antidiagonal.2 hab,
      by obtain hij|⟨rfl,hcell,hcell'⟩ := hcase
         · exact order_of_stages hai hbj hij
         · by_contra! h; exact (not_le_of_gt (hcell.trans_le hcell')) (Nat.div_le_div_right h)⟩
  · intro a b hab ha hk hm
    have h₀ : L.N 0≤a := (le_max_left ..).trans hk
    have H := L.stage_spec h₀; have H' := L.stage_spec (h₀.trans ha.le)
    let i := L.stage a; let j := L.stage b
    have hI : L.InStage i a := H; have hJ : L.InStage j b := H'
    have hlt : j ≤ L.stage n := L.stage_ge (H'.1.trans (by omega))
    have hMJ := L.M_strictMono.monotone hlt
    have hMJ' : L.M j ≤ a := hMJ.trans ((le_max_right ..).trans hk)
    have hij : i≤j := by by_contra! hh; exact ha.not_gt (order_of_stages hJ hI hh)
    have hjt : n∈L.targets j := Finset.mem_Ico.2 ⟨hJ.1.trans (by omega), by have := hJ.2; omega⟩
    refine Finset.mem_biUnion.2 ⟨j,L.mem_lateIdx_of_mem_targets hjt, Finset.mem_biUnion.2 ⟨i,Finset.mem_Ico.2 ⟨?_,by omega⟩,
       (L.mem_basePairs hij).2 ⟨hab,hI,hJ,hMJ',?_⟩⟩⟩
    · by_contra! h; have hbad : i+1+4 ≤ j := by omega
      have hl : L.N (i+1)≤L.M j := L.M_strictMono.monotone hbad
      exact (Nat.not_le_of_lt hI.2) (hl.trans hMJ')
    · obtain he|he := eq_or_lt_of_le hij
      · refine Or.inr ⟨he, ?_⟩
        change a/L.M i < n/L.M i/2 ∧ n/L.M i/2 ≤ b/L.M j
        rw [he]; exact cut_center (m:=L.M j) (L.M_pos _) ha.le hab (by omega)
      · exact Or.inl he

private lemma cutoff_limits
    (h : Tendsto (fun j : ℕ => (L.M j:ℝ) / L.N j) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((max (L.N 0) (L.M (L.stage n)) : ℕ):ℝ)/((n:ℝ)+1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((L.M (L.stage n):ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 0) := by
  have hone : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x:=(1:ℝ)))
  have h' : Tendsto (fun n : ℕ => (L.M (L.stage n):ℝ) / ((n:ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.comp L.stage_tendsto)
    · exact Filter.Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop (L.N 0)] with n hn
      change _ ≤ (_ / (L.N (L.stage n):ℝ)); apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast L.M_pos _) _
      have hh : (L.N (L.stage n):ℝ) ≤ n := by exact_mod_cast (L.stage_spec hn).1
      linarith
  have hconst : Tendsto (fun n : ℕ => (L.N 0:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hone
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hconst.add h')
    · filter_upwards [] with n; positivity
    · filter_upwards [] with n
      simp only [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by omega : max (L.N 0) (L.M (L.stage n)) ≤ L.N 0 + L.M (L.stage n))
  · simpa only [add_div, zero_add, add_zero] using h'.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hone)

/-- **Unmasked half baseline.** Inputs are just the one-point density bound, the smooth
convolution asymptotic, and the stage-separation ratio; no masking lemmas are assumed. -/
theorem tendsto_nearby_baseMass {w : ℕ→ℝ} {C : ℝ} (hw : ∀ a, 0 ≤ w a) (hC : 0 ≤ C)
    (hwC : ∀ k, w k ≤ C*Real.sqrt (Real.log ((k:ℝ)+2)) / Real.sqrt ((k:ℝ)+1))
    (hsmall : Tendsto (fun j : ℕ => (L.M j:ℝ) / L.N j) atTop (𝓝 0))
    (hconv : Tendsto (fun n : ℕ => E66.WeightedHalf.total w (antidiagonal n) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => L.nearby (L.baseMass w) n / Real.log n) atTop (𝓝 (1/2)) := by
  have ⟨hK,hM⟩ := cutoff_limits hsmall
  simpa only [nearby_baseMass_eq] using E66.WeightedHalf.half_limit hw hC hwC hK hM
    (Filter.Eventually.of_forall (covers_geom (L:=L))) hconv

end Baseline
end E66.Layout
