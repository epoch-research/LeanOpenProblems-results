import Submission.GraphHalfStream
import Submission.HeavyMultiplicity
import Submission.MaskedHalf
import Submission.ScheduledHalf
import Submission.ScheduleResidual

/-! # Stage-uniform graph moments of the calibrated physical half-rows -/

namespace Erdos66.Stream.NearGraphStats
open Finset Filter Topology ProductBernoulli Sliding

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
noncomputable section

/-- Near graph membership, constant on the target stage. -/
abbrev Near (J : ℕ) := GraphHalf.symmList (ScheduledHalf.TStage s J)

variable (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)
local notation "C" => s.config S col

/-- All quantities needed by the moment-dependent part of the finite graph witness. -/
def Point (p : Key → ℝ) (W τ : ℝ) (J n : ℕ) : Prop :=
  let E := (C).graphKeys s.stage (Near s J) n
  let μ := ∑ e ∈ E, coeff p e
  s.L J/4 ≤ μ ∧ ((1-τ)*Real.log n ≤ 2*μ ∧ 2*μ ≤ (1+τ)*Real.log n) ∧
    Real.exp W * (∑ e ∈ E, (C).extra s.stage (Near s J) n e * coeff p e) ≤ τ*μ/2

/-- Packed statement at all targets of a stage, for use even before restricting
it to a finite graph universe. -/
def Achieves (p : Key → ℝ) (W : ℕ → ℝ) : Prop :=
  ∃ τ : ℕ→ℝ, (∀ J,0≤τ J) ∧ Tendsto τ atTop (𝓝 0) ∧
    ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1), Point s S col p (W J) (τ J) J n

theorem of_halves (p : Key → ℝ) (hp : Legal p) (W : ℕ → ℝ) (hW : ∀ J,0≤W J)
    (hpin : ∀ r,Multiplicity.Pinned ((C).S r) ((C).color r) ((C).B r))
    {a b c : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hH : ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1),
      |(∑ ij ∈ ScheduledHalf.TStage s J, HalfRows.pairMass C p n ij)/Real.log n-1/2| ≤ a J)
    (hM : ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1),
      Real.exp (W J)*((∑ ij ∈ ScheduledHalf.TStage s J, HalfRows.subMass C p (GraphHalf.collision C) n ij)/Real.log n) ≤ b J)
    (hloop : ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1),
      (1+(((C).loopPairs s.stage (Near s J) n).card:ℝ))/Real.log n ≤ c J) : Achieves s S col p W := by
  classical
  let τ (J : ℕ) : ℝ := 2*|a J|+16*|b J|+|c J|
  have ht : Tendsto τ atTop (𝓝 0) := by
    simpa [τ] using ((ha.abs.const_mul 2).add (hb.abs.const_mul 16)).add hc.abs
  have hv : (C).ValidIndex s.stage := fun i x hx => ((s.mem_cell S col).mp hx.1).2
  have hB (r) : 0<(C).B r := Nat.zero_lt_one.trans (s.aug_pos r)
  have hm : Monotone (place (C).B) := monotone_nat_of_le_succ fun r => by
    rw [PeriodRows.place_succ]; exact Nat.le_mul_of_pos_right _ (hB r)
  refine ⟨τ,fun J => by dsimp[τ]; positivity,ht,?_⟩
  filter_upwards [hH,hM,hloop,ht.eventually_le_const (show (0:ℝ)<1/2 by norm_num)] with J hH hM hloop ht n hn
  have hq := (mem_Ico.mp (show n ∈ Ico (s.Q J) (s.Q (J+1)) by rwa [s.config_cell_succ] at hn)).1
  have hlog : s.L J ≤ Real.log n := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (s.posQ J))) (Nat.cast_le.mpr hq)
  have hs (u) (hu : u∈ScheduledHalf.TStage s J) : u.1≤u.2 := ScheduledHalf.sorted_of_mem_T s
    (by rwa [ScheduledHalf.T_eq_TStage_of_mem_cell s S col hn] : u∈ScheduledHalf.T s n)
  obtain ⟨hmin,hstat,hrare⟩ := GraphHalf.certify_moments C s.stage p hp hv hm n _ hs
    (Multiplicity.hbad_of_pins hB (fun _ _ _ _ r _ => hpin r)) ((s.Lpos J).trans_le hlog) (hW J)
    ((hH n hn).trans (le_abs_self _)) ((hM n hn).trans (le_abs_self _)) ((hloop n hn).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) le_rfl ht
  exact ⟨(div_le_div_of_nonneg_right hlog (by norm_num)).trans hmin,hstat,hrare⟩

/-- The only two quantities furnished by the regular and marked half-row approximation. -/
def Halves (p : Key → ℝ) (W : ℕ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1),
      |(∑ ij ∈ ScheduledHalf.TStage s J, HalfRows.pairMass C p n ij)/Real.log n-1/2| ≤ a J ∧
      Real.exp (W J)*((∑ ij ∈ ScheduledHalf.TStage s J, HalfRows.subMass C p (GraphHalf.collision C) n ij)/Real.log n) ≤ b J

def LoopControl : Prop := ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
  ∀ᶠ J in atTop, ∀ n ∈ (C).cell (J+1), (1+(((C).loopPairs s.stage (Near s J) n).card:ℝ))/Real.log n ≤ c J

theorem of_inputs {p : Key → ℝ} (hp : Legal p) {W : ℕ → ℝ} (hW : ∀ J,0≤W J)
    (hpins : ∀ r,Multiplicity.Pinned ((C).S r) ((C).color r) ((C).B r))
    (h : Halves s S col p W) (hloop : LoopControl s S col) : Achieves s S col p W := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  obtain ⟨c,hc,hh'⟩ := hloop
  exact of_halves s S col p hp W hW hpins ha hb hc (hh.mono fun _ hu n hn => (hu n hn).1)
    (hh.mono fun _ hu n hn => (hu n hn).2) hh'

/-- Finite-prefix form matching `PointWitness.of_profiles` exactly. -/
theorem Achieves.for_slices {p W} (h : Achieves s S col p W) :
    ∃ τ : ℕ→ℝ, (∀ J,0≤τ J) ∧ Tendsto τ atTop (𝓝 0) ∧
      ∀ᶠ J in atTop, ∀ N n, n∈s.targetSlice J N → Point s S col p (W J) (τ J) J n := by
  obtain ⟨τ,h₀,hl,hu⟩ := h
  refine ⟨τ,h₀,hl,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with J hJ h1 N n hn
  exact hJ n (by rw [s.config_cell_succ]; exact mem_Ico.mpr <| s.target_bounds (by omega) (mem_filter.mp hn).2)

end
end Erdos66.Stream.NearGraphStats
