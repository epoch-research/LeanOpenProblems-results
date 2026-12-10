import Submission.RollBadRate26
import Submission.Control

/-! Discharging the physical exceptional count estimate on two adjacent epochs
from their realized dyadic clocks and local hue tables. -/
namespace Erdos66.Roll.BadMean26
open Finset Filter
open scoped Topology
open scoped Classical

/-- Structural stage properties consumed by the exceptional estimate. These do
not impose an asymptotic test on the model. -/
structure StageRows (M : Model) (W J C H : ℕ → ℕ) : Prop where
  layers (v : ℕ) : M.k v = 2 ^ J v
  step {t s : ℕ} : t ≤ s+1 → J t ≤ J s+1
  width {t v : ℕ} : t ≤ v → t - M.left t ≤ W v
  hueDepth {c v : ℕ} : c ≤ v → H c ≤ 2 ^ (J v + (J v)/2 + 2)
  dvd {t s : ℕ} : t ≤ s+1 → M.k t ∣ M.L s
  cap {c s : ℕ} : c ∈ M.wall s → M.k s ≤ C c
  nz (c : ℕ) {i : ℕ} : i < C c → (M.slope c i : ZMod (M.p c)) ≠ 0
  sum_nz (c : ℕ) {i j : ℕ} : i < C c → j < C c → (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0
  count (c X Y h a b : ℕ) : X < M.p c → Y < M.p c → a ≤ C c → b ≤ C c →
    ((range a).filter fun i => i ≤ h ∧ h-i < b ∧ M.collision c i (h-i) X Y).card ≤ 4*Nat.sqrt (H c)+3

variable {M : Model} {W J C H : ℕ → ℕ}

theorem StageRows.slopeOK (P : StageRows M W J C H) (t s : ℕ) : SlopeOK M t s where
  left c hc _ hi := P.nz c (hi.trans_le (P.cap hc))
  right c hc _ hi := P.nz c (hi.trans_le (P.cap hc))
  common c hc _ hi _ hj := P.sum_nz c (hi.trans_le (P.cap (mem_inter.mp hc).1))
    (hj.trans_le (P.cap (mem_inter.mp hc).2))

theorem StageRows.collisionBound (P : StageRows M W J C H) {t s v : ℕ} (ht : t ≤ v) :
    CollisionBound M t s (roundBad (J v)) := by
  intro c hc X hX Y hY h A hA
  refine (card_le_card (t := (range (M.k t)).filter fun i => i ≤ h ∧ h-i < M.k s ∧ M.collision c i (h-i) X Y) ?_).trans ?_
  · intro i hi; exact mem_filter.mpr ⟨mem_range.mpr (hA i hi).1,(hA i hi).2⟩
  · refine (P.count c X Y h (M.k t) (M.k s) hX hY (P.cap (mem_inter.mp hc).1) (P.cap (mem_inter.mp hc).2)).trans ?_
    unfold roundBad; gcongr
    have hct := (mem_Ico.mp (mem_inter.mp hc).1).2
    exact P.hueDepth (le_trans hct.le ht)

private theorem powHalf_le {i j : ℕ} (h : i ≤ j+1) : 2^i ≤ 2*2^j := by
  simpa only [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right (n:=2) (by decide) h

/-- Actual normalized count of all bad pairs, uniform in choice/order of the
adjacent charts and in the exact and cyclic target `n`. -/
theorem StageRows.density (P : StageRows M W J C H) (v t s n : ℕ)
    (ht : t ∈ Icc (v-1) v) (hs : s ∈ Icc (v-1) v) :
    (badCycle M (M.U (max t s)) n t s : ℝ) * M.den t * M.den s / M.U (max t s) ≤
      widthCap (W v) * Real.exp (-(J v:ℝ)/16) := by
  let u := min (M.left t) (M.left s)
  let d := max t s - u
  let K := 2^min (J t) (J s)
  obtain ⟨ht0,ht1⟩ := mem_Icc.mp ht
  obtain ⟨hs0,hs1⟩ := mem_Icc.mp hs
  have hts : t ≤ s+1 := by omega
  have hst : s ≤ t+1 := by omega
  have hut : u ≤ M.left t := min_le_left _ _
  have hus : u ≤ M.left s := min_le_right _ _
  have hum : u ≤ max t s := le_trans (hut.trans (M.left_le t)) (le_max_left _ _)
  have hud : u+d = max t s := Nat.add_sub_of_le hum
  have hkt : M.k t ∣ M.U u := by
    rcases le_total (M.left t) (M.left s) with h|h
    · simpa only [u,min_eq_left h,Model.L] using P.dvd (Nat.le_succ t)
    · simpa only [u,min_eq_right h,Model.L] using P.dvd hts
  have hks : M.k s ∣ M.U u := by
    rcases le_total (M.left t) (M.left s) with h|h
    · simpa only [u,min_eq_left h,Model.L] using P.dvd hst
    · simpa only [u,min_eq_right h,Model.L] using P.dvd (Nat.le_succ s)
  have dle : d ≤ W v+2 := by
    have h := P.width ht1; have h' := P.width hs1
    dsimp [d,u]; omega
  have h1 : K ∣ M.k t := by rw [P.layers]; exact pow_dvd_pow _ (min_le_left _ _)
  have h2 : K ∣ M.k s := by rw [P.layers]; exact pow_dvd_pow _ (min_le_right _ _)
  have h₁ : M.k t ≤ 2*K := by
    rw [P.layers]; apply powHalf_le
    have h := P.step hts; omega
  have h₂ : M.k s ≤ 2*K := by
    rw [P.layers]; apply powHalf_le
    have h := P.step hst; omega
  have hj : 2^(J v) ≤ 2*M.k t := by
    rw [P.layers]; exact powHalf_le (P.step (by omega))
  rw [←hud]; apply badCycle_exp (pow_pos (by decide:0<2) _) hut (hud ▸ le_max_left ..) hkt
    hus (hud ▸ le_max_right ..) hks h1 h2 h₁ h₂ (P.collisionBound ht1) (P.slopeOK t s) dle hj

/-- Enforce any desired width-dependent error in the normalized bad density. -/
noncomputable def stageGood (ε : ℕ → ℝ) : Test :=
  fun d j _ => widthCap d * Real.exp (-(j:ℝ)/16) ≤ ε d

theorem stageGood_admissible {ε : ℕ → ℝ} (hε : ∀ᶠ d in atTop, 0 < ε d) : (stageGood ε).admissible := by
  filter_upwards [hε] with d hd
  have h₁ : Tendsto (fun j : ℕ => (j:ℝ)/16) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun j : ℕ => -(j:ℝ)/16) atTop atBot := by
    simpa only [Function.comp_def,neg_div] using (tendsto_neg_atTop_atBot.comp h₁)
  have h₃ : Tendsto (fun j : ℕ => widthCap d * Real.exp (-(j:ℝ)/16)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp h₂).const_mul (widthCap d)
  filter_upwards [h₃.eventually_lt_const hd] with j hj
  exact Eventually.of_forall (fun _ => hj.le)

theorem StageRows.density_small (P : StageRows M W J C H) (ε : ℕ → ℝ) (h : M.meets W J (stageGood ε)) :
    ∀ᶠ v in atTop, ∀ t ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, ∀ n,
      (badCycle M (M.U (max t s)) n t s : ℝ) * M.den t * M.den s / M.U (max t s) ≤ ε (W v) := by
  filter_upwards [h] with v hv
  intro t ht s hs n
  exact (P.density v t s n ht hs).trans (hv _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) _ le_rfl)

end Erdos66.Roll.BadMean26
#print axioms Erdos66.Roll.BadMean26.StageRows.density_small
