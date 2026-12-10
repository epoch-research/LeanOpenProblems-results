import Submission.Proof66.Work66.Base
/-! Stage windows and the bounded number of stage pairs relevant to one target. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter Finset
open scoped Topology
noncomputable section
namespace E66.Layout
variable (L : Layout)
def t (j : ℕ) := Real.log (L.M j)
def targets (j : ℕ) := Ico (L.N j) (2 * L.N (j+1))
def lateIdx (n : ℕ) := (Ico (L.stage n - 1) (L.stage n + 1)).filter (fun j => n ∈ L.targets j)
def nearIdx (j : ℕ) := Ico (j-4) (j+1)
def farIdx (j : ℕ) := Ico (L.bot j-4) (j+1)

theorem double_M_le (j : ℕ) : 2*L.M j ≤ L.M (j+1) := by
  rw [L.M_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (L.slot j).size_gt_one

theorem double_N_le (j : ℕ) : 2*L.N j ≤ L.N (j+1) := L.double_M_le (j+4)

theorem two_pow_le_M (j : ℕ) : 2^j ≤ L.M j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Nat.mul_comm]; exact (Nat.mul_le_mul_left 2 ih).trans (L.double_M_le _)

theorem t_ge (j : ℕ) : (j:ℝ)*Real.log 2 ≤ L.t j := by
  have h := Real.log_le_log (show 0<(2:ℝ)^j by positivity) (by exact_mod_cast L.two_pow_le_M j : (2:ℝ)^j ≤ L.M j)
  simpa [t,Real.log_pow] using h

theorem tendsto_t : Tendsto L.t atTop atTop := by
  apply tendsto_atTop_mono L.t_ge
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num : 1<(2:ℝ)))

theorem stage_ge {n j : ℕ} (h : L.N j ≤ n) : j ≤ L.stage n :=
  Nat.le_findGreatest ((L.self_le_N _).trans h) h

theorem stage_tendsto : Tendsto L.stage atTop atTop := by
  rw [tendsto_atTop]; intro j; filter_upwards [eventually_ge_atTop (L.N j)] with n hn using L.stage_ge hn

theorem mem_lateIdx_of_mem_targets {n j : ℕ} (hn : n ∈ L.targets j) : j ∈ L.lateIdx n := by
  obtain ⟨hj,h⟩ := mem_Ico.mp hn
  have h₁ := L.stage_ge hj
  have h₂ := (L.stage_spec ((L.N_strictMono.monotone (Nat.zero_le _)).trans hj)).1
  have h₃ := h.trans_le (L.double_N_le (j+1))
  have h₄ : L.stage n < j+2 := (L.N_strictMono.lt_iff_lt).1 (h₂.trans_lt h₃)
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),hn⟩

theorem t_le_log_of_target {j n : ℕ} (hn : n ∈ L.targets j) : L.t j ≤ Real.log n := by
  exact Real.log_le_log (by exact_mod_cast L.M_pos j) (by
    exact_mod_cast (L.M_strictMono.monotone (show j≤j+4 by omega)).trans (mem_Ico.mp hn).1)

theorem card_lateIdx_le (n : ℕ) : (L.lateIdx n).card ≤ 2 := by
  apply card_filter_le _ _ |>.trans; rw [Nat.card_Ico]; omega

theorem card_nearIdx_le (j : ℕ) : (nearIdx j).card ≤ 5 := by
  rw [nearIdx,Nat.card_Ico]; omega

theorem card_farIdx_le (j : ℕ) : (L.farIdx j).card ≤ j-L.bot j+5 := by
  rw [farIdx,Nat.card_Ico]; have := L.bot_le j; omega

theorem late_eventually {p : ℕ → Prop} (hp : ∀ᶠ j in atTop, p j) :
    ∀ᶠ n in atTop, ∀ j ∈ L.lateIdx n, p j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hp
  filter_upwards [L.stage_tendsto.eventually (eventually_ge_atTop (J+1))] with n hn j hj
  exact hJ j ((show J ≤ L.stage n - 1 by omega).trans (mem_Ico.mp (mem_filter.mp hj).1).1)

/-- Nominal observable sums over nearby stage pairs. -/
def nearby (F : ℕ → ℕ → ℕ → ℝ) (n : ℕ) := ∑ j ∈ L.lateIdx n, ∑ i ∈ nearIdx j, F i j n

def distant (F : ℕ → ℕ → ℕ → ℝ) (n : ℕ) := ∑ j ∈ L.lateIdx n, ∑ i ∈ L.farIdx j, F i j n

private theorem abs_sum_le_of_le {α : Type*} {s : Finset α} {F : α → ℝ} {c : ℝ} (h : ∀ i ∈ s, |F i| ≤ c) :
    |∑ i ∈ s,F i| ≤ s.card * c := by
  calc _ ≤ ∑ i ∈ s, |F i| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _i ∈ s, c := sum_le_sum h
       _ = _ := by simp

theorem tendsto_nearby_zero {F : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ n ∈ L.targets j, ∀ i ∈ nearIdx j, |F i j n| ≤ ε * L.t j) :
    Tendsto (fun n => L.nearby F n / Real.log n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  filter_upwards [L.late_eventually (h (ε/20) (by positivity)),eventually_gt_atTop (1:ℕ)] with n hn hpos
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hpos)
  have hinner (j : ℕ) (hj : j ∈ L.lateIdx n) : |∑ i ∈ nearIdx j,F i j n| ≤ (ε/20) * Real.log n * 5 := by
    obtain htar := (mem_filter.mp hj).2
    apply (abs_sum_le_of_le (hn j hj n htar)).trans
    have hl := L.t_le_log_of_target htar
    have ht : 0 ≤ L.t j := Real.log_nonneg (by exact_mod_cast L.M_pos j)
    nlinarith only [mul_le_mul (by exact_mod_cast card_nearIdx_le j : ((nearIdx j).card:ℝ) ≤ 5)
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ε/20)) (by positivity : 0 ≤ ε/20 * L.t j) (by norm_num : (0:ℝ) ≤ 5)]
  have hb := abs_sum_le_of_le hinner
  have hh : ((L.lateIdx n).card:ℝ) ≤ 2 := by exact_mod_cast L.card_lateIdx_le n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hL, div_lt_iff₀ hL]
  unfold nearby
  nlinarith only [hb,mul_le_mul_of_nonneg_right hh (by positivity : 0≤ ε/20 * Real.log n * 5),mul_pos he hL]
end E66.Layout

namespace E66.Layout
open Finset Filter
open scoped Topology
variable (L : Layout)
theorem tendsto_distant_zero {F : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ n ∈ L.targets j, ∀ i ∈ L.farIdx j,
      |F i j n| ≤ ε * L.t j / ((j-L.bot j+5:ℕ):ℝ)) :
    Tendsto (fun n => L.distant F n / Real.log n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  filter_upwards [L.late_eventually (h (ε/4) (by positivity)),eventually_gt_atTop (1:ℕ)] with n hn hpos
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hpos)
  have hinner (j : ℕ) (hj : j ∈ L.lateIdx n) : |∑ i ∈ L.farIdx j,F i j n| ≤ (ε/4) * Real.log n := by
    obtain htar := (mem_filter.mp hj).2
    apply (abs_sum_le_of_le (hn j hj n htar)).trans
    have hl := L.t_le_log_of_target htar
    have ht : 0 ≤ L.t j := Real.log_nonneg (by exact_mod_cast L.M_pos j)
    have hc : ((L.farIdx j).card : ℝ) ≤ ((j-L.bot j+5:ℕ):ℝ) := by exact_mod_cast L.card_farIdx_le j
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul hc (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)).trans_eq (mul_comm ..)
  have hb := abs_sum_le_of_le hinner
  have hh : ((L.lateIdx n).card:ℝ) ≤ 2 := by exact_mod_cast L.card_lateIdx_le n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hL,div_lt_iff₀ hL]; unfold distant
  nlinarith only [hb,mul_le_mul_of_nonneg_right hh (by positivity : 0≤ε/4*Real.log n),mul_pos he hL]
end E66.Layout
