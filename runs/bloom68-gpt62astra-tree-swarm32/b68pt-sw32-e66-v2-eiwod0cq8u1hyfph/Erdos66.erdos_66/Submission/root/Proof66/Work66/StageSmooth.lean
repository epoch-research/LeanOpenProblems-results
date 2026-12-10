import Submission.Proof66.Work66.Stats
import Submission.Proof66.Research.Profile

/-! Uniform comparison of analytic scales on a late-stage target window. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Filter
open scoped Topology
namespace E66.Layout
variable (L : Layout)

/-- Intermediate scale for the transition between the bulk and the negligible endpoint. -/
def cut (j : ℕ) : ℕ := L.M (j+2)

lemma cut_bounds (j : ℕ) : 0 < L.M j ∧ L.M j ≤ L.cut j ∧ L.cut j ≤ L.N j :=
  ⟨L.M_pos j, L.M_strictMono.monotone (by omega : j ≤ j+2), L.M_strictMono.monotone (by omega : j+2 ≤ j+4)⟩

/-- Three elementary scales separated by two (large) slots. -/
structure ScaleControl : Prop where
  rise : Tendsto (fun j => L.t (j+9)/L.t j) atTop (𝓝 1)
  lower : Tendsto (fun j => (L.M j:ℝ)/L.cut j) atTop (𝓝 0)
  upper : Tendsto (fun j => (L.cut j:ℝ)/L.N j) atTop (𝓝 0)

lemma ScaleControl.bigPeriod {L : Layout} (sc : ScaleControl L) :
    Tendsto (fun j => (L.M j:ℝ)/L.N j) atTop (𝓝 0) := by
  have h := sc.lower.mul sc.upper
  simpa only [zero_mul] using h.congr (by
    intro i; have p : (L.cut i:ℝ) ≠ 0 := by exact_mod_cast (L.M_pos (i+2)).ne'
    field_simp [p])

lemma tendsto_logUpper (sc : ScaleControl L) :
    Tendsto (fun j => (Real.log 4 + L.t (j+9))/L.t j) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := Real.log 4)).mul L.tendsto_t.inv_tendsto_atTop
  have h' := h.add sc.rise
  simpa only [mul_zero,zero_add] using h'.congr (by intro i; dsimp; rw [add_div,div_eq_mul_inv (Real.log 4)])

lemma target_log_le (j n : ℕ) (hn : n∈L.targets j) : Real.log ((n:ℝ)+2) ≤ Real.log 4 + L.t (j+9) := by
  have h₁ := (mem_Ico.mp hn).2
  have hm := L.M_strictMono.monotone (by omega : (j+1)+4 ≤ j+9)
  have hs : 0 < L.M (j+9) := L.M_pos _
  have h₂ : n+2 ≤ 4 * L.M (j+9) := by unfold N at h₁; omega
  have he : ((n:ℝ)+2) ≤ 4*(L.M (j+9):ℝ) := by exact_mod_cast h₂
  have h := Real.log_le_log (by positivity) he
  exact h.trans_eq (Real.log_mul (by norm_num) (by exact_mod_cast hs.ne'))

lemma target_log_ratio (sc : ScaleControl L) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j in atTop, ∀ n ∈ L.targets j, Real.log ((n:ℝ)+2) ≤ (1+ε)*L.t j := by
  have hp := L.tendsto_t.eventually (eventually_gt_atTop 0)
  have hu := (L.tendsto_logUpper sc).eventually_lt_const (show 1<1+ε by linarith)
  filter_upwards [hp,hu] with j hj hq n ht
  exact (L.target_log_le _ _ ht).trans (le_of_lt ((div_lt_iff₀ hj).mp hq))

/-- From uniformly vanishing errors in per-stage masses to their normalized aggregate. -/
lemma nearby_congr_limit {F G : ℕ→ℕ→ℕ→ℝ} {c : ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈nearIdx j, |F i j n - G i j n| ≤ ε * L.t j)
    (hG : Tendsto (fun n => L.nearby G n / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n => L.nearby F n / Real.log n) atTop (𝓝 c) := by
  have hD := L.tendsto_nearby_zero (F:=fun i j n => F i j n - G i j n) h
  have hnear (n : ℕ) : L.nearby (fun i j n => F i j n - G i j n) n = L.nearby F n - L.nearby G n := by
    simp [nearby,sum_sub_distrib]
  simpa only [hnear, sub_div, sub_add_cancel,zero_add] using hD.add hG

/-- Once a component is approximately a subsum of the calibrating convolution, its
    mean is eventually at most twice the local logarithmic parameter. -/
lemma uniform_two_of_congr (sc : ScaleControl L) {F G : ℕ→ℕ→ℕ→ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈nearIdx j, |F i j n-G i j n| ≤ ε * L.t j)
    (hG : ∀ j n, n∈L.targets j → ∀ i∈nearIdx j, G i j n ≤ Real.log ((n:ℝ)+2) + 3) :
    ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈nearIdx j, F i j n ≤ 2 * L.t j := by
  filter_upwards [h (1/4) (by norm_num), L.target_log_ratio sc (by norm_num : (0:ℝ)<1/4), L.tendsto_t.eventually_ge_atTop 6] with j he hr hj n hn i hi
  linarith [(abs_le.mp (he n hn i hi)).2,hr n hn,hG j n hn i hi]

end E66.Layout
