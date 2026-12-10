import Submission.DesignNearMean

/-! # A tier budget for the exponentially amplified rare-edge error

Only the numerical tier appears in this budget. It can be maximized with
unrelated local demands before choosing the schedule or the raw cells. -/
noncomputable section
namespace Erdos66.Assembly
open Finset Filter Topology Schedule

/-- Slack for nearby windows and tiers, independent of every prime. -/
def rareSpan (k : ℕ) : ℕ := 3*(k+4)^2+8
def rareExponent (k : ℕ) : ℕ := 100*16^(rareSpan k)
def rareDegree (k : ℕ) : ℕ := 32*16^(rareSpan k)

/-- `576 = 9 * 2 * 8 * 4`: stage pairs, orientations, geometric transfer,
and the paid normalized cyclic bound. `pay` prepays the future tiers. -/
def rareNeed (k : ℕ) : ℕ := max (rawNeed k)
  ⌈(576:ℝ)*(rareSpan k:ℝ)*((k:ℝ)+1)*Real.exp (rareExponent k)⌉₊

lemma pay_rawNeed_le_rareNeed (k : ℕ) : pay rawNeed k ≤ pay rareNeed k := by
  unfold pay
  exact Nat.mul_le_mul_left 500 (Nat.add_le_add_left
    (sup_mono_fun (f := rawNeed) (g := rareNeed) (fun i _ ↦ le_max_left ..)) 1)

lemma rareSpan_ge {k t m : ℕ} (ht : t ≤ k+4) (hm : m ≤ 3*t^2) : m+4 ≤ rareSpan k := by
  have := Nat.pow_le_pow_left ht 2; unfold rareSpan; omega

lemma rareDegree_covers {k t m : ℕ} (ht : t ≤ k+4) (hm : m ≤ 3*t^2) : 32*4^(m+4) ≤ rareDegree k := by
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _).trans
    (Nat.pow_le_pow_right (by decide) (rareSpan_ge ht hm))

lemma colors_le_rareExponent {k D : ℕ} (hd : D ≤ rareDegree k) : 2*D+1 ≤ rareExponent k := by
  have h : 0 < 16^(rareSpan k) := Nat.pow_pos (by decide); unfold rareDegree at hd; unfold rareExponent; omega

lemma pow_cost_le_rareNeed (k : ℕ) : (576:ℝ)*(rareSpan k:ℝ)*((k:ℝ)+1)*Real.exp (rareExponent k) ≤ rareNeed k :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

/-- Pure conversion of the pooled estimate. There is no comparison between
asymptotic rates hidden in the input. -/
lemma rare_budget_cancels {k m : ℕ} {x : ℝ} (hm : m ≤ rareSpan k) (hx : 0 ≤ x) :
    144*(m:ℝ)*(4*(1/((rareNeed k:ℝ)+1)))*x ≤ x/(((k:ℝ)+1)*Real.exp (rareExponent k)) := by
  have h0 : (0:ℝ) < (rareNeed k:ℝ)+1 := by positivity
  let d := ((k:ℝ)+1)*Real.exp (rareExponent k)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hc : 576*(m:ℝ)*d ≤ (rareNeed k:ℝ)+1 := calc
    _ ≤ 576*(rareSpan k:ℝ)*d := by gcongr
    _ = (576:ℝ)*(rareSpan k:ℝ)*((k:ℝ)+1)*Real.exp (rareExponent k) := by dsimp only [d]; ring
    _ ≤ _ := (pow_cost_le_rareNeed k).trans (by linarith)
  have hh : 576*(m:ℝ)/((rareNeed k:ℝ)+1) ≤ 1/d := (div_le_div_iff₀ h0 hd).mpr (by simpa only [one_mul] using hc)
  calc _ = (576*(m:ℝ)/((rareNeed k:ℝ)+1))*x := by ring
       _ ≤ (1/d)*x := mul_le_mul_of_nonneg_right hh hx
       _ = _ := by change _ = x/d; ring

namespace Design
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

lemma eventually_rare_width : ∀ᶠ j : ℕ in atTop, W.S.W.m j ≤ 3*(W.S.k j)^2 := by
  filter_upwards [W.S.W.divergent.eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp W.S.W.divergent)).eventually_ge_atTop 8]
    with j h hl using W.S.W.width_cap h hl

/-- Simultaneous bound on the actual degree envelope, even using any stage
up to a full 34-stage lookahead. -/
lemma eventually_degree_covered : ∀ᶠ j : ℕ in atTop, ∀ i ≤ j+34,
    32*4^(W.S.W.m i+4) ≤ rareDegree (W.S.k j) := by
  filter_upwards [(tendsto_atTop_mono (fun j : ℕ ↦ Nat.le_add_right j 34) tendsto_id).eventually W.eventually_rare_width] with j h i hi
  have hki : W.S.k (j+34) ≤ W.S.k j+1 := W.S.W.span j _ (by omega)
  apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide : 0 < 4)
    (Nat.add_le_add_right (W.S.W.length_mono hi) 4))).trans
  exact rareDegree_covers (by omega : W.S.k (j+34) ≤ W.S.k j+4) h

end Design
end Erdos66.Assembly
