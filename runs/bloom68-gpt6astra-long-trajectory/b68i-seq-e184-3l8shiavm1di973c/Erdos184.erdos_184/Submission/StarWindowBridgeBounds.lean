import Submission.StarWindowBridgeReversal
import Submission.StarWindowMixing

/-!
# Quantitative current-bulk bridge bounds from graph hypotheses

`MixingData` contains only degree/order/absolute-gap bounds and a real numeric
time inequality. Its pointwise mixing theorem is DERIVED from those fields.
The finite normalizer and the two half-walk bounds are proved below.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open StarWindow StarWindowMixing FiniteLaw StarWindowFiniteKernel
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- Real graph and time hypotheses only: no desired mixing or routing bound. -/
structure MixingData where
  orderBound : ℝ
  δ : ℝ
  Δ : ℝ
  μ : ℝ
  t : ℕ
  order_pos : 0 < orderBound
  min_pos : 0 < δ
  max_pos : 0 < Δ
  gap_pos : 0 < μ
  card_le : (Fintype.card V : ℝ) ≤ orderBound
  min_le : ∀ v, δ ≤ degree B v
  le_max : ∀ v, degree B v ≤ Δ
  gap : HasGap B μ
  time_le : (2 * Δ / μ) * Real.log (4 * orderBound * Δ / δ) ≤ (t : ℝ)

namespace MixingData
variable {B} (D : MixingData B)

include D in
lemma positive : ∀ v, 0 < B.degree v := by
  intro v
  have h : (0 : ℝ) < B.degree v := D.min_pos.trans_le (D.min_le v)
  exact_mod_cast h

/-- Relative mixing is discharged by the preceding graph theorem. -/
theorem mixes (r : ℕ) (hr : D.t ≤ r) (u v : V) :
    |power B r u v / pi B v - 1| ≤ 1 / 4 :=
  relative_mixing_quarter B D.positive D.order_pos D.min_pos D.max_pos D.gap_pos
    D.card_le D.min_le D.le_max D.gap r
    (D.time_le.trans (by exact_mod_cast hr)) u v

/-- Both sides of a mixed row, in density rather than TV form. -/
lemma power_bounds (r : ℕ) (hr : D.t ≤ r) (u v : V) :
    (3 / 4 : ℝ) * pi B v ≤ power B r u v ∧
      power B r u v ≤ (5 / 4 : ℝ) * pi B v := by
  haveI : Nonempty V := ⟨u⟩
  have hp := pi_pos B D.positive v
  have h := abs_le.mp (D.mixes r hr u v)
  constructor
  · have hh := (le_div_iff₀ hp).mp (show (3 / 4 : ℝ) ≤ power B r u v / pi B v by linarith)
    linarith
  · have hh := (div_le_iff₀ hp).mp (show power B r u v / pi B v ≤ (5 / 4 : ℝ) by linarith)
    linarith

/-- One extra transition covers the middle step by one of the mixed halves. -/
def length : ℕ := 2 * D.t + 1

lemma time_le_length : D.t ≤ D.length := by unfold length; omega

lemma halves (j : Fin D.length) : D.t ≤ j.val ∨ D.t ≤ D.length - j.val - 1 :=
  two_mixed_halves D.t j.val j.isLt

/-- The fixed architecture parameters instantiate these real graph hypotheses. -/
def ofWindow {N g d : ℝ} (hN : 0 < N) (hg : 0 < g) (hd : 0 < d)
    (hcard : (Fintype.card V : ℝ) ≤ N) (hmin : ∀ v, d / 16 ≤ degree B v)
    (hmax : ∀ v, degree B v ≤ N) (hgap : HasGap B (g / 32768)) : MixingData B where
  orderBound := N
  δ := d / 16
  Δ := N
  μ := g / 32768
  t := windowTime N g d
  order_pos := hN
  min_pos := by positivity
  max_pos := hN
  gap_pos := by positivity
  card_le := hcard
  min_le := hmin
  le_max := hmax
  gap := hgap
  time_le := by
    have ht := Nat.le_ceil (((65536 : ℝ) * N / g) * Real.log (64 * N ^ 2 / d))
    change (2 * N / (g / 32768)) * Real.log (4 * N * N / (d / 16)) ≤ _
    convert ht using 1 <;> congr 1 <;> ring

end MixingData

/-- Reciprocal CURRENT degree terminal target. -/
def target (β : Distribution V) (v : V) : ℝ := β.weight v / degree B v

lemma target_nonneg (β : Distribution V) (v : V) : 0 ≤ target B β v :=
  div_nonneg (β.nonneg v) (degree_nonneg B v)

lemma stationary_target (hpos : ∀ v, 0 < B.degree v) (β : Distribution V) :
    (∑ v, pi B v * target B β v) = 1 / volume B := by
  have he : ∀ v, pi B v * target B β v = β.weight v / volume B := by
    intro v
    have hd : degree B v ≠ 0 := ne_of_gt (by exact_mod_cast hpos v)
    unfold pi target
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div, β.total]

lemma action_nonneg (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (r : ℕ) (u : V) :
    0 ≤ action B r f u := Finset.sum_nonneg fun v _ => mul_nonneg (power_nonneg B r u v) (hf v)

lemma forward_nonneg (α : Distribution V) (r : ℕ) (u : V) :
    0 ≤ forward B α.weight r u :=
  Finset.sum_nonneg fun v _ => mul_nonneg (α.nonneg v) (power_nonneg B r v u)

/-- Backward mixed-half bounds, with no degree-ratio loss at the terminal. -/
lemma backward_mixed (D : MixingData B) (β : Distribution V) (r : ℕ) (hr : D.t ≤ r) (u : V) :
    3 / (4 * volume B) ≤ action B r (target B β) u ∧
      action B r (target B β) u ≤ 5 / (4 * volume B) := by
  have hl : (3 / 4 : ℝ) * (∑ v, pi B v * target B β v) ≤ action B r (target B β) u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (D.power_bounds r hr u v).1 (target_nonneg B β v)
  have hu : action B r (target B β) u ≤ (5 / 4 : ℝ) * (∑ v, pi B v * target B β v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (D.power_bounds r hr u v).2 (target_nonneg B β v)
  rw [stationary_target B D.positive β] at hl hu
  constructor
  · convert hl using 1 <;> ring
  · convert hu using 1 <;> ring

/-- Forward mixed-half bound for any normalized initial row. -/
lemma forward_mixed (D : MixingData B) (α : Distribution V) (r : ℕ) (hr : D.t ≤ r) (v : V) :
    forward B α.weight r v ≤ (5 / 4 : ℝ) * pi B v := by
  calc
    forward B α.weight r v ≤ ∑ u, α.weight u * ((5 / 4 : ℝ) * pi B v) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (D.power_bounds r hr u v).2 (α.nonneg u)
    _ = _ := by rw [← Finset.sum_mul, α.total, one_mul]

/-- Stationary domination holds before mixing and at every time. -/
lemma forward_dominated (hpos : ∀ v, 0 < B.degree v) (α : V → ℝ) {c : ℝ}
    (hα : ∀ v, α v ≤ c * degree B v) (r : ℕ) (v : V) :
    forward B α r v ≤ c * degree B v := by
  calc
    forward B α r v ≤ ∑ u, (c * degree B u) * power B r u v :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hα u) (power_nonneg B r u v)
    _ = c * degree B v := by
      simp only [mul_assoc, ← Finset.mul_sum, power_stationary_degree B hpos]

/-- Markov averaging cannot exceed an everywhere upper bound. -/
lemma action_bounded (hpos : ∀ v, 0 < B.degree v) (f : V → ℝ) {c : ℝ}
    (hf : ∀ v, f v ≤ c) (r : ℕ) (v : V) : action B r f v ≤ c := by
  calc
    action B r f v ≤ ∑ u, power B r v u * c :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hf u) (power_nonneg B r v u)
    _ = c := by rw [← Finset.sum_mul, power_total B hpos, one_mul]

/-- The TRUE finite normalizer lies between the two claimed constants. -/
theorem normalizer_bounds (D : MixingData B) (α β : Distribution V) :
    3 / (4 * volume B) ≤ normalizer B α.weight β.weight D.length ∧
      normalizer B α.weight β.weight D.length ≤ 5 / (4 * volume B) := by
  rw [normalizer_eq]
  change _ ≤ (∑ u, α.weight u * action B D.length (target B β) u) ∧ _
  constructor
  · calc
      3 / (4 * volume B) = ∑ u, α.weight u * (3 / (4 * volume B)) := by
        rw [← Finset.sum_mul, α.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (backward_mixed B D β D.length D.time_le_length u).1 (α.nonneg u)
  · calc
      _ ≤ ∑ u, α.weight u * (5 / (4 * volume B)) := Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (backward_mixed B D β D.length D.time_le_length u).2 (α.nonneg u)
      _ = _ := by rw [← Finset.sum_mul, α.total, one_mul]

lemma normalizer_pos (D : MixingData B) (α β : Distribution V) :
    0 < normalizer B α.weight β.weight D.length := by
  obtain ⟨u, _⟩ := α.exists_pos
  haveI : Nonempty V := ⟨u⟩
  have hv := volume_pos B D.positive
  exact (by positivity : 0 < (3 : ℝ) / (4 * volume B)).trans_le (normalizer_bounds B D α β).1

lemma weight_nonneg (α β : Distribution V) {n : ℕ} (w : Trace V n) :
    0 ≤ bridgeWeight B α.weight β.weight w :=
  mul_nonneg (mul_nonneg (α.nonneg _) (pathWeight_nonneg B w)) (target_nonneg B β _)

end StarWindowBridge
