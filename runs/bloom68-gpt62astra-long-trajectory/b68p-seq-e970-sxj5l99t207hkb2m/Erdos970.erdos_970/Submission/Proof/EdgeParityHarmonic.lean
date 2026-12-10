import Submission.Proof.EdgeParityBase
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Primitives of the harmonic staircase

Integrating in log height turns exponential decay back into exponential
decay. In particular the constant term of the first primitive must be
retained before integrating a second time or convolving with Liouville.
-/

namespace Erdos970.Research.Brun.Edge.Parity
open Finset Real MeasureTheory
noncomputable section

theorem H_zero_eq_harmonic (u : ℝ) : H 0 u = harmonic ⌊exp u⌋₊ := by
  simp [H, moment, upTo, harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc, one_div]

/-- The harmonic-number brackets for γ give the correct error even between integers. -/
theorem H_zero_error {u : ℝ} (hu : 0 ≤ u) :
    |H 0 u - (u + eulerMascheroniConstant)| ≤ 2 * exp (-u) := by
  let n := ⌊exp u⌋₊
  have h1 : 1 ≤ exp u := one_le_exp_iff.mpr hu
  have hn : 0 < n := Nat.floor_pos.mpr h1
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ exp u := Nat.floor_le (exp_pos u).le
  have hlt : exp u < n + 1 := Nat.lt_floor_add_one _
  have hlu : log n ≤ u := (log_le_iff_le_exp hnR).mpr hle
  have hur : u ≤ log (n + 1) := (le_log_iff_exp_le (by positivity)).mpr hlt.le
  have hg0 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hg1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq] at hg0
  simp only [eulerMascheroniSeq', hn.ne', if_false] at hg1
  have hgap : log (n + 1) - log n ≤ 1 / n := by
    rw [← log_div (by positivity) hnR.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  rw [H_zero_eq_harmonic, exp_neg]
  change |(harmonic n : ℝ) - _| ≤ _
  refine le_trans (b := 1 / (n : ℝ)) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hnR (exp_pos u)]
  linarith

private def atom (a : ℕ → ℝ) (j n : ℕ) (v : ℝ) :=
  a n / n * ((v - log n) ^ j / j.factorial)

private theorem fixed_prefix (a : ℕ → ℝ) (j : ℕ) {v u : ℝ} (hvu : v ≤ u) :
    moment a j v = ∑ n ∈ upTo u, (Set.Ici (log n)).indicator (atom a j n) v := by
  have heq : upTo v = (upTo u).filter (fun n : ℕ => log n ≤ v) := by
    ext n
    simp only [mem_filter, mem_upTo]
    exact ⟨fun ⟨hn, h⟩ => ⟨⟨hn, h.trans hvu⟩, h⟩, fun ⟨⟨hn, _⟩, h⟩ => ⟨hn, h⟩⟩
  rw [moment, heq, sum_filter]
  rfl

private theorem atom_integrableOn (a : ℕ → ℝ) (j n : ℕ) (u : ℝ) :
    IntegrableOn ((Set.Ici (log n)).indicator (atom a j n)) (Set.Icc 0 u) := by
  have hc : Continuous (atom a j n) := by unfold atom; fun_prop
  exact hc.integrableOn_Icc.indicator measurableSet_Ici

theorem moment_intervalIntegrable (a : ℕ → ℝ) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (moment a j) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu]
  exact IntegrableOn.congr_fun (integrable_finsetSum (upTo u) (fun n _ => atom_integrableOn a j n u))
    (fun _ hv => (fixed_prefix a j hv.2).symm) measurableSet_Icc

/-- Exact primitive identity, including the jump of the zeroth moment at 0. -/
theorem integral_moment (a : ℕ → ℝ) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in 0..u, moment a j v) = moment a (j + 1) u := by
  rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ v in Set.Icc 0 u, ∑ n ∈ upTo u, (Set.Ici (log n)).indicator (atom a j n) v :=
      setIntegral_congr_fun measurableSet_Icc fun _ hv => fixed_prefix a j hv.2
    _ = _ := by
      rw [integral_finsetSum _ (fun n _ => atom_integrableOn a j n u)]
      refine sum_congr rfl fun n hn => ?_
      have hnu := (mem_upTo.mp hn).2
      have hs : Set.Icc 0 u ∩ Set.Ici (log n) = Set.Icc (log n) u := by
        ext v
        exact ⟨fun ⟨h, h'⟩ => ⟨h', h.2⟩, fun h => ⟨⟨(log_natCast_nonneg n).trans h.1, h.2⟩, h.1⟩⟩
      rw [setIntegral_indicator measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hnu]
      simp only [atom, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ j), sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, div_div]

def harmonicCorrection : ℝ := ∫ v in Set.Ioi 0, H 0 v - (v + eulerMascheroniConstant)

private def decay (v : ℝ) := 2 * exp (-v)

private lemma decay_int (a : ℝ) : IntegrableOn decay (Set.Ioi a) :=
  (integrableOn_exp_neg_Ioi a).const_mul 2

private lemma decay_tail (a : ℝ) : (∫ v in Set.Ioi a, decay v) = 2 * exp (-a) := by
  unfold decay
  rw [integral_const_mul, integral_exp_neg_Ioi]

private lemma zeroErr_measurable : Measurable (fun v => H 0 v - (v + eulerMascheroniConstant)) := by
  simp_rw [H_zero_eq_harmonic]
  exact ((measurable_of_countable (fun n : ℕ => (harmonic n : ℝ))).comp
    (continuous_exp.measurable.nat_floor)).sub (measurable_id.add measurable_const)

private lemma zeroErr_int {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun v => H 0 v - (v + eulerMascheroniConstant)) (Set.Ioi a) := by
  apply (decay_int a).mono' zeroErr_measurable.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
  exact H_zero_error (ha.trans (Set.mem_Ioi.mp hv).le)

/-- In fact the error here is O(1/X), not just O(1/√X). -/
theorem H_one_error {u : ℝ} (hu : 0 ≤ u) :
    |H 1 u - (u^2/2 + eulerMascheroniConstant * u + harmonicCorrection)| ≤ 2 * exp (-u) := by
  let E := fun v => H 0 v - (v + eulerMascheroniConstant)
  have ht : |∫ v in Set.Ioi u, E v| ≤ 2 * exp (-u) := by
    rw [← decay_tail, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (f := E) (decay_int u)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
    exact H_zero_error (hu.trans (Set.mem_Ioi.mp hv).le)
  have hs := intervalIntegral.integral_interval_add_Ioi (zeroErr_int le_rfl) (zeroErr_int hu)
  have hp : (∫ v in 0..u, v + eulerMascheroniConstant) = u^2/2 + eulerMascheroniConstant * u := by
    rw [intervalIntegral.integral_add (f := fun v : ℝ => v)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp [mul_comm]
  have hprim : (∫ v in 0..u, H 0 v) = H 1 u := integral_moment _ 0 hu
  rw [intervalIntegral.integral_sub (f := H 0) (g := fun v => v + eulerMascheroniConstant)
    (moment_intervalIntegrable _ _ hu) (by apply Continuous.intervalIntegrable; fun_prop), hprim, hp] at hs
  change H 1 u - _ + (∫ v in Set.Ioi u, E v) = harmonicCorrection at hs
  have heq : H 1 u - (u^2/2 + eulerMascheroniConstant * u + harmonicCorrection) =
      -(∫ v in Set.Ioi u, E v) := by linarith only [hs]
  rwa [heq, abs_neg]

/-- The polynomial used for the ordinary second moment. -/
def harmonicCubic (u : ℝ) := u^3/6 + eulerMascheroniConstant * u^2/2 + harmonicCorrection * u

theorem H_two_error {u : ℝ} (hu : 0 ≤ u) : |H 2 u - harmonicCubic u| ≤ 2 := by
  let P := fun v : ℝ => v^2/2 + eulerMascheroniConstant * v + harmonicCorrection
  have hc : Continuous P := by dsimp [P]; fun_prop
  have hp : (∫ v in 0..u, P v) = harmonicCubic u := by
    dsimp [P]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div,
      integral_pow, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp [harmonicCubic]; ring
  have hrep : H 2 u - harmonicCubic u = ∫ v in 0..u, H 1 v - P v := by
    have hprim : (∫ v in 0..u, H 1 v) = H 2 u := integral_moment _ 1 hu
    rw [intervalIntegral.integral_sub (f := H 1) (moment_intervalIntegrable _ _ hu) (hc.intervalIntegrable ..),
      hprim, hp]
  rw [hrep, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := decay) hu ?_
    (by apply Continuous.intervalIntegrable; unfold decay; fun_prop)).trans ?_
  · exact Filter.Eventually.of_forall fun v hv => H_one_error hv.1.le
  · have h := intervalIntegral.integral_interval_add_Ioi (decay_int 0) (decay_int u)
    rw [decay_tail, decay_tail, neg_zero, exp_zero, mul_one] at h
    linarith only [h, exp_pos (-u)]

end
end Erdos970.Research.Brun.Edge.Parity
