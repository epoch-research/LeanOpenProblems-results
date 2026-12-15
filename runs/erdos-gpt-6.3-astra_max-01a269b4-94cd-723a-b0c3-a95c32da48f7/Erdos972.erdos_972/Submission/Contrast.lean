import Submission.FourierDecay
import Submission.ParallelLines
import Mathlib.MeasureTheory.Function.Floor

/-!
# A bounded-above contrast detecting prime pairs

Its positive part is controlled everywhere on compact intervals of positive
log-slopes. Its average against any probability law with `Decays` is eventually
bounded below by a constant independent of the law.
-/

noncomputable section
namespace Erdos972.Spectral
open MeasureTheory Filter Finset Erdos972.Analytic
open scoped Topology

variable {B T p n N : ℕ} {C x a : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def contrast (B T : ℕ) (x : ℝ) :=
  4 * F B T (16*scale B T) (x-shift B T) - F B T (scale B T) (x-shift B T) -
    F B T (scale B T) (x-0)

private lemma weight_bound (hB : 0 < B) (hT : B ≤ T) (hp : p ∈ band B T) :
    w p ≤ 2 * Real.log T / T := by
  obtain ⟨⟨h₁,h₂⟩,hp'⟩ := mem_band.mp hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast hB.trans_le hT
  have hlog := Real.log_le_log hp₀ (show (p:ℝ) ≤ (T:ℝ)^2 by
    exact_mod_cast h₂.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hT))
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  rw [w,coeff,if_pos hp']
  exact (div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp'.one_le)) hT₀
    (show (T:ℝ) ≤ p by exact_mod_cast h₁)).trans (div_le_div_of_nonneg_right hlog hT₀.le)

private def term (H ε x : ℝ) (p n : ℕ) :=
  4*(16*H*K (16*H*(x-ε+Real.log p-Real.log n))) -
    H*K (H*(x-ε+Real.log p-Real.log n)) - H*K (H*(x+Real.log p-Real.log n))

private lemma signal_pair (hB : 0 < B) (hT : 0 < T) (hx : 1 ≤ (Real.exp x-1)*T)
    (hp : p ∈ band B T) (hn : n ∈ band B T) :
    term (scale B T) (shift B T) x p n ≤
      if p ∈ hits B T (Real.exp x) ∧ ⌊Real.exp x * p⌋₊ = n then 64 * scale B T else 0 := by
  have hz := scale_pos hB hT
  let ε := shift B T
  by_cases h : ε ≤ |x-ε+Real.log p-Real.log n|
  · have ht : term (scale B T) (shift B T) x p n ≤ 0 := by
      unfold term
      linarith only [point_K hz (shift_pos hB hT) (shift_eq hB hT) h]
    exact ht.trans (by split <;> positivity)
  obtain ⟨⟨_,hnB⟩,hn'⟩ := mem_band.mp hn
  have he : 2*ε*((n:ℝ)+1) ≤ 1 := by
    have h₀ : (n:ℝ) ≤ (B:ℝ)*T := by exact_mod_cast hnB
    have h₁ : (1:ℝ) ≤ (B:ℝ)*T := by exact_mod_cast Nat.mul_pos hB hT
    unfold ε shift scale
    field_simp; linarith
  have hpf := floor_of_close (mem_band.mp hp).2.pos hn'.pos he (not_le.mp h)
  have hh : p ∈ hits B T (Real.exp x) := by
    rw [hits, mem_filter,hpf]
    refine ⟨hp,hn',?_⟩
    have h₀ := pos_of_mul_pos_left (zero_lt_one.trans_le hx) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_left (show (T:ℝ) ≤ p by exact_mod_cast (mem_band.mp hp).1.1) h₀.le
    have hv : p+1 ≤ n := by
      rw [← hpf]
      apply Nat.le_floor
      push_cast; linarith
    omega
  rw [if_pos ⟨hh,hpf⟩]
  unfold term
  refine (sub_le_self _ (mul_nonneg hz.le (K_nonneg _))).trans
    ((sub_le_self _ (mul_nonneg hz.le (K_nonneg _))).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (K_le _))
    (by norm_num)).trans (by linarith)

private lemma contrast_pairs (hB : 0 < B) (hT : B ≤ T) (hx : 1 ≤ (Real.exp x-1)*T) :
    contrast B T x ≤ #(hits B T (Real.exp x)) *
      ((2 * Real.log T / T)^2 * (64*scale B T)) := by
  have hT' := hB.trans_le hT
  have hz := scale_pos hB hT'
  let L := (2 * Real.log T / T)^2 * (64*scale B T)
  have hL : 0 ≤ L := by unfold L; positivity
  have h : contrast B T x = ∑ p ∈ band B T, ∑ n ∈ band B T,
      w p * w n * term (scale B T) (shift B T) x p n := by
    simp only [contrast, F, sub_zero, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro n _
    unfold term; ring
  rw [h]
  have hu : #(hits B T (Real.exp x)) * L = ∑ p ∈ band B T, if p ∈ hits B T (Real.exp x)
      then L else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show hits B T (Real.exp x) ⊆ band B T from filter_subset _ _),sum_const,
      nsmul_eq_mul]
  rw [hu]
  apply sum_le_sum
  intro p hp
  refine le_trans (b := ∑ n ∈ band B T, if ⌊Real.exp x*p⌋₊ = n then
    (if p ∈ hits B T (Real.exp x) then L else 0) else 0) (sum_le_sum ?_) ?_
  · intro n hn
    refine (mul_le_mul_of_nonneg_left (signal_pair hB hT' hx hp hn)
      (mul_nonneg (w_nonneg p) (w_nonneg n))).trans ?_
    have hl : w p*w n*(64*scale B T) ≤ L := by
      unfold L
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (weight_bound hB hT hp) (weight_bound hB hT hn)
        (w_nonneg n) ((w_nonneg _).trans (weight_bound hB hT hp))) (by positivity)
    by_cases h₁ : ⌊Real.exp x*p⌋₊ = n <;> by_cases h₂ : p ∈ hits B T (Real.exp x) <;>
      simp [h₁,h₂,hl]
  · rw [sum_ite_eq]; split <;> split <;> simp_all only [le_refl]

/-- A bound independent of both the measure and the log-slope. -/
def contrastLimit (B : ℕ) := 1024 * Real.pi * B * pairConstant B

lemma contrastLimit_pos (hB : 0 < B) : 0 < contrastLimit B := by
  have := pairConstant_pos B
  unfold contrastLimit; positivity

lemma contrast_upper (hB : 0 < B) (hT : (2^247+B+2)^2 ≤ T) (h₁ : 1 < Real.exp x)
    (h₂ : Real.exp x ≤ B) (hx : 1 ≤ (Real.exp x-1)*T) :
    contrast B T x ≤ contrastLimit B := by
  have hT' : B ≤ T := le_trans (by omega : B ≤ 2^247+B+2)
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hT)
  have hp := uniform_pairs h₁ h₂ hT
  have ht : 0 < (T:ℝ) := by exact_mod_cast hB.trans_le hT'
  refine (contrast_pairs hB hT' hx).trans ?_
  unfold scale contrastLimit
  field_simp
  linarith only [hp]

lemma bad_meas (N : ℕ) : MeasurableSet {x | bad N x} := by
  unfold bad
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro p
  apply (MeasurableSet.const _).imp
  apply (MeasurableSet.const _).imp
  exact ((Set.to_countable {n : ℕ | Nat.Prime n}).measurableSet.preimage
    ((Real.continuous_exp.measurable.mul_const (p:ℝ)).nat_floor)).compl

private lemma response_upper (hB : 0 < B) (hT : (2^247+B+2)^2 ≤ T) (hNT : N ≤ T)
    (h : ∀ᵐ x ∂μ, 1 < Real.exp x ∧ Real.exp x ≤ B ∧ 1 ≤ (Real.exp x-1)*T) :
    response μ B T ≤ μ.real {x | bad N x}ᶜ * contrastLimit B := by
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hz := scale_pos hB ht
  have h₁ := F_int μ B ht (show 0 ≤ 16*scale B T by positivity) (shift B T)
  have h₂ := F_int μ B ht hz.le (shift B T)
  have h₃ := F_int μ B ht hz.le 0
  unfold response average
  erw [← integral_const_mul, ← integral_sub (h₁.const_mul 4) h₂,
    ← integral_sub ((h₁.const_mul 4).sub h₂) h₃, ← smul_eq_mul (μ.real {x | bad N x}ᶜ) (contrastLimit B),
    ← integral_indicator_const _ (bad_meas N).compl]
  refine integral_mono_ae (((h₁.const_mul 4).sub h₂).sub h₃)
    ((integrable_const _).indicator (bad_meas N).compl) ?_
  filter_upwards [h] with x hx
  by_cases hb : bad N x
  · rw [Set.indicator_of_notMem (by simpa using hb : x ∉ {x | bad N x}ᶜ)]
    dsimp
    rw [sub_zero]
    linarith only [F_bad hB ht (x := x) (fun p hp => hb p (hNT.trans hp))]
  rw [Set.indicator_of_mem (show x ∈ {x | bad N x}ᶜ from hb)]
  exact contrast_upper hB hT hx.1 hx.2.1 hx.2.2

/-- Every Fourier-decaying probability law in a compact positive interval assigns at
least a fixed positive proportion to log-slopes with a success above any threshold. -/
theorem uniform_success (ha : 0 < a) (haC : a ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      (∀ᵐ x ∂ν, x ∈ Set.Icc a C) → Decays ν → ∀ N : ℕ, r ≤ ν.real {x | bad N x}ᶜ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (C+3))
  have hB₀ : 0 < B := by exact_mod_cast (Real.exp_pos _).trans hB
  have hB' : C+3 ≤ Real.log B := by simpa using Real.log_le_log (Real.exp_pos _) hB.le
  obtain ⟨c,hc,h₀⟩ := response_lower hB₀ hB' (ha.le.trans haC)
  refine ⟨c/contrastLimit B,div_pos hc (contrastLimit_pos hB₀),?_⟩
  intro ν _ hν hd N
  have ht := h₀ ν (by
    filter_upwards [hν] with x hx
    exact ⟨ha.le.trans hx.1,hx.2⟩) hd
  have ha' := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have ht' : Tendsto (fun T : ℕ => (Real.exp a-1)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha'
  obtain ⟨T,h₁,h₂,h₃,h₄⟩ := (ht.and ((eventually_ge_atTop ((2^247+B+2)^2)).and
    ((eventually_ge_atTop N).and (ht'.eventually (eventually_ge_atTop 1))))).exists
  rw [div_le_iff₀ (contrastLimit_pos hB₀)]
  refine h₁.trans (response_upper hB₀ h₂ h₃ ?_)
  filter_upwards [hν] with x hx
  exact ⟨Real.one_lt_exp_iff.mpr (ha.trans_le hx.1),
    (Real.exp_le_exp.mpr (show x ≤ C+3 by linarith [hx.2])).trans hB.le,
    h₄.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub (Real.exp_le_exp.mpr hx.1) le_rfl) (Nat.cast_nonneg _))⟩

end Erdos972.Spectral
