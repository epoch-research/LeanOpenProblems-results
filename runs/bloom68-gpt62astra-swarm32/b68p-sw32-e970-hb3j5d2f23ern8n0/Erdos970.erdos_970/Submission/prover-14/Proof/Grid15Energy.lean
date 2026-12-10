import FormalConjecturesUtil

/-!
# Variance of a masked grid of arithmetic progressions

`grid_score_energy` (real weights) and `grid_score_energy_complex` bound the
unnormalized second moment over all prospective residues at one prime. The
right hand side counts ordered pairs of indices with congruent steps, including
repetitions. The masks and the starts need only be independent of the prospective
residue; they can be chosen afresh at each prime. Lengths need not be ≤ the prime.

The interval coefficient estimates below are adapted from `CRTRows29`. We use
orthogonality twice: first to recover the actual hit count with multiplicity,
then to retain precisely the collisions in each nonconstant Fourier mode.
-/

namespace Grid15

open Finset
open scoped ComplexConjugate

/-- Hits of the prospective residue `a` among the `n` terms `b + m*j`, `0 ≤ j < n`.
An integer start is supplied by reduction; for a canonical representative of a
residue at another modulus, reduce its `val`. -/
def gridAPCount {s : ℕ} (m : ℕ) (b : ZMod s) (n : ℕ) (a : ZMod s) : ℕ :=
  ((range n).filter fun j : ℕ => b + (m : ZMod s) * (j : ZMod s) = a).card

/-- Weighted sum, not average, of the centered AP counts. A type of indices
rather than a set of steps allows different rows with the same step. -/
def gridScore {I : Type*} [Fintype I] {K : Type*} [DivisionRing K] (s : ℕ)
    (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → K) (a : ZMod s) : K :=
  ∑ i, w i * ((gridAPCount (m i) (b i) (n i) a : K) - (n i : K) / s)

noncomputable section

namespace EnergyFourier

variable {q : ℕ} [NeZero q]

private theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 :=
  Circle.norm_coe _

private theorem stdAddChar_neg (x : ZMod q) : ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar x)]

private theorem sum_stdAddChar_mul_conj (u v : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (a * u) * conj (ZMod.stdAddChar (a * v))) =
      if u = v then (q : ℂ) else 0 := by
  simpa only [← stdAddChar_neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift (u - v) (ZMod.isPrimitive_stdAddChar q)

/-- The normalized Fourier coefficient of `[0,L)` counted with multiplicity modulo `q`. -/
def intervalCoeff (L : ℕ) (h : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * conj (∑ j ∈ range L, ZMod.stdAddChar (h * (j : ZMod q)))

/-- Inversion counts all occurrences, even across multiple complete periods. -/
theorem intervalCoeff_inversion (L : ℕ) (x : ZMod q) :
    (∑ h : ZMod q, intervalCoeff L h * ZMod.stdAddChar (h * x)) =
      (((range L).filter fun j : ℕ => x = (j : ZMod q)).card : ℂ) := by
  calc
    _ = (q : ℂ)⁻¹ * ∑ j ∈ range L, ∑ h : ZMod q,
        ZMod.stdAddChar (h * x) * conj (ZMod.stdAddChar (h * (j : ZMod q))) := by
      rw [sum_comm (s := range L)]
      simp only [intervalCoeff, map_sum, mul_sum, mul_left_comm, mul_comm]
    _ = _ := by
      simp only [sum_stdAddChar_mul_conj, mul_sum, mul_ite, mul_zero,
        inv_mul_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q), natCast_card_filter]

/-- A symmetric, length-independent majorant for the nonzero coefficients. -/
def intervalEnvelope (h : ZMod q) : ℝ :=
  ((h.val : ℝ)⁻¹ + ((-h).val : ℝ)⁻¹) / 2

private theorem chord_lower {h : ZMod q} (hs : 2 * h.val ≤ q) :
    4 * (h.val : ℝ) / q ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hn : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hs' : 2 * (h.val : ℝ) / q ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hs)
  have hj := Real.le_sin_mul (by positivity) hs'
  have he : 2 * (Real.pi : ℂ) * Complex.I * h.val / q =
      Complex.I * ((2 * Real.pi * h.val / q : ℝ) : ℂ) := by push_cast; ring
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [show Real.pi / 2 * (2 * h.val / q) = (2 * Real.pi * h.val / q) / 2 by ring] at hj
  calc
    _ = 2 * (2 * (h.val : ℝ) / q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj zero_le_two

private theorem norm_intervalCoeff_le_of_low (L : ℕ) {h : ZMod q} (hh : h ≠ 0)
    (hs : 2 * h.val ≤ q) : ‖intervalCoeff L h‖ ≤ (h.val : ℝ)⁻¹ / 2 := by
  have hv : 0 < (h.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_eq_zero h).not.mpr hh)
  let z := ZMod.stdAddChar h
  have hg : (∑ k ∈ range L, ZMod.stdAddChar (h * (k : ZMod q))) * (z - 1) = z ^ L - 1 := by
    simpa only [z, mul_comm h, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow] using geom_sum_mul z L
  have ht := norm_sub_le (z ^ L) (1 : ℂ)
  rw [← hg, norm_mul, norm_pow, norm_stdAddChar, one_pow, norm_one] at ht
  have hc : 4 * (h.val : ℝ) / q ≤ ‖z - 1‖ := chord_lower hs
  have hu := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ht
  rw [intervalCoeff, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj,
    ← one_div (h.val : ℝ), div_div, le_div_iff₀ (by positivity)]
  ring_nf at hu ⊢
  linarith only [hu]

/-- The geometric-sum estimate and Jordan's sine inequality, uniform in `L`. -/
theorem norm_intervalCoeff_le (L : ℕ) {h : ZMod q} (hh : h ≠ 0) :
    ‖intervalCoeff L h‖ ≤ intervalEnvelope h := by
  by_cases hs : 2 * h.val ≤ q
  · apply (norm_intervalCoeff_le_of_low L hh hs).trans
    unfold intervalEnvelope
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)
  · let : NeZero h := ⟨hh⟩
    have hs' : 2 * (-h).val ≤ q := by rw [ZMod.val_neg_of_ne_zero]; omega
    have he : ‖intervalCoeff L (-h)‖ = ‖intervalCoeff L h‖ := by
      simp only [intervalCoeff, norm_mul, Complex.norm_conj, neg_mul, stdAddChar_neg, ← map_sum]
    rw [← he]
    apply (norm_intervalCoeff_le_of_low L (neg_ne_zero.mpr hh) hs').trans
    unfold intervalEnvelope
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by norm_num)

/-- Summing the envelope costs only one harmonic sum. -/
theorem sum_intervalEnvelope_le (q : ℕ) [NeZero q] :
    (∑ h : ZMod q, intervalEnvelope h) ≤ 1 + Real.log q := by
  have hneg := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun h => (h.val : ℝ)⁻¹)
  calc
    _ = ∑ h : ZMod q, (h.val : ℝ)⁻¹ := by
      simp only [intervalEnvelope, ← sum_div, sum_add_distrib]
      rw [show (∑ h : ZMod q, ((-h).val : ℝ)⁻¹) = _ from hneg]
      ring
    _ = ∑ k ∈ range q, (k : ℝ)⁻¹ := by
      exact sum_bij' (fun h _ => h.val) (fun k _ => (k : ZMod q))
        (fun h _ => mem_range.mpr h.val_lt) (fun _ _ => mem_univ _)
        (fun h _ => ZMod.natCast_zmod_val h) (fun _ hk => ZMod.val_natCast_of_lt (mem_range.mp hk))
        (fun _ _ => rfl)
    _ ≤ ∑ k ∈ range (q + 1), (k : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ q)) (by intros; positivity)
    _ = (harmonic q : ℝ) := by simp [sum_range_succ', harmonic]
    _ ≤ _ := harmonic_le_one_add_log q

/-- Orthogonality with repetitions: only equal-frequency ordered pairs contribute.
No lower bound or phase assumption is required of the coefficients. -/
theorem row_energy_le {I : Type*} [Fintype I] (k : I → ZMod q) (c : I → ℂ)
    {B : ℝ} (hc : ∀ i, ‖c i‖ ≤ B) :
    (∑ a : ZMod q, ‖∑ i, c i * ZMod.stdAddChar (a * k i)‖ ^ 2) ≤
      ((q : ℝ) * ∑ i : I, ∑ j : I, if k i = k j then (1 : ℝ) else 0) * B ^ 2 := by
  classical
  let R (a : ZMod q) := ∑ i, c i * ZMod.stdAddChar (a * k i)
  have orth : (∑ a : ZMod q, R a * conj (R a)) =
      ∑ i : I, ∑ j : I, (c i * conj (c j)) * (if k i = k j then (q : ℂ) else 0) := by
    simp only [R, map_sum, map_mul, sum_mul_sum,
      mul_mul_mul_comm (c _) (ZMod.stdAddChar _) (conj (c _)) _]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, sum_stdAddChar_mul_conj]
  have hr := congrArg Complex.re orth
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re,
    mul_ite, mul_zero, Complex.zero_re, apply_ite Complex.re,
    ← Complex.ofReal_natCast q, Complex.re_mul_ofReal] at hr
  change (∑ a : ZMod q, ‖R a‖ ^ 2) ≤ _
  rw [hr]
  calc
    _ ≤ ∑ i : I, ∑ j : I, (if k i = k j then (1 : ℝ) else 0) * (B ^ 2 * q) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases he : k i = k j
      · simp only [if_pos he, one_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        calc
          _ ≤ ‖c i * conj (c j)‖ := Complex.re_le_norm _
          _ = ‖c i‖ * ‖c j‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ B ^ 2 := by
            rw [sq]
            exact mul_le_mul (hc i) (hc j) (norm_nonneg _) ((norm_nonneg _).trans (hc i))
      · simp [he]
    _ = _ := by simp only [← sum_mul]; ring

section Prime

variable {I : Type*} [Fintype I] {s : ℕ} [Fact s.Prime]

private def modeCoeff (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℂ)
    (h : ZMod s) (i : I) : ℂ :=
  w i * intervalCoeff (n i) h * ZMod.stdAddChar (-(b i) * (h / (m i : ZMod s)))

private def mode (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℂ)
    (h a : ZMod s) : ℂ :=
  ∑ i, modeCoeff m b n w h i * ZMod.stdAddChar (a * (h / (m i : ZMod s)))

/-- The centered score has no zero mode. Even for the masked nonunits we use the
same expression for the mode; its coefficient vanishes with the weight. -/
private theorem score_eq_sum_modes (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℂ)
    (hw0 : ∀ i, s ∣ m i → w i = 0) :
    gridScore s m b n w = ∑ h ∈ univ.erase 0, mode m b n w h := by
  classical
  have single (i : I) (a : ZMod s) :
      (∑ h : ZMod s, modeCoeff m b n w h i * ZMod.stdAddChar (a * (h / (m i : ZMod s)))) =
        w i * (gridAPCount (m i) (b i) (n i) a : ℂ) := by
    by_cases hz : (m i : ZMod s) = 0
    · simp [modeCoeff, hw0 i ((ZMod.natCast_eq_zero_iff _ _).mp hz)]
    · have hct : ((range (n i)).filter fun j : ℕ => (a - b i) / (m i : ZMod s) = (j : ZMod s)) =
          ((range (n i)).filter fun j : ℕ => b i + (m i : ZMod s) * (j : ZMod s) = a) := by
        apply filter_congr
        intro j _
        rw [div_eq_iff hz, sub_eq_iff_eq_add, add_comm, mul_comm (j : ZMod s), eq_comm]
      calc
        _ = w i * ∑ h : ZMod s, intervalCoeff (n i) h *
            ZMod.stdAddChar (h * ((a - b i) / (m i : ZMod s))) := by
          rw [mul_sum]
          refine sum_congr rfl fun h _ => ?_
          simp only [modeCoeff, mul_assoc, ← AddChar.map_add_eq_mul]
          rw [show -(b i) * (h / (m i : ZMod s)) + a * (h / (m i : ZMod s)) =
            h * ((a - b i) / (m i : ZMod s)) by ring]
        _ = _ := by rw [intervalCoeff_inversion, hct, gridAPCount]
  have allModes (a : ZMod s) : (∑ h, mode m b n w h a) =
      ∑ i, w i * (gridAPCount (m i) (b i) (n i) a : ℂ) := by
    unfold mode
    rw [sum_comm]
    exact sum_congr rfl fun i _ => single i a
  have zeroMode (a : ZMod s) : mode m b n w 0 a = ∑ i, w i * ((n i : ℂ) / s) := by
    simp [mode, modeCoeff, intervalCoeff, div_eq_inv_mul]
  funext a
  simp only [gridScore, mul_sub, sum_sub_distrib, Finset.sum_apply]
  apply sub_eq_iff_eq_add.mpr
  rw [← allModes, ← zeroMode a]
  exact (sum_erase_add univ (fun h => mode m b n w h a) (mem_univ 0)).symm

private theorem norm_mode_le (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) {h : ZMod s} (hh : h ≠ 0) :
    ‖(WithLp.toLp 2 (mode m b n w h) : EuclideanSpace ℂ (ZMod s))‖ ≤
      √((s : ℝ) * ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0) *
        intervalEnvelope h := by
  have hc (i : I) : ‖modeCoeff m b n w h i‖ ≤ intervalEnvelope h := by
    simp only [modeCoeff, norm_mul, norm_stdAddChar, mul_one]
    calc
      _ ≤ 1 * ‖intervalCoeff (n i) h‖ := mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact norm_intervalCoeff_le _ hh
  have heq (i j : I) : h / (m i : ZMod s) = h / (m j : ZMod s) ↔ m i % s = m j % s := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hh, inv_inj, ZMod.natCast_eq_natCast_iff']
  have hpairs : 0 ≤ (s : ℝ) * ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0 := by
    positivity
  have hB : 0 ≤ intervalEnvelope h := by unfold intervalEnvelope; positivity
  have hrow := row_energy_le (fun i => h / (m i : ZMod s)) (modeCoeff m b n w h) hc
  simp only [heq] at hrow
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ √(((s : ℝ) * ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0) *
        intervalEnvelope h ^ 2) := Real.sqrt_le_sqrt hrow
    _ = _ := by rw [Real.sqrt_mul hpairs, Real.sqrt_sq hB]

end Prime

end EnergyFourier

open EnergyFourier

/-- The finite Fourier variance bound for complex weights. The collision sum
uses *all* indices, even masked ones. Steps may repeat, and the lengths `n i`
are unrestricted. -/
theorem grid_score_energy_complex {I : Type*} [Fintype I] (s : ℕ) [Fact s.Prime]
    (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hw0 : ∀ i, s ∣ m i → w i = 0) :
    (∑ a : ZMod s, ‖gridScore s m b n w a‖ ^ 2) ≤
      (s : ℝ) * (1 + Real.log s) ^ 2 *
        ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0 := by
  classical
  let U : Finset (ZMod s) := univ.erase 0
  let C : ℝ := ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0
  have hC : 0 ≤ (s : ℝ) * C := by dsimp [C]; positivity
  let K := √((s : ℝ) * C)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let G (h : ZMod s) : EuclideanSpace ℂ (ZMod s) := WithLp.toLp 2 (mode m b n w h)
  have hnorm : ‖(WithLp.toLp 2 (gridScore s m b n w) : EuclideanSpace ℂ (ZMod s))‖ ≤
      K * (1 + Real.log s) := calc
    _ = ‖∑ h ∈ U, G h‖ := by rw [score_eq_sum_modes m b n w hw0, WithLp.toLp_sum]
    _ ≤ ∑ h ∈ U, ‖G h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ U, K * intervalEnvelope h :=
      sum_le_sum fun h hh => norm_mode_le m b n w hw (mem_erase.mp hh).1
    _ = K * ∑ h ∈ U, intervalEnvelope h := (mul_sum ..).symm
    _ ≤ K * (1 + Real.log s) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun h _ _ => by unfold intervalEnvelope; positivity)).trans (sum_intervalEnvelope_le s)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, show K ^ 2 = (s : ℝ) * C from Real.sq_sqrt hC] at hs
  calc
    _ ≤ ((s : ℝ) * C) * (1 + Real.log s) ^ 2 := hs
    _ = _ := by dsimp [C]; ring

/-- Real signed-weight API for the grid score energy, with exact constant one.
Use `fun i => (bInt i : ZMod s)` for integer starts. -/
theorem grid_score_energy {I : Type*} [Fintype I] (s : ℕ) [Fact s.Prime]
    (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hw0 : ∀ i, s ∣ m i → w i = 0) :
    (∑ a : ZMod s, (gridScore s m b n w a) ^ 2) ≤
      (s : ℝ) * (1 + Real.log s) ^ 2 *
        ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0 := by
  have hs := grid_score_energy_complex s m b n (fun i => (w i : ℂ))
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw i)
    (fun i hi => by simp only [hw0 i hi, Complex.ofReal_zero])
  have he (a : ZMod s) : gridScore s m b n (fun i => (w i : ℂ)) a = Complex.ofReal (gridScore s m b n w a) := by
    simp only [gridScore, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_div]
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs

/-- Mean-score form of the variance estimate: dividing by the grid size costs
its square in the denominator, not a factor in the collision count. -/
theorem grid_score_mean_energy {I : Type*} [Fintype I] (s : ℕ) [Fact s.Prime]
    (m : I → ℕ) (b : I → ZMod s) (n : I → ℕ) (w : I → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hw0 : ∀ i, s ∣ m i → w i = 0) :
    (∑ a : ZMod s, (gridScore s m b n w a / (Fintype.card I : ℝ)) ^ 2) ≤
      ((s : ℝ) * (1 + Real.log s) ^ 2 *
        ∑ i : I, ∑ j : I, if m i % s = m j % s then (1 : ℝ) else 0) / (Fintype.card I : ℝ) ^ 2 := by
  simp only [div_pow, ← sum_div]
  exact div_le_div_of_nonneg_right (grid_score_energy s m b n w hw hw0) (sq_nonneg _)

end

end Grid15
