import Submission.Proof.BufferRootKernel
import Submission.Proof.EdgePrime

/-! # Pair mass above a strict lower log cut

Replacing the inner prime prefix by length leaves a truncated linear ramp.
Integrating the outer prefix estimates that ramp, hence the mass of every
triangle `x+y ≤ t`. Taking one box difference and averaging gives the pair
estimate without paying discrepancy separately on a partition of the box.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Root
open Finset Real MeasureTheory Parity Tower
noncomputable section

/-- If each prefix has discrepancy at most `B`, the product measure has
error at most `B*(2*U+B)` on triangles of height `0 ≤ t ≤ U`. -/
theorem triangle_estimate {ι : Type*} (S : Finset ι) (x w : ι → ℝ) {U B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i ∈ S, 0 < x i ∧ x i ≤ U) (hw : ∀ i ∈ S, 0 ≤ w i)
    (he : ∀ t, 0 ≤ t → t ≤ U → |layer S x w 0 t - t| ≤ B) {t : ℝ} (ht : 0 ≤ t) (htU : t ≤ U) :
    |layer (S ×ˢ S) (fun p => x p.1 + x p.2) (fun p => w p.1 * w p.2) 0 t - t^2/2| ≤ B*(2*U+B) := by
  have hm := (abs_le.mp (he U (ht.trans htU) le_rfl)).2
  rw [layer_zero, filter_eq_self.mpr (fun i hi => (hx i hi).2)] at hm
  have hinner (i : ι) (hi : i ∈ S) : |layer S x w 0 (t-x i) - ramp 1 (t-x i)| ≤ B := by
    by_cases hs : 0 ≤ t-x i
    · simpa only [ramp, if_pos hs, basis_one] using he (t-x i) hs ((sub_le_self t (hx i hi).1.le).trans htU)
    · rw [layer_eq_zero _ _ _ _ (fun j hj => (lt_of_not_ge hs).trans (hx j hj).1), ramp, if_neg hs]
      simpa only [sub_zero, abs_zero] using hB
  have htri : layer (S ×ˢ S) (fun p => x p.1 + x p.2) (fun p => w p.1 * w p.2) 0 t =
      ∑ i ∈ S, w i * layer S x w 0 (t-x i) := by
    simp only [layer, sum_product, mul_sum, mul_assoc, ← sub_sub]
  have hreplace : |layer (S ×ˢ S) (fun p => x p.1 + x p.2) (fun p => w p.1 * w p.2) 0 t -
      layer S x w 1 t| ≤ (U+B)*B := by
    rw [htri, layer, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ i ∈ S, w i * B := sum_le_sum fun i hi => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hinner i hi) (hw i hi)
      _ ≤ (U+B)*B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hm]) hB
  have eint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun v => layer S x w 0 v - v) (C := B) (fun v hv => by
      rw [Set.uIoc_of_le ht] at hv; exact he v hv.1.le (hv.2.trans htU))
  rw [intervalIntegral.integral_sub (g := fun v : ℝ => v) (layer_int ..) (continuous_id.intervalIntegrable ..),
    integral_layer S x w 0 ht, layer_eq_zero _ _ _ _ (fun i hi => (hx i hi).1), integral_id] at eint
  simp only [Real.norm_eq_abs, sub_zero, zero_pow (by decide : 2 ≠ 0), abs_of_nonneg ht] at eint
  calc
    _ ≤ _ := abs_sub_le _ (layer S x w 1 t) (t^2/2)
    _ ≤ (U+B)*B + B*t := add_le_add hreplace eint
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left htU hB]

/-- Primes in the *half-open* translated log interval `(a,a+U]`. -/
def logBand (a U : ℝ) : Finset ℕ := Nat.primesLE ⌊exp (a+U)⌋₊ \ Nat.primesLE ⌊exp a⌋₊

theorem mem_logBand {a U : ℝ} {p : ℕ} : p ∈ logBand a U ↔ p.Prime ∧ a < log p ∧ log p ≤ a+U := by
  rw [logBand, mem_primesLE_sdiff_floor]
  by_cases hp : p.Prime
  · rw [← lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos), ← log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)]
  · simp [hp]

/-- Absolute interval-discrepancy constant for the prime measure `log p / p`. -/
def bandError : ℝ := 2*primeLogBound

theorem bandError_pos : 0 < bandError := mul_pos (by norm_num) primeLogBound_pos

/-- The same prime pool works at every prefix, including the top endpoint. -/
theorem band_prefix {a U t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (htU : t ≤ U) :
    |layer (logBand a U) (fun p => log p - a) (fun p => log p / p) 0 t - t| ≤ bandError := by
  have hf : (logBand a U).filter (fun p : ℕ => log p-a ≤ t) = logBand a t := by
    ext p; rw [mem_filter, mem_logBand, mem_logBand]
    constructor
    · rintro ⟨⟨hp, ha', _⟩, ht'⟩; exact ⟨hp, ha', by linarith only [ht']⟩
    · rintro ⟨hp, ha', ht'⟩; exact ⟨⟨hp, ha', by linarith only [ht',htU]⟩,by linarith only [ht']⟩
  have sub : Nat.primesLE ⌊exp a⌋₊ ⊆ Nat.primesLE ⌊exp (a+t)⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (le_add_of_nonneg_right ht)))
  rw [layer_zero, hf, logBand, sum_sdiff_eq_sub sub]
  have e₁ := prime_log_prefix_estimate (one_le_exp_iff.mpr ha)
  have e₂ := prime_log_prefix_estimate (one_le_exp_iff.mpr (add_nonneg ha ht))
  rw [log_exp, abs_le] at e₁ e₂
  exact abs_le.mpr ⟨by dsimp [bandError]; linarith only [e₁.2,e₂.1],
    by dsimp [bandError]; linarith only [e₁.1,e₂.2]⟩

/-- Uniform budget after dividing the sharp box error by its width. -/
def pairError (j : ℕ) : ℝ := 2*bandError*(3*((j+1:ℕ):ℝ)+bandError)

theorem pairError_nonneg (j : ℕ) : 0 ≤ pairError j := by
  have := bandError_pos; unfold pairError; positivity

/-- The center in the translated log-product coordinate is `2H`. The two-sided
estimate retains that entire main term, not the mass at a clipped window edge. -/
theorem log_pair_estimate (j : ℕ) {a h : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ h) :
    let H := radius j h
    let S := logBand a (3*H)
    |(∑ p ∈ S ×ˢ S, (log p.1 / p.1) * (log p.2 / p.2) *
        spline j h (log p.1 + log p.2 - (2*a+2*H))) - 2*H| ≤ pairError j := by
  let H := radius j h
  let S := logBand a (3*H)
  let x := fun p : ℕ => log p-a
  let w := fun p : ℕ => log p/(p:ℝ)
  have hh' := zero_lt_one.trans_le hh
  have hH : 0 ≤ H := by dsimp [H,radius]; positivity
  have hr : ((j+1:ℕ):ℝ)*h = 2*H := by dsimp [H,radius]; ring
  have et := box_estimate (S ×ˢ S) (fun p => x p.1 + x p.2) (fun p => w p.1*w p.2) hh'
    (fun _ ht htU => triangle_estimate S x w bandError_pos.le (fun i hi => by
      obtain ⟨_,h₁,h₂⟩ := mem_logBand.mp hi
      exact ⟨sub_pos.mpr h₁,by dsimp [x]; linarith only [h₂]⟩)
      (fun i _ => div_nonneg (log_natCast_nonneg i) i.cast_nonneg) (fun _ => band_prefix ha) ht htU)
    j hH (by linarith only [hr] : H + ((j+1:ℕ):ℝ)*h ≤ 3*H)
  rw [box_eq] at et
  have earg (p : ℕ × ℕ) : x p.1 + x p.2 - 2*H = log p.1 + log p.2 - (2*a+2*H) := by
    dsimp [x,H]; ring
  simp only [← show H = radius j h from rfl, ← two_mul, earg] at et
  refine et.trans ?_
  rw [div_le_iff₀ hh']; unfold pairError
  have hb := mul_le_mul_of_nonneg_left hh (sq_nonneg bandError)
  nlinarith only [hb, congrArg (fun z : ℝ => 6*bandError*z) hr]

end
end Erdos970.Research.Brun.Edge.Buffer.Root
