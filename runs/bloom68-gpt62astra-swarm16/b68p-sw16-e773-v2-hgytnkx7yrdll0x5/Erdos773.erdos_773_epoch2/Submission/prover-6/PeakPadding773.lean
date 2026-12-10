import Submission.BiasTube
import Submission.PeakEnergy773

/-! # Ordinary derivative sums on a cyclic grid

The cyclic word uses signed integer representatives. On the support of the second factor,
`x+h` lies in the centered interval of radius `3*N`; hence there is no wrap in this sum.
The grid character has positive sign. Heights in `spectrum` are in units of N, not P.
-/

namespace Erdos773.PeakGrid
noncomputable section
open Finset Bias PeakEnergy773
open scoped BigOperators ComplexConjugate

variable {N P : ℕ} [NeZero P]

/-- Real turns of the standard representative. `gridFreq` is in radians. -/
def turn (k : ZMod P) : ℝ := (k.val : ℝ) / P

theorem gridFreq_eq (k : ZMod P) : gridFreq P k = 2 * Real.pi * turn k := by
  unfold gridFreq turn; ring

@[simp] theorem coe_turn (k : ZMod P) : (turn k : UnitAddCircle) = ZMod.toAddCircle k :=
  (ZMod.toAddCircle_apply k).symm

/-- Evaluate the zero-extended word at its signed representative. -/
def pad (P : ℕ) (f : ℤ → ℂ) (z : ZMod P) : ℂ := f z.valMinAbs

omit [NeZero P] in
theorem norm_pad_le_one {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod P) :
    ‖pad P f z‖ ≤ 1 := hf _

theorem signed_cast_of_mem_box {B : ℕ} (hB : 2*B < P) {x : ℤ} (hx : x ∈ box B) :
    (x : ZMod P).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩ <;> simp only [mem_box] at hx <;> omega

theorem pad_cast {B : ℕ} (hB : 2*B < P) {x : ℤ} (hx : x ∈ box B) (f : ℤ → ℂ) :
    pad P f x = f x := congrArg f (signed_cast_of_mem_box hB hx)

/-- Alias-free equality of the *complex coefficients*, not merely their norms. -/
theorem derivCoeff_pad {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) (hP : 6*N < P)
    {h : ℤ} (hh : h ∈ box (2*N)) (k : ZMod P) :
    derivCoeff (pad P f) (h : ZMod P) k = derivSum N f h (gridFreq P k) := by
  classical
  let g (z : ZMod P) := pad P f (z + h) * conj (pad P f z) * ZMod.stdAddChar (k*z)
  let S := (box N).image (fun x : ℤ => (x : ZMod P))
  change ∑ z, g z = _
  rw [← sum_subset (subset_univ S) (fun z _ (hz : z ∉ S) => show g z = 0 from by
    have hz' : z.valMinAbs ∉ box N := fun hm => hz (mem_image.mpr ⟨_, hm, z.coe_valMinAbs⟩)
    simp [g, pad, hs _ hz'])]
  rw [show S = (box N).image (fun x : ℤ => (x : ZMod P)) from rfl, sum_image]
  · refine sum_congr rfl fun x hx => ?_
    dsimp only [g]
    rw [← Int.cast_add, pad_cast (B := 3*N) (by omega) (by simp only [mem_box] at *; omega),
      pad_cast (by omega : 2*N < P) hx, phase_grid, mul_comm k]
  · exact fun x hx y hy => cast_inj_box (by omega : 2*N < P) x hx y hy

/-- Different real lifts of the same turn give the same ordinary derivative. -/
theorem derivSum_congr_turns (N : ℕ) (f : ℤ → ℂ) (h : ℤ) {u v : ℝ}
    (huv : (u : UnitAddCircle) = (v : UnitAddCircle)) :
    derivSum N f h (2*Real.pi*u) = derivSum N f h (2*Real.pi*v) := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp huv)
  simp only [zsmul_eq_mul, mul_one] at hj
  rw [show 2*Real.pi*u = 2*Real.pi*v + 2*Real.pi*(j:ℝ) by rw [hj]; ring,
    derivSum_add_full_turn]

/-- The same equality using any lift of the grid node in turns, e.g. a nearby signed
lift rather than `k.val/P` if the input lies just to the left of zero. -/
theorem derivCoeff_pad_of_turn {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) (hP : 6*N < P)
    {h : ℤ} (hh : h ∈ box (2*N)) {k : ZMod P} {u : ℝ}
    (hu : (u : UnitAddCircle) = ZMod.toAddCircle k) :
    derivCoeff (pad P f) (h : ZMod P) k = derivSum N f h (2*Real.pi*u) := by
  rw [derivCoeff_pad hs hP hh, gridFreq_eq]
  exact derivSum_congr_turns _ _ _ ((coe_turn k).trans hu.symm)

/-- Literal positive `exp(2π i u x)` version of the padding formula. -/
theorem derivCoeff_pad_exp {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) (hP : 6*N < P)
    {h : ℤ} (hh : h ∈ box (2*N)) {k : ZMod P} {u : ℝ}
    (hu : (u : UnitAddCircle) = ZMod.toAddCircle k) :
    derivCoeff (pad P f) (h : ZMod P) k = ∑ x ∈ box N, f (x+h) * conj (f x) *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ)*x) := by
  rw [derivCoeff_pad_of_turn hs hP hh hu]
  refine sum_congr rfl fun x _ => ?_
  rw [show phase ((2*Real.pi*u)*(x:ℝ)) = Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ)*x) by
    unfold phase; congr 1; push_cast; ring]

/-- Adapter for a normalized, negative-sign Fourier transform of the derivative
(`TriCRT.hat S N (delta f h) ξ`). `S` need not be the entire signed box. -/
theorem norm_neg_hat_eq {N : ℕ} {S : Finset ℤ} {f : ℤ → ℂ} (hS : ∀ x ∉ S, f x = 0)
    (hs : ∀ x ∉ box N, f x = 0) (h : ℤ) (ξ : ℝ) :
    ‖(∑ x ∈ S, f (x+h) * conj (f x) * phase (2*Real.pi*(-ξ*x))) / (N:ℂ)‖ =
      derivPeak N f h (2*Real.pi*(-ξ)) := by
  let g (x : ℤ) := f (x+h) * conj (f x) * phase ((2*Real.pi*(-ξ))*(x:ℝ))
  have hz (x : ℤ) (h0 : f x = 0) : g x = 0 := by simp [g, h0]
  have he : ∑ x ∈ S, g x = ∑ x ∈ box N, g x :=
    (sum_subset (subset_union_left (s₂ := box N)) (fun x _ hx => hz x (hS x hx))).trans
      (sum_subset (subset_union_right (s₁ := S)) (fun x _ hx => hz x (hs x hx))).symm
  simpa only [← mul_assoc, norm_div, Complex.norm_natCast, derivPeak, derivSum] using
    congrArg (fun z : ℂ => ‖z‖ / (N:ℝ)) he

/-- Finite peak spectrum with the unwrapped lag constraint and the original N-units. -/
def spectrum (N P : ℕ) [NeZero P] (f : ℤ → ℂ) (τ : ℝ) : Finset (ZMod P × ZMod P) :=
  univ.filter fun p => p.1.valMinAbs ∈ Bias.box (2*N) ∧ τ * N ≤ peak (pad P f) p.1 p.2

@[simp] theorem mem_spectrum {f : ℤ → ℂ} {τ : ℝ} {p : ZMod P × ZMod P} :
    p ∈ spectrum N P f τ ↔ p.1.valMinAbs ∈ Bias.box (2*N) ∧ τ*N ≤ peak (pad P f) p.1 p.2 := by
  simp [spectrum]

/-- Canonical integer-lag and ordinary-peak meaning of every selected cyclic node. -/
theorem mem_spectrum_iff {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) (hP : 6*N < P)
    (hN : 0 < N) {h : ℤ} (hh : h ∈ box (2*N)) {k : ZMod P} {u τ : ℝ}
    (hu : (u : UnitAddCircle) = ZMod.toAddCircle k) :
    ((h : ZMod P), k) ∈ spectrum N P f τ ↔ τ ≤ derivPeak N f h (2*Real.pi*u) := by
  rw [mem_spectrum, derivPeak, le_div_iff₀ (Nat.cast_pos.mpr hN)]
  simp only [signed_cast_of_mem_box (by omega : 2*(2*N) < P) hh, hh, true_and, peak,
    derivCoeff_pad_of_turn hs hP hh hu]

theorem spectrum_peak_units {f : ℤ → ℂ} {τ : ℝ} {p : ZMod P × ZMod P}
    (hp : p ∈ spectrum N P f τ) : (τ*N/P)*P ≤ peak (pad P f) p.1 p.2 := by
  simpa [NeZero.ne P] using (mem_spectrum.mp hp).2

end
end Erdos773.PeakGrid
