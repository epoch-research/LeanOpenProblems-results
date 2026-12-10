import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Ordinary quadratic bias and the real even dictionary
All arguments to `phase`, `quadSum`, and `derivSum` are in **radians**.
The normalization of an integer Fourier sum is by `N`, not the size of the signed box.
The scalar root indexed by `i : Fin N` is `i.val + 1`, not `i.val`. -/

namespace Erdos773.Bias
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

/-- Finite summation window, including zero. -/
def box (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)

@[simp] theorem mem_box {N : ℕ} {x : ℤ} : x ∈ box N ↔ -(N : ℤ) ≤ x ∧ x ≤ N := mem_Icc

@[simp] theorem card_box (N : ℕ) : (box N).card = 2 * N + 1 := by
  rw [box, Int.card_Icc]; omega

/-- `exp(i t)` (radian convention). -/
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem re_phase (t : ℝ) : (phase t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
@[simp] theorem im_phase (t : ℝ) : (phase t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] theorem conj_phase (s : ℝ) : conj (phase s) = phase (-s) := by
  apply Complex.ext <;> simp

theorem phase_lipschitz (s t : ℝ) : ‖phase s - phase t‖ ≤ |s-t| := by
  calc
    _ = ‖(phase (s-t) - 1) * phase t‖ := by
      congr 1; rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
    _ = ‖phase (s-t) - 1‖ := by simp
    _ ≤ |s-t| := by
      simpa [phase, mul_comm Complex.I, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s-t))

/-- Ordinary (unnormalized, non-wrapping) quadratic phase sum. -/
def quadSum (N : ℕ) (f : ℤ → ℂ) (a b : ℝ) : ℂ :=
  ∑ x ∈ box N, f x * phase (a * (x:ℝ)^2 + b*x)

/-- Ordinary derivative peak, with positive-sign exponential; no cyclic wrap in `x+h`. -/
def derivSum (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (ω : ℝ) : ℂ :=
  ∑ x ∈ box N, f (x+h) * conj (f x) * phase (ω*x)

/-- Real even extension by zero on `ℤ`, including at zero. -/
def evenExt {N : ℕ} (f : Fin N → ℝ) (x : ℤ) : ℝ :=
  if h : 0 < x.natAbs ∧ x.natAbs ≤ N then f ⟨x.natAbs-1, by omega⟩ else 0

@[simp] theorem evenExt_zero {N} (f : Fin N → ℝ) : evenExt f 0 = 0 := by simp [evenExt]

@[simp] theorem evenExt_neg {N} (f : Fin N → ℝ) (x : ℤ) : evenExt f (-x) = evenExt f x := by
  simp [evenExt]

theorem evenExt_off {N} (f : Fin N → ℝ) {x : ℤ} (hx : x ∉ box N) : evenExt f x = 0 := by
  have : ¬(0 < x.natAbs ∧ x.natAbs ≤ N) := by
    intro h
    apply hx
    rcases Int.natAbs_eq x with hh | hh <;> rw [mem_box] <;> omega
  rw [evenExt, dif_neg this]

theorem abs_evenExt_le_one {N} {f : Fin N → ℝ} (hf : ∀ i, |f i| ≤ 1) (x : ℤ) :
    |evenExt f x| ≤ 1 := by
  unfold evenExt
  split <;> simp_all

/-- Positive integer associated to a finite index. -/
def rootInt {N} (i : Fin N) : ℤ := ((i.val+1 : ℕ) : ℤ)

@[simp] theorem evenExt_rootInt {N} (f : Fin N → ℝ) (i : Fin N) :
    evenExt f (rootInt i) = f i := by
  have hr : (rootInt i).natAbs = i.val+1 := Int.natAbs_natCast _
  rw [evenExt, dif_pos (by rw [hr]; omega)]
  congr 1

/-- Pair the positive and negative roots without dropping the center term. -/
theorem sum_box {M : Type*} [AddCommMonoid M] (g : ℤ → M) (N : ℕ) :
    ∑ x ∈ box N, g x = g 0 + ∑ i : Fin N, (g (rootInt i) + g (-rootInt i)) := by
  induction N with
  | zero => simp [box]
  | succ n ih =>
    have hb : box (n+1) = insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (box n)) := by
      ext x; simp; omega
    rw [hb, sum_insert (by simp; omega), sum_insert (by simp), ih,
        Fin.sum_univ_castSucc]
    dsimp [rootInt, Fin.last]
    ac_rfl

/-- The real even atom on the unsigned root space. -/
def atom {N : ℕ} (a b c : ℝ) (i : Fin N) : ℝ :=
  Real.cos (a*((i.val:ℝ)+1)^2+c) * Real.cos (b*((i.val:ℝ)+1))

/-- Uniform normalized correlation on `Fin N`; `N = 0` uses Lean's total division. -/
def atomMean {N} (f : Fin N → ℝ) (a b c : ℝ) : ℝ := (∑ i, f i * atom a b c i) / N

private theorem phase_pair (u v : ℝ) :
    phase (u+v) + phase (u-v) = (2 * (Real.cos v : ℂ)) * phase u := by
  rw [sub_eq_add_neg, phase_add, phase_add, ← mul_add]
  have h : phase v + phase (-v) = 2 * (Real.cos v : ℂ) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re]; ring
  rw [h, mul_comm]

/-- Rotating a complex quadratic sum by the *constant* phase `c` gives precisely
`2N` times the signed real atom correlation as its real part. -/
theorem quadSum_rotated_re {N} (f : Fin N → ℝ) (a b c : ℝ) :
    (phase c * quadSum N (fun x ↦ (evenExt f x : ℂ)) a b).re =
    2 * N * atomMean f a b c := by
  cases eq_or_ne N 0 with
  | inl hz => subst N; simp [quadSum, sum_box]
  | inr hn =>
    rw [quadSum, sum_box]
    simp only [evenExt_zero, Complex.ofReal_zero, zero_mul, zero_add, evenExt_neg,
      evenExt_rootInt, Int.cast_neg, neg_sq, mul_neg, ← sub_eq_add_neg,
      ← mul_add, phase_pair, mul_sum, Complex.re_sum]
    rw [atomMean, show 2 * (N:ℝ) * ((∑ i, f i * atom a b c i) / N) =
      ∑ i, 2 * (f i * atom a b c i) by
        rw [← mul_sum]; field_simp]
    apply sum_congr rfl; intro i _
    let n : ℝ := (i.val:ℝ)+1
    have hr : (rootInt i : ℝ) = n := by simp [rootInt, n]
    rw [hr]
    rw [show phase c * (↑(f i) * (2 * (Real.cos (b*n) : ℂ) * phase (a*n^2))) =
      (↑(2 * f i * Real.cos (b*n)) : ℂ) * phase (a*n^2+c) by
        rw [phase_add]; push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_phase, atom, n]; ring

/-- The phase angle can be chosen exactly; no loss of a real/imaginary factor. -/
theorem exists_atomMean_eq {N} (f : Fin N → ℝ) (a b : ℝ) :
    ∃ c : ℝ, ‖quadSum N (fun x ↦ (evenExt f x : ℂ)) a b‖ =
      2 * N * atomMean f a b c := by
  let z := quadSum N (fun x ↦ (evenExt f x : ℂ)) a b
  refine ⟨-z.arg, ?_⟩
  rw [← quadSum_rotated_re]
  change ‖z‖ = (phase (-z.arg) * z).re
  have h := Complex.norm_mul_exp_arg_mul_I z
  change (‖z‖ : ℂ) * phase z.arg = z at h
  conv_rhs => arg 1; rhs; rw [← h]
  rw [mul_left_comm, ← phase_add]; simp

/-- Dual interface for clipped models: a bound for every real atom controls every
ordinary quadratic phase sum on the signed zero-extension. -/
theorem quadSum_le_of_atomMean_le {N} {f : Fin N → ℝ} {B : ℝ}
    (h : ∀ a b c, |atomMean f a b c| ≤ B) (a b : ℝ) :
    ‖quadSum N (fun x ↦ (evenExt f x : ℂ)) a b‖ ≤ 2 * N * B := by
  obtain ⟨c, hc⟩ := exists_atomMean_eq f a b
  rw [hc]; gcongr; exact (le_abs_self _).trans (h a b c)

theorem abs_atomMean_mul_le {N} (f : Fin N → ℝ) (a b c : ℝ) :
    2 * N * |atomMean f a b c| ≤ ‖quadSum N (fun x ↦ (evenExt f x : ℂ)) a b‖ := by
  have h := Complex.abs_re_le_norm (phase c * quadSum N (fun x ↦ (evenExt f x : ℂ)) a b)
  rw [quadSum_rotated_re] at h
  simpa [abs_mul] using h

/-- The normalized bias of the real even dictionary, taking the supremum in all
three radian parameters. The exact constant-phase witness above is often simpler to use. -/
def atomBias {N} (f : Fin N → ℝ) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ × ℝ ↦ |atomMean f p.1 p.2.1 p.2.2|)

theorem abs_atom_le_one {N} (a b c : ℝ) (i : Fin N) : |atom a b c i| ≤ 1 := by
  rw [atom, abs_mul]
  exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)

theorem abs_atomMean_le_atomBias {N} (f : Fin N → ℝ) (a b c : ℝ) :
    |atomMean f a b c| ≤ atomBias f := by
  unfold atomBias
  refine le_csSup ?_ ⟨(a,b,c), rfl⟩
  refine ⟨(∑ i, |f i|) / N, ?_⟩
  rintro _ ⟨⟨α, β, γ⟩, rfl⟩
  change |atomMean f α β γ| ≤ _
  rw [atomMean, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_atom_le_one _ _ _ _)

theorem quadSum_le_atomBias {N} (f : Fin N → ℝ) (a b : ℝ) :
    ‖quadSum N (fun x ↦ (evenExt f x : ℂ)) a b‖ ≤ 2 * N * atomBias f :=
  quadSum_le_of_atomMean_le (abs_atomMean_le_atomBias f) a b

end
end Erdos773.Bias
