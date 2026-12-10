import Submission.Bias
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Zero-padded correlation Parseval and affine derivative lines
`ZMod p` indexes only the Fourier quadrature; spatial indices, differences, shifts
and all modulating phases are ordinary integer/real ones. In particular the quadratic
modulator need not descend to `ZMod p`. -/
namespace Erdos773.Bias
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

/-- Ordinary linear Fourier polynomial on a finite integer set (radians). -/
def linSum (s : Finset ℤ) (u : ℤ → ℂ) (b : ℝ) : ℂ := ∑ x ∈ s, u x * phase (b*x)

/-- Angular frequency of a grid sample; this definition does not round the input frequencies. -/
def gridFreq (p : ℕ) [NeZero p] (k : ZMod p) : ℝ := 2 * Real.pi * k.val / p

theorem phase_grid (p : ℕ) [NeZero p] (k : ZMod p) (x : ℤ) :
    phase (gridFreq p k * x) = ZMod.stdAddChar ((x : ZMod p) * k) := by
  rw [show (x : ZMod p) * k = ((x * (k.val:ℤ) : ℤ) : ZMod p) by simp, ZMod.stdAddChar_coe]
  unfold phase gridFreq
  congr 1; push_cast; ring

theorem grid_orthogonal (p : ℕ) [NeZero p] (x y : ℤ) :
    ∑ k : ZMod p, phase (gridFreq p k*x) * conj (phase (gridFreq p k*y)) =
      if (x : ZMod p) = (y : ZMod p) then (p : ℂ) else 0 := by
  have h (k : ZMod p) : phase (gridFreq p k*x) * conj (phase (gridFreq p k*y)) =
      ZMod.stdAddChar (((x-y : ℤ) : ZMod p) * k) := by
    rw [conj_phase, ← phase_add, ← phase_grid]
    congr 1; push_cast; ring
  simp_rw [h]
  by_cases he : (x : ZMod p) = (y : ZMod p)
  · simp [he, ZMod.card]
  · rw [if_neg he]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (by rw [Int.cast_sub]; exact sub_ne_zero.mpr he :
      ((x-y : ℤ) : ZMod p) ≠ 0))

/-- Exact ordinary Parseval from an alias-free grid. In the application the grid has
`p = 4*N+1` points, allowing the entire difference set as support. -/
theorem grid_parseval {p : ℕ} [NeZero p] (s : Finset ℤ) (u : ℤ → ℂ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod p) = (y : ZMod p) → x = y) :
    ∑ k : ZMod p, ‖linSum s u (gridFreq p k)‖^2 = (p : ℝ) * ∑ x ∈ s, ‖u x‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  calc
    _ = ∑ k : ZMod p, ∑ x ∈ s, ∑ y ∈ s,
        (u x * conj (u y)) * (phase (gridFreq p k*x) * conj (phase (gridFreq p k*y))) := by
      apply sum_congr rfl; intro k _
      simp only [linSum, map_sum, map_mul, sum_mul_sum]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring
    _ = ∑ x ∈ s, ∑ y ∈ s, (u x * conj (u y)) *
        (∑ k : ZMod p, phase (gridFreq p k*x) * conj (phase (gridFreq p k*y))) := by
      rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]; simp only [mul_sum]
    _ = _ := by
      rw [mul_sum]; apply sum_congr rfl; intro x hx
      simp_rw [grid_orthogonal]
      rw [sum_eq_single_of_mem x hx]
      · simp [mul_comm]
      · intro y hy hne
        rw [if_neg (fun hh ↦ hne (hinj x hx y hy hh).symm), mul_zero]

theorem cast_inj_box {p N : ℕ} (hl : 2*N < p) :
    ∀ x ∈ box N, ∀ y ∈ box N, (x : ZMod p) = (y : ZMod p) → x = y := by
  intro x hx y hy he
  have hd := ((ZMod.intCast_eq_intCast_iff x y p).mp he).dvd
  have h := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]; simp only [mem_box] at hx hy; omega)
  omega

/-- Correlation of two zero-padded words: the two source indices are in the box,
and their *integer* difference, not its residue class, equals the lag. -/
def corr (N : ℕ) (u v : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ x ∈ box N, ∑ y ∈ box N, if y = x+h then u y * conj (v x) else 0

theorem corr_eq_sum {N} (u v : ℤ → ℂ) (hu : ∀ x ∉ box N, u x = 0) (h : ℤ) :
    corr N u v h = ∑ x ∈ box N, u (x+h) * conj (v x) := by
  apply sum_congr rfl; intro x _
  rw [sum_ite_eq']; split
  · rfl
  · rename_i hh; simp [hu _ hh]

/-- The Fourier polynomial of the non-wrapping correlation factorizes even for an
arbitrary real angular frequency. -/
theorem linSum_corr (N : ℕ) (u v : ℤ → ℂ) (b : ℝ) :
    linSum (box (2*N)) (corr N u v) b =
      linSum (box N) u b * conj (linSum (box N) v b) := by
  unfold linSum corr
  simp only [sum_mul, map_sum, map_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x hx
  rw [sum_comm]
  apply sum_congr rfl; intro y hy
  have hmem : y-x ∈ box (2*N) := by simp only [mem_box] at *; omega
  rw [sum_eq_single_of_mem (y-x) hmem]
  · simp only [add_sub_cancel, ite_true, conj_phase]
    have hph : phase (b*((y-x:ℤ):ℝ)) = phase (b*y) * phase (-(b*x)) := by
      rw [← phase_add]; congr 1; push_cast; ring
    rw [hph]; ring
  · intro h _ hne
    rw [if_neg (by omega), zero_mul]

/-- `ℓ²` correlation is controlled by *one actual linear Fourier coefficient* times
`ℓ²(v)`. Selection of an ordinary real frequency is included in the conclusion. -/
theorem exists_linSum_corr_energy (N : ℕ) (u v : ℤ → ℂ) :
    ∃ b : ℝ, ∑ h ∈ box (2*N), ‖corr N u v h‖^2 ≤
      ‖linSum (box N) u b‖^2 * ∑ x ∈ box N, ‖v x‖^2 := by
  classical
  let p := 4*N+1
  have hp : 0 < p := by dsimp [p]; omega
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨k₀, _, hm⟩ := univ.exists_max_image
    (fun k : ZMod p ↦ ‖linSum (box N) u (gridFreq p k)‖^2) univ_nonempty
  refine ⟨gridFreq p k₀, ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply (mul_le_mul_iff_right₀ hp').mp
  rw [← grid_parseval _ _ (cast_inj_box (by dsimp [p]; omega : 2*(2*N) < p))]
  calc
    _ = ∑ k : ZMod p, ‖linSum (box N) u (gridFreq p k)‖^2 * ‖linSum (box N) v (gridFreq p k)‖^2 := by
      simp_rw [linSum_corr, norm_mul, Complex.norm_conj, mul_pow]
    _ ≤ ∑ k : ZMod p, ‖linSum (box N) u (gridFreq p k₀)‖^2 * ‖linSum (box N) v (gridFreq p k)‖^2 :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hm k (mem_univ _)) (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, grid_parseval _ _ (cast_inj_box (by dsimp [p]; omega : 2*N < p))]; ring

/-- The affine derivative-line inequality (unnormalized, no boundedness needed).
The coherent slope is `2*a`; the intercept `c` can be any real number. -/
theorem exists_quadSum_line_energy {N} (f : ℤ → ℂ) (hf : ∀ x ∉ box N, f x = 0) (a c : ℝ) :
    ∃ b : ℝ, ∑ h ∈ box (2*N), ‖derivSum N f h (2*a*h+c)‖^2 ≤
      ‖quadSum N f a b‖^2 * ∑ x ∈ box N, ‖f x‖^2 := by
  let u := fun y : ℤ ↦ f y * phase (a*(y:ℝ)^2)
  let v := fun x : ℤ ↦ u x * phase (-(c*x))
  have hu : ∀ x ∉ box N, u x = 0 := by intro x hx; simp [u, hf x hx]
  have hc (h : ℤ) : corr N u v h = phase (a*(h:ℝ)^2) * derivSum N f h (2*a*h+c) := by
    rw [corr_eq_sum _ _ hu, derivSum, mul_sum]; apply sum_congr rfl; intro x _
    simp only [v, u, map_mul, conj_phase, neg_neg, Int.cast_add]
    have he : phase (a*((x:ℝ)+h)^2) * phase (-(a*(x:ℝ)^2)) * phase (c*x) =
        phase (a*(h:ℝ)^2) * phase ((2*a*h+c)*x) := by
      repeat rw [← phase_add]
      congr 1; ring
    linear_combination (f (x+h) * conj (f x)) * he
  have hlin (b : ℝ) : linSum (box N) u b = quadSum N f a b := by
    apply sum_congr rfl; intro x _; simp [u, phase_add, mul_assoc]
  obtain ⟨b, hb⟩ := exists_linSum_corr_energy N u v
  exact ⟨b, by simpa only [hc, hlin, v, u, norm_mul, norm_phase, mul_one, one_mul] using hb⟩

end
end Erdos773.Bias
