import Submission.LFCore

/-!
# Fourier analysis on a finite grid

Orthogonality of powers of a primitive root of unity, Parseval on that grid, and
a bound for a pairing of a Dirichlet polynomial with shifted Fourier coefficients.
-/

noncomputable section
namespace ET.LF
open Finset Real
open scoped ComplexConjugate

/-- Points of the grid of `L`th roots of unity. -/
def grid (L j : ℕ) : ℂ := Complex.exp (2 * (π:ℂ) * Complex.I / L) ^ j

@[simp] lemma norm_grid (L j : ℕ) : ‖grid L j‖ = 1 := by
  simp [grid, Complex.norm_exp, Complex.div_re]

lemma grid_pow_swap (L j c : ℕ) : grid L j ^ c = grid L c ^ j :=
  pow_right_comm _ _ _

/-- Discrete orthogonality, for differences smaller in absolute value than `L`. -/
lemma grid_sum {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (∑ j ∈ range L, grid L j ^ ((a:ℤ) - b)) = if a = b then (L:ℂ) else 0 := by
  by_cases e : a = b
  · subst a; simp
  rw [if_neg e]
  have hζ := Complex.isPrimitiveRoot_exp L (by omega)
  have hb₀ : grid L b ≠ 0 := norm_pos_iff.mp (by simp)
  have hne : grid L a / grid L b ≠ 1 :=
    fun h ↦ e (hζ.pow_inj ha hb ((div_eq_one_iff_eq hb₀).mp h))
  have hpow (c : ℕ) : grid L c ^ L = 1 := by
    rw [grid, pow_right_comm, hζ.pow_eq_one, one_pow]
  have he (j) : grid L j ^ ((a:ℤ) - b) = (grid L a / grid L b)^j := by
    rw [unit_sub_pow (norm_grid L j), grid_pow_swap L j a, grid_pow_swap L j b,
      div_pow, div_eq_mul_inv, Complex.inv_eq_conj (by simp)]
  simp_rw [he]
  rw [geom_sum_eq hne, div_pow, hpow, hpow]
  simp

lemma grid_gram {L a b : ℕ} (ha : a < L) (hb : b < L) :
    gram (range L) (fun j i ↦ grid L j ^ i) a b = if a = b then (L:ℂ) else 0 := by
  rw [← grid_sum ha hb]
  simp_rw [gram, unit_sub_pow (norm_grid _ _)]

lemma grid_parseval {L T : ℕ} (h : T ≤ L) (v : ℕ → ℂ) :
    (∑ j ∈ range L, ‖∑ a ∈ range T, v a * grid L j ^ a‖^2) =
      (L:ℝ) * ∑ a ∈ range T, ‖v a‖^2 := by
  apply Complex.ofReal_injective
  rw [gram_expand (range L) (range T) (fun j a ↦ grid L j ^ a) v, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha' := (mem_range.mp ha).trans_le h
  rw [sum_eq_single_of_mem a ha]
  · rw [grid_gram ha' ha', if_pos rfl, Complex.mul_conj', Complex.ofReal_pow, mul_comm]
  · intro b hb hba
    rw [grid_gram ha' ((mem_range.mp hb).trans_le h), if_neg hba.symm, mul_zero]

lemma grid_geom_sq {L T : ℕ} (h : T ≤ L) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ j ∈ range L, ‖geom T (z * grid L j)‖^2) = (L:ℝ) * T := by
  simpa [geom, mul_pow, hz] using grid_parseval h (fun a ↦ z^a)

/-- Unnormalized discrete Fourier transform, with integral frequency. -/
def dft (L : ℕ) (b : ℕ → ℂ) (t : ℤ) := ∑ j ∈ range L, b j * grid L j ^ t

lemma dft_shift (L k : ℕ) (b : ℕ → ℂ) :
    (∑ c ∈ range L, ‖dft L b ((c:ℤ) - k)‖^2) = (L:ℝ) * ∑ j ∈ range L, ‖b j‖^2 := by
  let v j := b j * conj (grid L j ^ k)
  have he (c : ℕ) : dft L b ((c:ℤ) - k) = ∑ j ∈ range L, v j * grid L c ^ j := by
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [v]
    rw [unit_sub_pow (norm_grid L j), grid_pow_swap L j c]
    ring
  simp_rw [he]
  rw [grid_parseval le_rfl v]
  simp [v]

lemma dft_bound (L k : ℕ) {b : ℕ → ℂ} (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ c ∈ range L, ‖dft L b ((c:ℤ) - k)‖^2) ≤ (L:ℝ)^2 := by
  rw [dft_shift, sq (L:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _j ∈ range L, (1:ℝ) := sum_le_sum fun j _ ↦
      by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
    _ = _ := by simp

/-- Pair a block of `L` frequencies of `dp` against `dft`. -/
lemma block_bound {s : Finset ℕ} {f b : ℕ → ℂ} {R X : ℝ} {L k : ℕ}
    (hk : k < L) (hL : (L:ℝ) ≤ R) (hX : 0 ≤ X) (hb : ∀ j, ‖b j‖ ≤ 1)
    (he : (∑ t ∈ freqs R, ‖dp s f t‖^2) ≤ X^2) :
    ‖∑ c ∈ range L, dp s f ((c:ℤ) - k) * dft L b ((c:ℤ) - k)‖ ≤ (L:ℝ) * X := by
  let q (c : ℕ) : ℤ := (c:ℤ) - k
  have hq (c) (hc : c ∈ range L) : q c ∈ freqs R := by
    have hc' : (c:ℝ) < L := by exact_mod_cast mem_range.mp hc
    have hk' : (k:ℝ) < L := by exact_mod_cast hk
    rw [mem_freqs]
    dsimp only [q]
    push_cast
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) c],
      by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hi : Set.InjOn q (range L) := by
    intro a _ c _ e
    dsimp only [q] at e
    omega
  have hp : (∑ c ∈ range L, ‖dp s f (q c)‖^2) ≤ X^2 :=
    (sum_inj_le (F := fun t ↦ ‖dp s f t‖^2) (fun _ ↦ sq_nonneg _) q hq hi).trans he
  calc
    _ ≤ ∑ c ∈ range L, ‖dp s f (q c)‖ * ‖dft L b (q c)‖ := by
      simp_rw [← norm_mul]; exact norm_sum_le _ _
    _ ≤ X * L := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hX, hp⟩)
        (Real.sqrt_le_iff.mpr ⟨by positivity, dft_bound L k hb⟩) (Real.sqrt_nonneg _) hX
    _ = _ := mul_comm _ _

end ET.LF
