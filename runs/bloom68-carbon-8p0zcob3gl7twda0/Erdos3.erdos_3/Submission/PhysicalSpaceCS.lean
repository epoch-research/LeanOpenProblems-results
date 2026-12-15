import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Physical-Space Additive Combinatorics Engine

This module proves core Fourier-free physical-space inequalities on arbitrary finite additive
abelian groups `G`:

1. **`conv_pow_sq_le_corr_pow_mul`**: Exact physical-space convolution-to-autocorrelation
   Cauchy–Schwarz inequality
   $$\left(\sum_{z \in G} \left(\sum_{x \in G} g(x)\,h(z - x)\right)^{k+1}\right)^2
     \le \left(\sum_{s \in G} \left(\sum_{x \in G} g(x)\,g(x + s)\right)^{k+1}\right)
         \left(\sum_{s \in G} \left(\sum_{x \in G} h(x)\,h(x + s)\right)^{k+1}\right)$$
   for every `k : ℕ` (both odd and even exponents `k + 1 ≥ 1`), proved purely by `Finset.sum`
   bijections and Cauchy–Schwarz with zero Fourier analysis.
2. **`hole_to_increment_ineq`**: Truncation-free Measure-Free Hole-to-Increment inequality
   showing that for any `A : Finset G`, any `Φ : G → ℝ`, and any probability weight `ν : G → ℝ`
   whose translates never exceed density `(1 + η) * |A| / |G|` on `A`, the `L²` deviation of `Φ`
   from `L` controls `L - H_ν(0)` directly.
-/

namespace Erdos3

section CauchySchwarz

/-- Elementary finite-sum Cauchy–Schwarz inequality proved via `∑ᵢ ∑ⱼ (f i * g j - f j * g i)^2 ≥ 0`. -/
theorem finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 : ∀ i j : ι,
        (f i * g j - f j * g i) ^ 2 =
          f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

end CauchySchwarz

section ConvolutionCS

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized convolution `(g ⋆ h)(z) = ∑ x, g(x) h(z - x)`. -/
def uconv (g h : G → ℝ) (z : G) : ℝ :=
  ∑ x : G, g x * h (z - x)

/-- Unnormalized autocorrelation `corr(g)(s) = ∑ x, g(x) g(x + s)`. -/
def ucorr (g : G → ℝ) (s : G) : ℝ :=
  ∑ x : G, g x * g (x + s)

omit [AddCommGroup G] in
/-- Expansion of `(∑ x : G, a x) ^ k` as a sum over tuples `y : Fin k → G` of `∏ i, a (y i)`. -/
theorem sum_pow_eq_sum_pi (a : G → ℝ) (k : ℕ) :
    (∑ x : G, a x) ^ k = ∑ y : Fin k → G, ∏ i : Fin k, a (y i) := by
  classical
  simpa using (Fintype.sum_pow a k)

/-- Step 1 of physical-space convolution CS: factor `∑ z, (uconv g h z) ^ (k + 1)` over shift
tuples `t : Fin k → G` into separated `u` and `v` sums. -/
theorem sum_uconv_pow_eq (g h : G → ℝ) (k : ℕ) :
    ∑ z : G, (uconv g h z) ^ (k + 1) =
      ∑ t : Fin k → G,
        (∑ u : G, g u * ∏ i : Fin k, g (u + t i)) *
        (∑ v : G, h v * ∏ i : Fin k, h (v - t i)) := by
  classical
  have hlhs :
      ∑ z : G, (uconv g h z) ^ (k + 1) =
        ∑ z : G, ∑ u : G, ∑ x : Fin k → G,
          (g u * ∏ i : Fin k, g (x i)) * (h (z - u) * ∏ i : Fin k, h (z - x i)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [pow_succ', uconv, sum_pow_eq_sum_pi]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hlhs]
  -- Re-index `x : Fin k → G` by `t i = x i - u`, i.e. `x i = u + t i`, and `z` by `v = z - u`
  have hreidx :
      (∑ z : G, ∑ u : G, ∑ x : Fin k → G,
          (g u * ∏ i : Fin k, g (x i)) * (h (z - u) * ∏ i : Fin k, h (z - x i))) =
        ∑ t : Fin k → G, ∑ u : G, ∑ v : G,
          (g u * ∏ i : Fin k, g (u + t i)) * (h v * ∏ i : Fin k, h (v - t i)) := by
    -- First swap `z` and `u`, then substitute `v = z - u`
    rw [Finset.sum_comm]
    have hstep1 :
        (∑ u : G, ∑ z : G, ∑ x : Fin k → G,
            (g u * ∏ i : Fin k, g (x i)) * (h (z - u) * ∏ i : Fin k, h (z - x i))) =
          ∑ u : G, ∑ v : G, ∑ t : Fin k → G,
            (g u * ∏ i : Fin k, g (u + t i)) * (h v * ∏ i : Fin k, h (v - t i)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun z ↦ ?_
      refine Fintype.sum_equiv
        { toFun := fun (x : Fin k → G) i ↦ x i - u
          invFun := fun (t : Fin k → G) i ↦ u + t i
          left_inv := fun x ↦ funext fun i ↦ add_sub_cancel u (x i)
          right_inv := fun t ↦ funext fun i ↦ add_sub_cancel_left u (t i) } _ _ fun x ↦ ?_
      have hz : ∀ i : Fin k, z - x i = (z - u) - (x i - u) := fun i ↦ by abel
      have hx : ∀ i : Fin k, u + (x i - u) = x i := fun i ↦ by abel
      simp only [Equiv.subRight_apply, Equiv.coe_fn_mk, hz, hx]
    rw [hstep1]
    have hswap_inner :
        (∑ u : G, ∑ v : G, ∑ t : Fin k → G,
            (g u * ∏ i : Fin k, g (u + t i)) * (h v * ∏ i : Fin k, h (v - t i))) =
          ∑ u : G, ∑ t : Fin k → G, ∑ v : G,
            (g u * ∏ i : Fin k, g (u + t i)) * (h v * ∏ i : Fin k, h (v - t i)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap_inner, Finset.sum_comm]
  rw [hreidx]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Step 2 of physical-space convolution CS: the `ℓ²` norm of the `t`-indexed factor equals the
`(k + 1)`-th autocorrelation moment `∑ s : G, (ucorr g s) ^ (k + 1)`. -/
theorem sum_sq_uconv_factor_eq_ucorr (g : G → ℝ) (k : ℕ) :
    ∑ t : Fin k → G, (∑ u : G, g u * ∏ i : Fin k, g (u + t i)) ^ 2 =
      ∑ s : G, (ucorr g s) ^ (k + 1) := by
  classical
  have hsq :
      ∑ t : Fin k → G, (∑ u : G, g u * ∏ i : Fin k, g (u + t i)) ^ 2 =
        ∑ u₁ : G, ∑ u₂ : G,
          (g u₁ * g u₂) * ∑ t : Fin k → G, ∏ i : Fin k, (g (u₁ + t i) * g (u₂ + t i)) := by
    have h1 : ∀ t : Fin k → G,
        (∑ u : G, g u * ∏ i : Fin k, g (u + t i)) ^ 2 =
          ∑ u₁ : G, ∑ u₂ : G,
            (g u₁ * g u₂) * ∏ i : Fin k, (g (u₁ + t i) * g (u₂ + t i)) := by
      intro t
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hsq]
  -- Factor `∑ t, ∏ i, ...` back into `(∑ y, g (u₁ + y) * g (u₂ + y)) ^ k`
  have hpi : ∀ u₁ u₂ : G,
      (∑ t : Fin k → G, ∏ i : Fin k, (g (u₁ + t i) * g (u₂ + t i))) =
        (ucorr g (u₂ - u₁)) ^ k := by
    intro u₁ u₂
    rw [← sum_pow_eq_sum_pi (fun y : G ↦ g (u₁ + y) * g (u₂ + y)) k]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft u₁) _ _ fun y ↦ ?_
    change g (u₁ + y) * g (u₂ + y) = g (u₁ + y) * g ((u₁ + y) + (u₂ - u₁))
    have hy : u₂ + y = (u₁ + y) + (u₂ - u₁) := by abel
    rw [hy]
  simp_rw [hpi]
  -- Substitute `s = u₂ - u₁` in the inner sum and swap `u₁, s`
  have hsub :
      (∑ u₁ : G, ∑ u₂ : G, (g u₁ * g u₂) * (ucorr g (u₂ - u₁)) ^ k) =
        ∑ u₁ : G, ∑ s : G, (g u₁ * g (u₁ + s)) * (ucorr g s) ^ k := by
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subRight u₁) _ _ fun u₂ ↦ ?_
    have hu : u₁ + (u₂ - u₁) = u₂ := by abel
    simp only [Equiv.subRight_apply, hu]
  rw [hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← ucorr, pow_succ']

/-- Sign-flipped variant of `sum_sq_uconv_factor_eq_ucorr` for `v - t i`. -/
theorem sum_sq_uconv_sub_factor_eq_ucorr (h : G → ℝ) (k : ℕ) :
    ∑ t : Fin k → G, (∑ v : G, h v * ∏ i : Fin k, h (v - t i)) ^ 2 =
      ∑ s : G, (ucorr h s) ^ (k + 1) := by
  classical
  rw [← sum_sq_uconv_factor_eq_ucorr h k]
  refine Fintype.sum_equiv (Equiv.neg (Fin k → G)) _ _ fun t ↦ ?_
  have ht : ∀ v : G, ∀ i : Fin k, v - t i = v + (-t) i := fun v i ↦ sub_eq_add_neg v (t i)
  simp only [Equiv.neg_apply, ht]

/-- **Fourier-Free Physical-Space Convolution Cauchy–Schwarz Inequality** (for all `k : ℕ`,
covering both odd and even powers `k + 1 ≥ 1`):
$$\left(\sum_{z \in G} (g \star h)(z)^{k+1}\right)^2
  \le \left(\sum_{s \in G} \mathrm{corr}(g)(s)^{k+1}\right)
      \left(\sum_{s \in G} \mathrm{corr}(h)(s)^{k+1}\right).$$ -/
theorem conv_pow_sq_le_corr_pow_mul (g h : G → ℝ) (k : ℕ) :
    (∑ z : G, (uconv g h z) ^ (k + 1)) ^ 2 ≤
      (∑ s : G, (ucorr g s) ^ (k + 1)) * (∑ s : G, (ucorr h s) ^ (k + 1)) := by
  classical
  rw [sum_uconv_pow_eq g h k, ← sum_sq_uconv_factor_eq_ucorr g k,
    ← sum_sq_uconv_sub_factor_eq_ucorr h k]
  exact finset_cauchy_schwarz Finset.univ
    (fun t : Fin k → G ↦ ∑ u : G, g u * ∏ i : Fin k, g (u + t i))
    (fun t : Fin k → G ↦ ∑ v : G, h v * ∏ i : Fin k, h (v - t i))

/-- **Fourier-Free Spectral Positivity of Autocorrelation Moments**:
Specializing `conv_pow_sq_le_corr_pow_mul` to `h = δ₀` (the Dirac indicator at `0 : G`) proves with
zero Fourier analysis that every integer moment `k + 1 ≥ 1` (including **odd** moments!) of
`ucorr g` is bounded below by `(∑ z, g z ^ (k + 1)) ^ 2 ≥ 0`. -/
theorem sum_ucorr_pow_ge_sq_sum_pow (g : G → ℝ) (k : ℕ) :
    (∑ z : G, g z ^ (k + 1)) ^ 2 ≤ ∑ s : G, (ucorr g s) ^ (k + 1) := by
  classical
  let δ₀ : G → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hconv : ∀ z : G, uconv g δ₀ z = g z := by
    intro z
    unfold uconv δ₀
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hxz
      have hne : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
      simp [hne]
    · intro hz
      exfalso
      exact hz (Finset.mem_univ z)
  have hcorr : ∑ s : G, (ucorr δ₀ s) ^ (k + 1) = 1 := by
    rw [Finset.sum_eq_single (0 : G)]
    · have hc0 : ucorr δ₀ 0 = 1 := by
        unfold ucorr δ₀
        rw [Finset.sum_eq_single (0 : G)]
        · simp
        · intro x _ hx0; simp [hx0]
        · intro h0; exfalso; exact h0 (Finset.mem_univ 0)
      rw [hc0, one_pow]
    · intro s _ hs0
      have hcs : ucorr δ₀ s = 0 := by
        unfold ucorr δ₀
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx0 : x = 0
        · subst hx0; simp [hs0]
        · simp [hx0]
      rw [hcs, zero_pow (Nat.succ_ne_zero k)]
    · intro h0; exfalso; exact h0 (Finset.mem_univ 0)
  have hmain := conv_pow_sq_le_corr_pow_mul g δ₀ k
  simp_rw [hconv] at hmain
  rwa [hcorr, mul_one] at hmain

/-- Every positive integer moment `k + 1` (both even and odd) of `ucorr g` is non-negative. -/
theorem sum_ucorr_pow_nonneg (g : G → ℝ) (k : ℕ) :
    0 ≤ ∑ s : G, (ucorr g s) ^ (k + 1) :=
  le_trans (sq_nonneg _) (sum_ucorr_pow_ge_sq_sum_pow g k)

/-- **Fourier-Free Unbalancing Inequality** (Kelley–Meka Step 2):
For every `g : G → ℝ` and `m : ℕ`, the odd `(2 * m + 1)`-th moment of the positive part
`max (ucorr g s) 0` captures at least half of the full absolute `(2 * m + 1)`-th moment. -/
theorem sum_abs_ucorr_odd_pow_le_two_mul_pos (g : G → ℝ) (m : ℕ) :
    ∑ s : G, |ucorr g s| ^ (2 * m + 1) ≤
      2 * ∑ s : G, (max (ucorr g s) 0) ^ (2 * m + 1) := by
  have hpt : ∀ x : ℝ,
      2 * (max x 0) ^ (2 * m + 1) - |x| ^ (2 * m + 1) = x ^ (2 * m + 1) := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx.le, abs_of_neg hx, zero_pow (by positivity), mul_zero, zero_sub]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hodd.neg_pow]
      ring
  have hsum :
      2 * (∑ s : G, (max (ucorr g s) 0) ^ (2 * m + 1)) -
          ∑ s : G, |ucorr g s| ^ (2 * m + 1) =
        ∑ s : G, (ucorr g s) ^ (2 * m + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hpt (ucorr g s)
  have hnn := sum_ucorr_pow_nonneg g (2 * m)
  linarith

end ConvolutionCS

section HoleToIncrement

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Truncation-Free Measure-Free Hole-to-Increment Inequality**:
Let `μ ν Φ : G → ℝ` satisfy `0 ≤ μ`, `0 ≤ ν`, `∑ x, μ x = M`, `∑ t, ν t = 1`, and suppose no
translate `(μ ⋆ ν⁻)(y) = ∑ t, μ (y + t) * ν t` exceeds `C > 0` (`C = (1 + η) * M / |G|`), where
`M > 0`. Then for any target level `L : ℝ`, the `L²` deviation of `Φ` from `L` satisfies
$$(M \cdot L - \sum_{t \in G} \nu(t) \sum_{x \in G} \mu(x)\,\Phi(x - t))^2
  \le C^2 \cdot |G| \cdot \sum_{y \in G} (\Phi(y) - L)^2$$
whenever `M * L ≥ ∑ t, ν t * ∑ x, μ x * Φ (x - t)`. In particular, when `Φ = 0` on `supp(μ)` and
`Φ` is `ν`-almost-invariant, some translate `(μ ⋆ ν⁻)(y)` must exceed `C`. -/
theorem hole_to_increment_ineq (μ ν Φ : G → ℝ) (M C L : ℝ)
    (hμ_nn : ∀ x : G, 0 ≤ μ x) (hν_nn : ∀ t : G, 0 ≤ ν t)
    (hμ_sum : ∑ x : G, μ x = M) (hν_sum : ∑ t : G, ν t = 1)
    (hcap : ∀ y : G, ∑ t : G, μ (y + t) * ν t ≤ C) :
    (M * L - ∑ t : G, ν t * ∑ x : G, μ x * Φ (x - t)) ^ 2 ≤
      ((Fintype.card G : ℝ) * C ^ 2) * ∑ y : G, (Φ y - L) ^ 2 := by
  classical
  let W : G → ℝ := fun y ↦ ∑ t : G, μ (y + t) * ν t
  have hW_nn : ∀ y : G, 0 ≤ W y := fun y ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ_nn _) (hν_nn _)
  have hW_le : ∀ y : G, W y ≤ C := hcap
  have hC_nn : 0 ≤ C := le_trans (hW_nn 0) (hW_le 0)
  have hW_sum : ∑ y : G, W y = M := by
    dsimp [W]
    rw [Finset.sum_comm]
    have hshift : ∀ t : G, (∑ y : G, μ (y + t) * ν t) = M * ν t := by
      intro t
      rw [← Finset.sum_mul]
      congr 1
      rw [← hμ_sum]
      exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl
    simp_rw [hshift, ← Finset.mul_sum, hν_sum, mul_one]
  have hpairing :
      ∑ y : G, W y * (L - Φ y) =
        M * L - ∑ t : G, ν t * ∑ x : G, μ x * Φ (x - t) := by
    have hsplit : ∑ y : G, W y * (L - Φ y) =
        (∑ y : G, W y) * L - ∑ y : G, W y * Φ y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hW_sum]
    congr 1
    dsimp [W]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hre : (∑ y : G, μ (y + t) * ν t * Φ y) =
        ν t * ∑ x : G, μ x * Φ (x - t) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun y ↦ ?_
      change μ (y + t) * ν t * Φ y = ν t * (μ (y + t) * Φ ((y + t) - t))
      rw [add_sub_cancel_right]
      ring
    exact hre
  rw [← hpairing]
  have hcs := finset_cauchy_schwarz Finset.univ W (fun y : G ↦ L - Φ y)
  have hW_sq : ∑ y : G, W y ^ 2 ≤ (Fintype.card G : ℝ) * C ^ 2 := by
    have hcard : (Fintype.card G : ℝ) * C ^ 2 = ∑ _ : G, C ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    nlinarith [hW_nn y, hW_le y, hC_nn]
  have hsub_sq : ∑ y : G, (L - Φ y) ^ 2 = ∑ y : G, (Φ y - L) ^ 2 :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsub_sq] at hcs
  refine le_trans hcs ?_
  exact mul_le_mul_of_nonneg_right hW_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end HoleToIncrement

section HigherCubeSifting

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized `d`-cube configuration product based at `y` with step tuple `h : Fin d → G`. -/
def cubeProd (d : ℕ) (f : G → ℝ) (y : G) (h : Fin d → G) : ℝ :=
  ∏ ω : Fin d → Bool, f (y + ∑ i : Fin d, if ω i then h i else 0)

/-- Unnormalized `d`-cube sum `P_d(f)(h) = ∑ y : G, cubeProd d f y h`. -/
def ucubeSum (d : ℕ) (f : G → ℝ) (h : Fin d → G) : ℝ :=
  ∑ y : G, cubeProd d f y h

/-- **Exact Higher-Cube Shifted-Intersection Identity**:
For every dimension `d : ℕ` and moment `K : ℕ`, the `(K + 1)`-th moment of `ucubeSum d f`
decomposes over shift tuples `t : Fin K → G` as the `1`-st moment (`Gowers U^d` energy) of the
shifted-product function `x ↦ f x * ∏ r : Fin K, f (x + t r)`. -/
theorem sum_ucubeSum_pow_eq (d : ℕ) (f : G → ℝ) (K : ℕ) :
    ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 1) =
      ∑ t : Fin K → G, ∑ h : Fin d → G,
        ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
  classical
  have hlhs :
      ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 1) =
        ∑ h : Fin d → G, ∑ t : Fin K → G,
          ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [pow_succ', ucubeSum, sum_pow_eq_sum_pi (fun y : G ↦ cubeProd d f y h) K]
    rw [Finset.sum_mul]
    have hshift :
        (∑ y : G, cubeProd d f y h * ∑ y' : Fin K → G, ∏ r : Fin K, cubeProd d f (y' r) h) =
          ∑ y : G, ∑ t : Fin K → G,
            cubeProd d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) y h := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv
        { toFun := fun (y' : Fin K → G) r ↦ y' r - y
          invFun := fun (t : Fin K → G) r ↦ y + t r
          left_inv := fun y' ↦ funext fun r ↦ add_sub_cancel y (y' r)
          right_inv := fun t ↦ funext fun r ↦ add_sub_cancel_left y (t r) } _ _ fun y' ↦ ?_
      dsimp [cubeProd]
      rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1
      abel
    rw [hshift, Finset.sum_comm]
    rfl
  rw [hlhs, Finset.sum_comm]

end HigherCubeSifting

end Erdos3

