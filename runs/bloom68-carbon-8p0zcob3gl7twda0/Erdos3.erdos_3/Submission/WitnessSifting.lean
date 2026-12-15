import Submission.DyadicReduction
import Submission.PhysicalSpaceCS

/-!
# Binary-Power Cofinality Reduction & Exact Higher-Cube Ratio Sifting

This module establishes two structural bridges for Erdős Problem #3:

1. **`erdos_3_of_two_pow_dyadic_summable`**: Reduces `Erdos3.erdos_3` (`∃ᶠ k in Filter.atTop, ...`)
   directly to dyadic summability along **powers of two** `k = 2 ^ s` (`s ≥ 2`), where $2^s$-term
   progressions correspond directly to corners of $s$-dimensional binary cubes $(y, 2y, \dots, 2^{s-1}y)$.
2. **`exists_sifted_tuple_of_moment_ratio`**: Formalizes the **Exact Higher-Cube Ratio Cancellation
   Theorem** for arbitrary dimension `d : ℕ` and moment `K : ℕ` on any finite additive abelian group
   `G`. Expanding both the `(K + 2)`-th and `(K + 1)`-th moments of `ucubeSum d f` over the common
   shift space `t : Fin K → G` extracts a shifted-product witness
   `f_t(x) = f(x) · ∏ r, f(x + t r)` with simultaneous guaranteed mass floor `θ < D(t)` and
   cube-correlation excess `R · D(t) < N(t)`.
-/

namespace Erdos3

section TwoPowCofinal

/-- Cofinality reduction: since `s ↦ 2 ^ s` is unbounded in `ℕ`, proving dyadic summability of
`Set.IsAPOfLengthFree.maxCard (2 ^ s) (2 ^ m) / 2 ^ m` for every `s ≥ 2` already settles
`Erdos3.erdos_3` without needing intermediate non-power-of-two lengths `k`. -/
theorem erdos_3_of_two_pow_dyadic_summable
    (h_two_pow : ∀ s : ℕ, 2 ≤ s →
      Summable fun m : ℕ ↦
        (Set.IsAPOfLengthFree.maxCard (2 ^ s) (2 ^ m) : ℝ) / (2 ^ m : ℝ)) :
    ∀ A : Set ℕ,
      (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  intro A hA
  rw [Filter.frequently_atTop]
  intro k₀
  let s : ℕ := max k₀ 2
  have hs2 : 2 ≤ s := le_max_right k₀ 2
  have hk₀_le : k₀ ≤ 2 ^ s :=
    (le_max_left k₀ 2).trans Nat.lt_two_pow_self.le
  refine ⟨2 ^ s, hk₀_le, ?_⟩
  by_contra hno
  have hfree : (A \ {0}).IsAPOfLengthFree (2 ^ s) := by
    intro t ht htap
    exfalso
    exact hno ⟨t, ht.trans Set.sdiff_subset, htap⟩
  exact hA (summable_one_div_of_isAPOfLengthFree (h_two_pow s hs2) hfree)

end TwoPowCofinal

section RatioSifting

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pointwise-in-`h` shifted-product expansion of `(ucubeSum d f h) ^ (K + 1)`. -/
theorem ucubeSum_pow_eq (d : ℕ) (f : G → ℝ) (K : ℕ) (h : Fin d → G) :
    (ucubeSum d f h) ^ (K + 1) =
      ∑ t : Fin K → G, ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
  classical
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

/-- Expansion of the `(K + 2)`-th moment of `ucubeSum d f` as a sum over `t : Fin K → G` of cube
inner products between `f` and the shifted-product function `x ↦ f x * ∏ r, f (x + t r)`. -/
theorem sum_ucubeSum_pow_succ_eq (d : ℕ) (f : G → ℝ) (K : ℕ) :
    ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 2) =
      ∑ t : Fin K → G, ∑ h : Fin d → G,
        ucubeSum d f h * ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
  classical
  have h1 : ∀ h : Fin d → G,
      (ucubeSum d f h) ^ (K + 2) =
        ∑ t : Fin K → G,
          ucubeSum d f h * ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
    intro h
    rw [show K + 2 = (K + 1) + 1 by omega, pow_succ', ucubeSum_pow_eq d f K h, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]

theorem ucubeSum_nonneg (d : ℕ) {f : G → ℝ} (hf : ∀ x : G, 0 ≤ f x) (h : Fin d → G) :
    0 ≤ ucubeSum d f h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf _

/-- **Exact Higher-Cube Ratio Cancellation Theorem**:
Suppose `0 ≤ f`, `ucubeSum d f h ≤ U` for all `h`, `0 ≤ U`, `0 ≤ θ`, `0 ≤ R`, and the `(K + 2)`-th
moment of `ucubeSum d f` exceeds `R` times the `(K + 1)`-th moment plus the tiny mass-floor budget
`|G|^K · U · θ`. Then there exists a shift tuple `t : Fin K → G` whose shifted-product function
`f_t(x) = f x * ∏ r, f (x + t r)` simultaneously satisfies:
1. **Mass / energy floor**: `θ < ∑ h, ucubeSum d f_t h`, and
2. **Cube-correlation excess**: `R * ∑ h, ucubeSum d f_t h < ∑ h, ucubeSum d f h * ucubeSum d f_t h`. -/
theorem exists_sifted_tuple_of_moment_ratio (d K : ℕ) (f : G → ℝ) (U θ R : ℝ)
    (hf : ∀ x : G, 0 ≤ f x) (hU_nn : 0 ≤ U) (hθ_nn : 0 ≤ θ) (hR_nn : 0 ≤ R)
    (hU : ∀ h : Fin d → G, ucubeSum d f h ≤ U)
    (hexcess :
      ((Fintype.card G : ℝ) ^ K * (U * θ)) + R * ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 1) <
        ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 2)) :
    ∃ t : Fin K → G,
      θ < (∑ h : Fin d → G, ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h) ∧
      R * (∑ h : Fin d → G, ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h) <
        ∑ h : Fin d → G,
          ucubeSum d f h * ucubeSum d (fun x : G ↦ f x * ∏ r : Fin K, f (x + t r)) h := by
  classical
  let ft : (Fin K → G) → G → ℝ := fun t x ↦ f x * ∏ r : Fin K, f (x + t r)
  let D : (Fin K → G) → ℝ := fun t ↦ ∑ h : Fin d → G, ucubeSum d (ft t) h
  let N : (Fin K → G) → ℝ := fun t ↦ ∑ h : Fin d → G, ucubeSum d f h * ucubeSum d (ft t) h
  by_contra hnone
  simp only [not_exists, not_and, not_lt] at hnone
  have hft_nn : ∀ t : Fin K → G, ∀ x : G, 0 ≤ ft t x := fun t x ↦
    mul_nonneg (hf x) (Finset.prod_nonneg fun r _ ↦ hf _)
  have hD_nn : ∀ t : Fin K → G, 0 ≤ D t := fun t ↦
    Finset.sum_nonneg fun h _ ↦ ucubeSum_nonneg d (hft_nn t) h
  have hN_le_UD : ∀ t : Fin K → G, N t ≤ U * D t := by
    intro t
    dsimp [N, D]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hU h) (ucubeSum_nonneg d (hft_nn t) h)
  have hbound : ∀ t : Fin K → G, N t ≤ U * θ + R * D t := by
    intro t
    by_cases ht : θ < D t
    · have hNR := hnone t ht
      have hUθ : 0 ≤ U * θ := mul_nonneg hU_nn hθ_nn
      linarith
    · have ht' : D t ≤ θ := not_lt.mp ht
      have h1 : U * D t ≤ U * θ := mul_le_mul_of_nonneg_left ht' hU_nn
      have h2 : 0 ≤ R * D t := mul_nonneg hR_nn (hD_nn t)
      have h3 := hN_le_UD t
      linarith
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → G))) fun t _ ↦ hbound t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := R)] at hsum_le
  have hconst : ∑ _ : Fin K → G, U * θ = (Fintype.card G : ℝ) ^ K * (U * θ) := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
  have hN_sum : ∑ t : Fin K → G, N t = ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 2) :=
    (sum_ucubeSum_pow_succ_eq d f K).symm
  have hD_sum : ∑ t : Fin K → G, D t = ∑ h : Fin d → G, (ucubeSum d f h) ^ (K + 1) :=
    (sum_ucubeSum_pow_eq d f K).symm
  rw [hconst, hN_sum, hD_sum] at hsum_le
  linarith

end RatioSifting

end Erdos3
