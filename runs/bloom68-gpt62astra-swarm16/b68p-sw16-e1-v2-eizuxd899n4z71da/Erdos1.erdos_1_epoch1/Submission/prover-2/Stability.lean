import FormalConjecturesUtil

/-! Separation in the open unit cube persists under a small perturbation after a strict dilation. -/

open Filter Matrix
open scoped Topology

namespace CyclicPack

/-- A left inverse controls the coefficient 1-norm by any upper bound for the image sup norm. -/
private theorem coeff_bound {n d : ℕ}
    (T : Matrix (Fin n) (Fin d) ℚ) (L : Matrix (Fin d) (Fin n) ℚ) (hL : L * T = 1)
    (x : Fin d → ℚ) (b : ℚ) (hb : ∀ i, |(T *ᵥ x) i| ≤ b) :
    ∑ j, |x j| ≤ (∑ j, ∑ i, |L j i|) * b := by
  have hx : L *ᵥ (T *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    |x j| = |∑ i, L j i * (T *ᵥ x) i| := congrArg abs (congrFun hx j).symm
    _ ≤ ∑ i, |L j i * (T *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |L j i| * b := by
      apply Finset.sum_le_sum; intro i _
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i, |L j i|) * b := (Finset.sum_mul ..).symm

/-- Strict dilation leaves room for all small perturbations simultaneously, even on large
integer coefficient vectors. Pointwise convergence suffices as the matrices are finite. -/
theorem eventually_separated {n d : ℕ}
    (T : Matrix (Fin n) (Fin d) ℚ) (L : Matrix (Fin d) (Fin n) ℚ) (hL : L * T = 1)
    (hsep : ∀ z : Fin d → ℤ, (∀ i, |(T *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0)
    (a : ℚ) (ha : 1 < a) (P : ℕ → Matrix (Fin n) (Fin d) ℚ)
    (hP : ∀ i j, Tendsto (fun k => P k i j) atTop (𝓝 (a * T i j))) :
    ∀ᶠ k in atTop, ∀ z : Fin d → ℤ,
      (∀ i, |(P k *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0 := by
  classical
  let K : ℚ := 1 + ∑ j, ∑ i, |L j i|
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := (a - 1) / K
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) hK
  have hδK : δ * K = a - 1 := div_mul_cancel₀ _ hK.ne'
  have he : ∀ᶠ k in atTop, ∀ i j, |a * T i j - P k i j| < δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht : Tendsto (fun k => |a * T i j - P k i j|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (hP i j) :
        Tendsto _ _ (𝓝 (a * T i j - a * T i j))).abs
    exact ht.eventually_lt_const hδ
  filter_upwards [he] with k hk
  intro z hsmall
  by_contra hn
  let x : Fin d → ℚ := fun j => z j
  have hex : ∃ i, 1 ≤ |(T *ᵥ x) i| := by
    by_contra! h
    exact hn (hsep z h)
  obtain ⟨i₀, hi₀⟩ := hex
  letI : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => |(T *ᵥ x) j|
  let b := |(T *ᵥ x) i|
  have hb : 1 ≤ b := hi₀.trans (hi i₀)
  have hcoeff : ∑ j, |x j| ≤ K * b := by
    refine (coeff_bound T L hL x b hi).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _)
  have herr : |((a • T - P k) *ᵥ x) i| ≤ (a - 1) * b := by
    calc
      |((a • T - P k) *ᵥ x) i| ≤ ∑ j, |(a * T i j - P k i j) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, δ * |x j| := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hk i j).le (abs_nonneg _)
      _ = δ * (∑ j, |x j|) := (Finset.mul_sum ..).symm
      _ ≤ δ * (K * b) := mul_le_mul_of_nonneg_left hcoeff hδ.le
      _ = (a - 1) * b := by rw [← mul_assoc, hδK]
  rw [sub_mulVec, smul_mulVec] at herr
  change |a * (T *ᵥ x) i - (P k *ᵥ x) i| ≤ (a - 1) * b at herr
  have htri := abs_sub_le (a * (T *ᵥ x) i) ((P k *ᵥ x) i) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos (by linarith : 0 < a)] at htri
  change a * b ≤ _ at htri
  have hl : |(P k *ᵥ x) i| < 1 := hsmall i
  linarith

/-- Integer dyadic-scale version of `eventually_separated`. -/
theorem stableSeparation {n d : ℕ}
    (T : Matrix (Fin n) (Fin d) ℚ) (L : Matrix (Fin d) (Fin n) ℚ) (hL : L * T = 1)
    (hsep : ∀ z : Fin d → ℤ, (∀ i, |(T *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0)
    (a : ℚ) (ha : 1 < a) (P : ℕ → Matrix (Fin n) (Fin d) ℤ)
    (hP : ∀ i j, Tendsto (fun k => (P k i j : ℝ) / (2 : ℝ)^k) atTop
      (𝓝 ((a : ℝ) * (T i j : ℝ)))) :
    ∀ᶠ k in atTop, ∀ z : Fin d → ℤ,
      (∀ i, |(P k *ᵥ z) i| < (2 : ℤ)^k) → z = 0 := by
  let D (k : ℕ) : Matrix (Fin n) (Fin d) ℚ := fun i j => (P k i j : ℚ) / (2 : ℚ)^k
  have ht : ∀ i j, Tendsto (fun k => D k i j) atTop (𝓝 (a * T i j)) := by
    intro i j
    apply Rat.isEmbedding_coe_real.isInducing.tendsto_nhds_iff.mpr
    simpa [Function.comp_def, D] using hP i j
  filter_upwards [eventually_separated T L hL hsep a ha D ht] with k hk
  intro z hsmall
  apply hk z
  intro i
  have heq : (D k *ᵥ fun j => (z j : ℚ)) i = (((P k *ᵥ z) i : ℤ) : ℚ) / 2^k := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, D, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2^k)]
  apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 2^k)).mpr
  rw [one_mul]
  exact_mod_cast hsmall i

end CyclicPack
