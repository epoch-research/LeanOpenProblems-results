import Submission.GPY.HyperbolaIdentity
import Submission.GPY.MaximalBilinearSieve
import Submission.GPY.CharacterConvolution

/-!
# Dyadic decomposition of a convolution character sum

Every positive integer lies in exactly one dyadic interval `[2^j,2^(j+1))`.
For endpoints `y ≤ T`, a convolution character sum is exactly a sum of
rectangular bilinear sums over these intervals, each with the genuine
product cutoff `mn ≤ y` and second interval length `T / 2^j`.  This finite
identity connects the Vaughan pieces directly to the verified maximal
bilinear large sieve.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.DyadicConvolution

open GPY.HyperbolaIdentity GPY.MaximalBilinearSieve GPY.CharacterConvolution

/-- The dyadic interval indexed by `j`. -/
def dyadicBlock (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))

/-- The binary logarithm identifies the unique dyadic interval containing a
positive natural number. -/
theorem log_two_eq_iff_mem_block (j m : ℕ) (hm : 0 < m) :
    Nat.log 2 m = j ↔ m ∈ dyadicBlock j := by
  simpa [dyadicBlock, Finset.mem_Ico] using
    (Nat.log_eq_iff (b := 2) (m := j) (n := m) (Or.inr ⟨by norm_num, hm.ne'⟩))

/-- An initial sum splits exactly into dyadic blocks. -/
theorem sum_Icc_dyadic {M : Type*} [AddCommMonoid M] (T : ℕ) (F : ℕ → M) :
    (∑ m ∈ Finset.Icc 1 T, F m) =
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), ∑ i : Fin (2 ^ j),
        if 2 ^ j + i.val ≤ T then F (2 ^ j + i.val) else 0 := by
  classical
  let S := Finset.Icc 1 T
  let J := Finset.Icc 0 (Nat.log 2 T)
  have hmaps : ∀ m ∈ S, Nat.log 2 m ∈ J := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (Finset.mem_Icc.mp hm).2⟩
  have hsplit := Finset.sum_fiberwise_of_maps_to hmaps F
  symm
  calc
    _ = ∑ j ∈ J, ∑ m ∈ S.filter (fun m => Nat.log 2 m = j), F m := by
      apply Finset.sum_congr rfl
      intro j hj
      have hset : S.filter (fun m => Nat.log 2 m = j) =
          (dyadicBlock j).filter (fun m => m ≤ T) := by
        ext m
        simp only [Finset.mem_filter, S, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hmpos, hmT⟩, hlog⟩
          exact ⟨(log_two_eq_iff_mem_block j m hmpos).mp hlog, hmT⟩
        · rintro ⟨hblock, hmT⟩
          have hmpos : 0 < m := by
            have hle := (Finset.mem_Ico.mp hblock).1
            exact lt_of_lt_of_le (Nat.two_pow_pos j) hle
          exact ⟨⟨hmpos, hmT⟩, (log_two_eq_iff_mem_block j m hmpos).mpr hblock⟩
      rw [hset, Finset.sum_filter]
      unfold dyadicBlock
      rw [Finset.sum_Ico_eq_sum_range]
      have hp : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [hp]
      exact Fin.sum_univ_eq_sum_range
        (fun k => if 2 ^ j + k ≤ T then F (2 ^ j + k) else 0) (2 ^ j)
    _ = _ := hsplit

/-- A product cutoff permits both factors to be enlarged from `y` to `T`. -/
theorem product_cutoff_enlarge {M : Type*} [AddCommMonoid M]
    (y T : ℕ) (hy : y ≤ T) (F : ℕ → ℕ → M) :
    (∑ d ∈ Finset.Icc 1 y, ∑ e ∈ Finset.Icc 1 y,
      if d * e ≤ y then F d e else 0) =
      ∑ d ∈ Finset.Icc 1 T, ∑ e ∈ Finset.Icc 1 T,
        if d * e ≤ y then F d e else 0 := by
  classical
  have hsub : Finset.Icc 1 y ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc_right hy
  have hinner (d : ℕ) (hd : d ∈ Finset.Icc 1 y) :
      (∑ e ∈ Finset.Icc 1 y, if d * e ≤ y then F d e else 0) =
        ∑ e ∈ Finset.Icc 1 T, if d * e ≤ y then F d e else 0 := by
    apply Finset.sum_subset hsub
    intro e he hnot
    have he' := Finset.mem_Icc.mp he
    have hdy := (Finset.mem_Icc.mp hd).1
    have hgt : y < e := by
      by_contra h
      exact hnot (Finset.mem_Icc.mpr ⟨he'.1, Nat.le_of_not_gt h⟩)
    have hnotprod : ¬d * e ≤ y := by
      intro hprod
      have hel : e ≤ d * e := Nat.le_mul_of_pos_left e hdy
      omega
    simp [hnotprod]
  calc
    _ = ∑ d ∈ Finset.Icc 1 y, ∑ e ∈ Finset.Icc 1 T,
        if d * e ≤ y then F d e else 0 := Finset.sum_congr rfl hinner
    _ = _ := by
      apply Finset.sum_subset hsub
      intro d hd hnot
      have hd' := Finset.mem_Icc.mp hd
      have hgt : y < d := by
        by_contra h
        exact hnot (Finset.mem_Icc.mpr ⟨hd'.1, Nat.le_of_not_gt h⟩)
      apply Finset.sum_eq_zero
      intro e he
      have hepos := (Finset.mem_Icc.mp he).1
      have hnotprod : ¬d * e ≤ y := by
        intro hprod
        have hdl : d ≤ d * e := Nat.le_mul_of_pos_right d hepos
        omega
      simp [hnotprod]

/-- On a block beginning at `M`, the second variable may be restricted to
`T/M`, including when the block itself extends beyond `T`. -/
theorem product_cutoff_block_inner {A : Type*} [AddCommMonoid A]
    (M m T y : ℕ) (hM : 0 < M) (hMm : M ≤ m) (hy : y ≤ T) (F : ℕ → A) :
    (if m ≤ T then ∑ n ∈ Finset.Icc 1 T, if m * n ≤ y then F n else 0 else 0) =
      ∑ n ∈ Finset.Icc 1 (T / M), if m * n ≤ y then F n else 0 := by
  classical
  have hsub : Finset.Icc 1 (T / M) ⊆ Finset.Icc 1 T :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self T M)
  have hextend : (∑ n ∈ Finset.Icc 1 (T / M), if m * n ≤ y then F n else 0) =
      ∑ n ∈ Finset.Icc 1 T, if m * n ≤ y then F n else 0 := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hn' := Finset.mem_Icc.mp hn
    have hgt : T / M < n := by
      by_contra h
      exact hnot (Finset.mem_Icc.mpr ⟨hn'.1, Nat.le_of_not_gt h⟩)
    have hnotprod : ¬m * n ≤ y := by
      intro hprod
      have hMn : M * n ≤ T := (Nat.mul_le_mul_right n hMm).trans (hprod.trans hy)
      have hnM : n ≤ T / M := (Nat.le_div_iff_mul_le hM).2 (by simpa [mul_comm] using hMn)
      omega
    simp [hnotprod]
  by_cases hmT : m ≤ T
  · simp only [if_pos hmT]
    exact hextend.symm
  · rw [if_neg hmT]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    have hnpos := (Finset.mem_Icc.mp hn).1
    have hnotprod : ¬m * n ≤ y := by
      intro hprod
      have hmle := Nat.le_mul_of_pos_right m hnpos
      omega
    simp [hnotprod]

/-- The actual dyadic product-cutoff sum to which the maximal large sieve
applies. -/
noncomputable def dyadicCharacterSum (q T j y : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  productCutoffSum q (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1 y
    (fun i => (f (2 ^ j + i.val) : ℂ))
    (fun n => (g (1 + n.val) : ℂ)) χ

/-- Exact dyadic decomposition of a convolution character prefix. -/
theorem convolution_characterSum_dyadic (q T y : ℕ) (hy : y ≤ T)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    characterSum q y (f * g) χ =
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicCharacterSum q T j y f g χ := by
  classical
  let F : ℕ → ℕ → ℂ := fun d e => χ ((d * e : ℕ) : ZMod q) * (f d : ℂ) * (g e : ℂ)
  have hconv : characterSum q y (f * g) χ =
      ∑ d ∈ Finset.Icc 1 T, ∑ e ∈ Finset.Icc 1 T,
        if d * e ≤ y then F d e else 0 := by
    unfold characterSum
    rw [convolution_character_sum]
    exact product_cutoff_enlarge y T hy F
  rw [hconv, sum_Icc_dyadic]
  apply Finset.sum_congr rfl
  intro j hj
  let M := 2 ^ j
  have hM : 0 < M := Nat.two_pow_pos j
  unfold dyadicCharacterSum productCutoffSum
  apply Finset.sum_congr rfl
  intro i hi
  have hMi : M ≤ M + i.val := Nat.le_add_right _ _
  rw [product_cutoff_block_inner M (M + i.val) T y hM hMi hy (F (M + i.val))]
  rw [sum_Icc_one_eq_range, ← Fin.sum_univ_eq_sum_range]

#print axioms log_two_eq_iff_mem_block
#print axioms sum_Icc_dyadic
#print axioms product_cutoff_enlarge
#print axioms product_cutoff_block_inner
#print axioms convolution_characterSum_dyadic

end GPY.DyadicConvolution
