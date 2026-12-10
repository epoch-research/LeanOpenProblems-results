import FormalConjecturesUtil

/-! # A fixed perturbation of a dilating lattice matrix

For an injective rectangular matrix `T`, the action of any other fixed matrix
`E` is bounded relative to `T`. Thus a fixed buffer in the dilation factor
absorbs `E`, preserving the required lower bound on the lattice minimum.
-/

namespace Erdos1Construction
open Matrix

theorem exists_perturb_buffer {I J : Type*} [Fintype I] [Fintype J]
    (T E : Matrix I J ℚ) (hinj : Function.Injective T.mulVec)
    (hadm : ∀ z : J → ℤ, (∀ i, |T.mulVec (fun j => (z j : ℚ)) i| < 1) → z = 0) :
    ∃ K : ℕ, ∀ {q s : ℚ}, 0 < q → q + K ≤ s → ∀ z : J → ℤ,
      (∀ i, |(s • T + E).mulVec (fun j => (z j : ℚ)) i| < q) → z = 0 := by
  classical
  obtain ⟨L, hL⟩ := T.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let F : Matrix I I ℚ := LinearMap.toMatrix' (E.mulVecLin.comp L)
  let C := ∑ i, ∑ j, |F i j|
  obtain ⟨K : ℕ, hK⟩ := exists_nat_ge C
  refine ⟨K, ?_⟩
  intro q s hq hs z hz
  by_contra hne
  let x : J → ℚ := fun j ↦ (z j : ℚ)
  have hn : ¬ (∀ i, |(T *ᵥ x) i| < 1) := fun h ↦ hne (hadm z h)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i ↦ |(T *ᵥ x) i|) ⟨j, Finset.mem_univ _⟩
  have h1 : 1 ≤ |(T *ᵥ x) i| := (not_lt.mp hj).trans (hi j (Finset.mem_univ _))
  have hx : L (T *ᵥ x) = x := LinearMap.congr_fun hL x
  have hF : F *ᵥ (T *ᵥ x) = E *ᵥ x := by
    rw [show F = LinearMap.toMatrix' (E.mulVecLin.comp L) from rfl, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hx]
    rfl
  have hC : |(E *ᵥ x) i| ≤ C * |(T *ᵥ x) i| := by
    rw [← hF]
    calc
      _ ≤ ∑ j, |F i j * (T *ᵥ x) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |F i j| * |(T *ᵥ x) i| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi _ hj) (abs_nonneg _)
      _ = (∑ j, |F i j|) * |(T *ᵥ x) i| := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun k ↦ ∑ j, |F k j|) (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)) (abs_nonneg _)
  have hs' : 0 ≤ s := le_trans (add_nonneg hq.le (Nat.cast_nonneg K)) hs
  have hcoe := abs_sub_abs_le_abs_sub (s * (T *ᵥ x) i) (-(E *ᵥ x) i)
  rw [abs_mul, abs_of_nonneg hs', abs_neg, sub_neg_eq_add] at hcoe
  have hz' : |s * (T *ᵥ x) i + (E *ᵥ x) i| < q := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, x] using hz i
  have hkx := mul_le_mul_of_nonneg_right (show q + C ≤ s by linarith) (abs_nonneg ((T *ᵥ x) i))
  have hqx := le_mul_of_one_le_right hq.le h1
  linarith

end Erdos1Construction
