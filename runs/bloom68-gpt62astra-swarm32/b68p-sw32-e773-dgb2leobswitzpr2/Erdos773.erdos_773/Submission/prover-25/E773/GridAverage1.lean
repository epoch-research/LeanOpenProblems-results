import Submission.E773.GridTiling1
import Submission.E773.GridStrips1

/-!
# Finite comparison of a square sum with a Gaussian lattice sum

A horizontal tiling expresses the full sum as a sum of translated lattice rows.
The square supporting the weight controls *which lattice parameters can contribute*;
it need not contain the images of all parameters used in a row. Similarly, the
shift variation on a row is bounded by the ambient variation on the `3 * N` square
because all terms outside that square vanish.
-/

namespace E773.Grid1

theorem dn_nonneg (b : ℤ × ℤ) : 0 ≤ dn b := by
  unfold dn
  positivity

/-- Squared Euclidean norm under Gaussian multiplication. -/
theorem dn_gm (b w : ℤ × ℤ) : dn (gm b w) = dn b * dn w := by
  dsimp [dn, gm]
  ring

/-- The two output coordinates determine the input when the norm is nonzero. -/
theorem gm_injective {b : ℤ × ℤ} (hd : dn b ≠ 0) : Function.Injective (gm b) := by
  intro u v he
  have hx : b.1 * u.1 - b.2 * u.2 = b.1 * v.1 - b.2 * v.2 := congrArg Prod.fst he
  have hy : b.2 * u.1 + b.1 * u.2 = b.2 * v.1 + b.1 * v.2 := congrArg Prod.snd he
  apply Prod.ext <;> apply mul_left_cancel₀ hd <;> unfold dn
  · linear_combination b.1 * hx + b.2 * hy
  · linear_combination b.1 * hy - b.2 * hx

theorem iSquare_mono {C D : ℕ} (h : C ≤ D) : iSquare C ⊆ iSquare D := by
  intro z hz
  rw [mem_iSquare] at hz ⊢
  omega

/-- On the square of radius `C`, the squared norm is at most `2 C²`. -/
theorem dn_le_of_mem_iSquare {C : ℕ} {z : ℤ × ℤ} (hz : z ∈ iSquare C) :
    dn z ≤ 2 * (C : ℤ) ^ 2 := by
  obtain ⟨hx, hy⟩ := mem_iSquare.mp hz
  simpa only [dn, two_mul] using add_le_add (sq_le_sq' hx.1 hx.2) (sq_le_sq' hy.1 hy.2)

/-- Every representative shift fits in the prescribed width. -/
theorem abs_tilingShift_le {b : ℤ × ℤ} {q W : ℕ} (hc : (q : ℤ) * dn b ≤ (W : ℤ))
    (j : Fin (dn b).toNat) : |(q : ℤ) * (j.val : ℤ)| ≤ (W : ℤ) := by
  rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))]
  have hj := j.isLt
  exact (mul_le_mul_of_nonneg_left (by omega : (j.val : ℤ) ≤ dn b) (Int.natCast_nonneg q)).trans hc

/-- If a shift of size at most `N` hits the support box, its origin lies in the larger box. -/
theorem mem_three_iSquare_of_shift_mem {N : ℕ} {z : ℤ × ℤ} {t : ℤ} (ht : |t| ≤ (N : ℤ))
    (hz : (z.1 + t, z.2) ∈ iSquare (2 * N)) : z ∈ iSquare (3 * N) := by
  rw [mem_iSquare] at hz ⊢
  dsimp only at hz
  push_cast at hz ⊢
  rw [abs_le] at ht
  omega

/-- Pulling the `3 * N` square back by `gm b` puts each coordinate in `[-N,N]`:
`dn b * dn w ≤ 2 * (3 * N)²`, whereas `dn b ≥ 18`. -/
theorem mem_iSquare_of_gm_mem_three {N : ℕ} {b w : ℤ × ℤ} (hd : 18 ≤ dn b)
    (hg : gm b w ∈ iSquare (3 * N)) : w ∈ iSquare N := by
  have hg' := dn_le_of_mem_iSquare hg
  rw [dn_gm] at hg'
  push_cast at hg'
  have hmul := mul_le_mul_of_nonneg_right hd (dn_nonneg w)
  have hw : dn w ≤ (N : ℤ) ^ 2 := by nlinarith only [hmul, hg']
  rw [mem_iSquare]
  refine ⟨abs_le_of_sq_le_sq' ?_ (by positivity), abs_le_of_sq_le_sq' ?_ (by positivity)⟩
  · exact (le_add_of_nonneg_right (sq_nonneg w.2)).trans hw
  · exact (le_add_of_nonneg_left (sq_nonneg w.1)).trans hw

/-- Only parameters in `iSquare N` can tile a point of the support box. -/
theorem mem_iSquare_of_tilingMap_mem {N q : ℕ} {b w : ℤ × ℤ} {j : Fin (dn b).toNat}
    (hd : 18 ≤ dn b) (hc : (q : ℤ) * dn b ≤ (N : ℤ))
    (hz : tilingMap b q (j, w) ∈ iSquare (2 * N)) : w ∈ iSquare N :=
  mem_iSquare_of_gm_mem_three hd (mem_three_iSquare_of_shift_mem (abs_tilingShift_le hc j) hz)

/-- Exact finite tiling for any additive weight supported on `iSquare (2 * N)`.
The image of the product box covers the support box; any extra terms are zero. -/
theorem sum_iSquare_eq_sum_tilingMap {A : Type*} [AddCommMonoid A] {N q : ℕ} {b : ℤ × ℤ}
    (F : ℤ × ℤ → A) (hb : IsCoprime b.1 b.2) (hd : 32 ≤ dn b) (hq : IsCoprime (q : ℤ) (dn b))
    (hc : (q : ℤ) * dn b ≤ (N : ℤ)) (hsupp : ∀ z, F z ≠ 0 → z ∈ iSquare (2 * N)) :
    (∑ z ∈ iSquare (2 * N), F z) =
      ∑ j : Fin (dn b).toNat, ∑ w ∈ iSquare N, F (tilingMap b q (j, w)) := by
  let e := tilingEquiv b (q : ℤ) hb (by omega) hq
  let S := (Finset.univ : Finset (Fin (dn b).toNat)) ×ˢ iSquare N
  have hcover : iSquare (2 * N) ⊆ S.map e.toEmbedding := by
    intro z hz
    obtain ⟨⟨j, w⟩, rfl⟩ := e.surjective z
    exact Finset.mem_map.mpr ⟨(j, w), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, mem_iSquare_of_tilingMap_mem (by omega : 18 ≤ dn b) hc hz⟩, rfl⟩
  calc
    _ = ∑ z ∈ S.map e.toEmbedding, F z := by
      apply Finset.sum_subset hcover
      intro z _ hz
      by_contra h
      exact hz (hsupp z h)
    _ = ∑ p ∈ S, F (tilingMap b q p) := Finset.sum_map _ _ _
    _ = _ := Finset.sum_product _ _ (fun p ↦ F (tilingMap b q p))

/-- The variation sampled on any finite part of the lattice is bounded by the ambient
variation. The image of `S` itself need not lie in `iSquare (3 * N)`. -/
theorem sum_norm_sub_gm_shift_le {A : Type*} [SeminormedAddCommGroup A] {N : ℕ} {b : ℤ × ℤ}
    {t : ℤ} (F : ℤ × ℤ → A) (S : Finset (ℤ × ℤ)) (hd : dn b ≠ 0) (ht : |t| ≤ (N : ℤ))
    (hsupp : ∀ z, F z ≠ 0 → z ∈ iSquare (2 * N)) :
    (∑ w ∈ S, ‖F ((gm b w).1 + t, (gm b w).2) - F (gm b w)‖) ≤
      ∑ z ∈ iSquare (3 * N), ‖F (z.1 + t, z.2) - F z‖ := by
  let V (z : ℤ × ℤ) := ‖F (z.1 + t, z.2) - F z‖
  let i : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨gm b, gm_injective hd⟩
  have hzero (z : ℤ × ℤ) (hz : z ∉ iSquare (3 * N)) : V z = 0 := by
    have h₁ : F z = 0 := by
      by_contra h
      exact hz (iSquare_mono (by omega : 2 * N ≤ 3 * N) (hsupp z h))
    have h₂ : F (z.1 + t, z.2) = 0 := by
      by_contra h
      exact hz (mem_three_iSquare_of_shift_mem ht (hsupp _ h))
    simp [V, h₁, h₂]
  calc
    _ = ∑ z ∈ S.map i, V z := (Finset.sum_map S i V).symm
    _ ≤ ∑ z ∈ S.map i ∪ iSquare (3 * N), V z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ ↦ norm_nonneg _)
    _ = _ := Finset.sum_union_eq_right fun z _ hz ↦ hzero z hz

/-- Control the difference between one translated row sum and the base row sum. -/
theorem norm_sum_tilingMap_sub_sum_gm_le {A : Type*} [SeminormedAddCommGroup A] {N q : ℕ}
    {b : ℤ × ℤ} (F : ℤ × ℤ → A) (S : Finset (ℤ × ℤ)) (j : Fin (dn b).toNat)
    (hc : (q : ℤ) * dn b ≤ (N : ℤ)) (hsupp : ∀ z, F z ≠ 0 → z ∈ iSquare (2 * N)) :
    ‖(∑ w ∈ S, F (tilingMap b q (j, w))) - ∑ w ∈ S, F (gm b w)‖ ≤
      ∑ z ∈ iSquare (3 * N), ‖F (z.1 + (q : ℤ) * (j.val : ℤ), z.2) - F z‖ := by
  rw [← Finset.sum_sub_distrib]
  have hj := j.isLt
  exact (norm_sum_le _ _).trans (sum_norm_sub_gm_shift_le F S (by omega : dn b ≠ 0)
    (abs_tilingShift_le hc j) hsupp)

/-- A supported complex weight with ambient variation at most `E` on every representative
shift has total sum within `dn b * E` of the index times its base lattice sum. -/
theorem norm_sum_sub_dn_mul_sum_gm_le {N q : ℕ} {b : ℤ × ℤ} (F : ℤ × ℤ → ℂ) {E : ℝ}
    (hb : IsCoprime b.1 b.2) (hd : 32 ≤ dn b) (hq : IsCoprime (q : ℤ) (dn b))
    (hc : (q : ℤ) * dn b ≤ (N : ℤ))
    (hsupp : ∀ z, F z ≠ 0 → z ∈ iSquare (2 * N))
    (hshift : ∀ j : Fin (dn b).toNat,
      (∑ z ∈ iSquare (3 * N), ‖F (z.1 + (q : ℤ) * (j.val : ℤ), z.2) - F z‖) ≤ E) :
    ‖(∑ z ∈ iSquare (2 * N), F z) - (dn b : ℂ) * (∑ w ∈ iSquare N, F (gm b w))‖ ≤
      (dn b : ℝ) * E := by
  let row (j : Fin (dn b).toNat) := ∑ w ∈ iSquare N, F (tilingMap b q (j, w))
  let base := ∑ w ∈ iSquare N, F (gm b w)
  have hdn (R : Type) [AddGroupWithOne R] : ((dn b).toNat : R) = (dn b : R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (dn_nonneg b)]
  have hbase : (∑ _j : Fin (dn b).toNat, base) = (dn b : ℂ) * base := by
    simp [nsmul_eq_mul, hdn ℂ]
  calc
    _ = ‖∑ j : Fin (dn b).toNat, (row j - base)‖ := by
      rw [Finset.sum_sub_distrib, hbase, sum_iSquare_eq_sum_tilingMap F hb hd hq hc hsupp]
    _ ≤ ∑ _j : Fin (dn b).toNat, E := norm_sum_le_of_le _ fun j _ ↦
      (norm_sum_tilingMap_sub_sum_gm_le F (iSquare N) j hc hsupp).trans (hshift j)
    _ = _ := by simp [nsmul_eq_mul, hdn ℝ]

/-- The width formulation of the finite comparison; no separate positivity of `q` is needed. -/
theorem norm_sum_sub_dn_mul_sum_gm_le_of_width {N q W : ℕ} {b : ℤ × ℤ}
    (F : ℤ × ℤ → ℂ) {E : ℝ}
    (hb : IsCoprime b.1 b.2) (hd : 32 ≤ dn b) (hq : IsCoprime (q : ℤ) (dn b))
    (hW : q * (dn b).toNat ≤ W) (hWN : W ≤ N)
    (hsupp : ∀ z, F z ≠ 0 → z ∈ iSquare (2 * N))
    (hshift : ∀ j : Fin (dn b).toNat,
      (∑ z ∈ iSquare (3 * N), ‖F (z.1 + (q : ℤ) * (j.val : ℤ), z.2) - F z‖) ≤ E) :
    ‖(∑ z ∈ iSquare (2 * N), F z) - (dn b : ℂ) * (∑ w ∈ iSquare N, F (gm b w))‖ ≤
      (dn b : ℝ) * E := by
  refine norm_sum_sub_dn_mul_sum_gm_le F hb hd hq ?_ hsupp hshift
  have hc : (q : ℤ) * (dn b).toNat ≤ (N : ℤ) := by exact_mod_cast hW.trans hWN
  simpa only [Int.toNat_of_nonneg (dn_nonneg b)] using hc

end E773.Grid1
