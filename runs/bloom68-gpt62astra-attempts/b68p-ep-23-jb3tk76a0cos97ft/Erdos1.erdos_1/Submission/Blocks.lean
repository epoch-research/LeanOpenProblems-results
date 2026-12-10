import Submission.Framework

namespace HeightConstruction

open Matrix

/-- Pull back a small image across a simultaneous reindexing, keeping its total. -/
private theorem pullback_small_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℤ) (z : κ → ℤ) (hz : Small ((reindex e e A).mulVec z)) :
    Small (A.mulVec (z ∘ e)) ∧
      (∑ i, (reindex e e A).mulVec z i) = ∑ j, A.mulVec (z ∘ e) j := by
  have hvec : (reindex e e A).mulVec z = (A.mulVec (z ∘ e)) ∘ e.symm :=
    submatrix_mulVec_equiv A z e.symm e.symm
  rw [hvec] at hz ⊢
  refine ⟨fun i => ?_, e.symm.sum_comp _⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hz (e i)

/-- Transport the protected-height selection property from any finite index type to `Fin n`. -/
theorem protected_reindex {ι : Type*} [Fintype ι] {n d : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι ℤ)
    (hA : ∀ z, Small (A.mulVec z) → z = 0 ∨ |∑ i, A.mulVec z i| = (d : ℤ)) :
    Protected d (reindex e e A) := by
  intro z hz
  obtain ⟨hz', hsum⟩ := pullback_small_sum e A z hz
  rw [hsum]
  exact (hA _ hz').imp (fun h => e.surjective.injective_comp_right h) id

private theorem homMin_reindex {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι ℤ)
    (hA : ∀ z, Small (A.mulVec z) → |∑ i, A.mulVec z i| ≤ 1 → z = 0) :
    HomMin (reindex e e A) := by
  intro z hz ht
  obtain ⟨hz', hsum⟩ := pullback_small_sum e A z hz
  rw [hsum] at ht
  exact e.surjective.injective_comp_right (hA _ hz' ht)

private def joinBlocks {m n : ℕ} (A : IMat m) (B : IMat n) : IMat (m + n) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

private theorem det_joinBlocks {m n : ℕ} (A : IMat m) (B : IMat n) :
    (joinBlocks A B).det = A.det * B.det := by
  rw [joinBlocks, det_reindex_self, det_fromBlocks_zero₂₁]

private theorem abs_sum_le_rows {m : ℕ} {x : Fin m → ℤ} (hx : Small x) :
    |∑ i, x i| ≤ (m : ℤ) := calc
  |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs x _
  _ ≤ ∑ _i : Fin m, (1 : ℤ) := Finset.sum_le_sum fun i _ => hx i
  _ = m := by simp

/-- A new protected height of `m + 2` is too large to be canceled to within one
by the `m` old rows. -/
private theorem homMin_joinBlocks {m n : ℕ} {A : IMat m} {B : IMat n}
    (hA : HomMin A) (hB : Protected (m + 2) B) : HomMin (joinBlocks A B) := by
  apply homMin_reindex
  intro z hz ht
  let x : Fin m → ℤ := z ∘ Sum.inl
  let y : Fin n → ℤ := z ∘ Sum.inr
  have hvec : (fromBlocks A 0 0 B).mulVec z = Sum.elim (A.mulVec x) (B.mulVec y) := by
    simp [fromBlocks_mulVec, x, y]
  rw [hvec] at hz ht
  rw [Fintype.sum_sum_type] at ht
  change |(∑ i, A.mulVec x i) + ∑ j, B.mulVec y j| ≤ 1 at ht
  have hx : Small (A.mulVec x) := fun i => hz (Sum.inl i)
  have hy : Small (B.mulVec y) := fun j => hz (Sum.inr j)
  rcases hB y hy with hy₀ | hheight
  · have hx₀ := hA x hx (by simpa [hy₀] using ht)
    funext i
    cases i with
    | inl i => exact congrFun hx₀ i
    | inr j => exact congrFun hy₀ j
  · have hbound := (abs_sub _ _).trans (add_le_add ht (abs_sum_le_rows hx))
    rw [add_sub_cancel_left, hheight] at hbound
    omega

/-- After `k` extensions the determinant relative to `2^m` is at most `(3/4)^k`. -/
private theorem exists_geometric_bound (h : HeightBlocks) (k : ℕ) :
    ∃ (m : ℕ) (A : IMat m), A.det ≠ 0 ∧ HomMin A ∧
      (A.det.natAbs : ℝ) ≤ (3 / 4 : ℝ) ^ k * 2 ^ m := by
  induction k with
  | zero =>
    refine ⟨0, 1, by simp, ?_, by simp⟩
    intro z _ _
    exact Subsingleton.elim z 0
  | succ k ih =>
    obtain ⟨m, A, hAd, hAm, hAb⟩ := ih
    obtain ⟨n, B, hBd, hBp, hBb⟩ := h (m + 2) (by omega)
    refine ⟨m + n, joinBlocks A B, ?_, homMin_joinBlocks hAm hBp, ?_⟩
    · rw [det_joinBlocks]
      exact mul_ne_zero hAd hBd
    · rw [det_joinBlocks, Int.natAbs_mul, Nat.cast_mul]
      calc
        _ ≤ ((3 / 4 : ℝ) ^ k * 2 ^ m) * ((3 / 4 : ℝ) * 2 ^ n) :=
          mul_le_mul hAb hBb (by positivity) (by positivity)
        _ = _ := by rw [pow_succ, pow_add]; ac_rfl

/-- Protected blocks of uniformly reduced determinant yield arbitrarily small
relative determinants under the homogeneous minimum constraint. -/
theorem tiny_of_blocks (h : HeightBlocks) : TinyMatrices := by
  intro c hc
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 / 4 : ℝ) by norm_num)
    (by norm_num)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hc).exists
  obtain ⟨m, A, hAd, hAm, hAb⟩ := exists_geometric_bound h k
  exact ⟨m, A, hAd, hAm, hAb.trans_lt (mul_lt_mul_of_pos_right hk (by positivity))⟩

end HeightConstruction
