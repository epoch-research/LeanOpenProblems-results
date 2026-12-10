import Submission.LatticeDefs

/-! # Amplification by direct sums of high-gap blocks -/

namespace HaarCube

open Matrix

/-- Package a block on any finite index type as a block on `Fin n`, preserving
both its normalized determinant bound and its height gap. -/
theorem fin_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (d : ℕ) {c : ℝ} (hdet : M.det ≠ 0)
    (hbound : (M.det.natAbs : ℝ) ≤ c * 2 ^ Fintype.card ι)
    (hgap : ∀ v : ι → ℤ, (∀ i, |(M *ᵥ v) i| ≤ 1) → M *ᵥ v ≠ 0 →
      (d : ℤ) ≤ |∑ i, (M *ᵥ v) i|) :
    ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ), N.det ≠ 0 ∧
      (N.det.natAbs : ℝ) ≤ c * 2 ^ n ∧
      ∀ v : Fin n → ℤ, (∀ i, |(N *ᵥ v) i| ≤ 1) → N *ᵥ v ≠ 0 →
        (d : ℤ) ≤ |∑ i, (N *ᵥ v) i| := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, reindex e e M, ?_, ?_, ?_⟩
  · rwa [det_reindex_self]
  · rwa [det_reindex_self]
  · intro v
    have hm : reindex e e M *ᵥ v = (M *ᵥ (v ∘ e)) ∘ e.symm :=
      submatrix_mulVec_equiv M v e.symm e.symm
    rw [hm]
    intro hv hn
    change (d : ℤ) ≤ |∑ i, (M *ᵥ (v ∘ e)) (e.symm i)|
    rw [e.symm.sum_comp]
    apply hgap (v ∘ e)
    · intro i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hv (e i)
    · intro hz
      apply hn
      rw [hz]
      rfl

private abbrev HeightGap {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (d : ℕ) : Prop :=
  ∀ v : ι → ℤ, (∀ i, |(M *ᵥ v) i| ≤ 1) → M *ᵥ v ≠ 0 → (d : ℤ) ≤ |∑ i, (M *ᵥ v) i|

/-- A nonzero image in the new block has height at least `n + 2` in absolute
value, whereas the entire old block can cancel at most `n`. -/
private theorem gap_fromBlocks {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hA : HeightGap A 2) (hB : HeightGap B (n + 2)) :
    HeightGap (fromBlocks A 0 0 B) 2 := by
  intro v
  let x := A *ᵥ (v ∘ Sum.inl)
  let y := B *ᵥ (v ∘ Sum.inr)
  have hxy : fromBlocks A 0 0 B *ᵥ v = Sum.elim x y := by
    simp [x, y, fromBlocks_mulVec]
  rw [hxy]
  intro hv hn
  have hx (i) : |x i| ≤ 1 := hv (.inl i)
  have hy (j) : |y j| ≤ 1 := hv (.inr j)
  rw [Fintype.sum_sum_type]
  change (2 : ℤ) ≤ |(∑ i, x i) + ∑ j, y j|
  by_cases hz : y = 0
  · have hxn : x ≠ 0 := by
      intro hzero
      apply hn
      funext i
      cases i <;> simp [hz, hzero]
    simpa only [hz, Pi.zero_apply, Finset.sum_const_zero, add_zero, Nat.cast_ofNat, x] using
      hA _ hx hxn
  · have hbig : (n : ℤ) + 2 ≤ |∑ j, y j| := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hB _ hy hz
    have hsmall : |∑ i, x i| ≤ (n : ℤ) := calc
      _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ => hx i
      _ = _ := by simp
    calc
      (2 : ℤ) ≤ |∑ j, y j| - |∑ i, x i| := by linarith only [hsmall, hbig]
      _ ≤ |(∑ j, y j) + ∑ i, x i| := abs_sub_abs_le_abs_add _ _
      _ = _ := by rw [add_comm]

private theorem det_bound_fromBlocks {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} {a b : ℝ}
    (hA : (A.det.natAbs : ℝ) ≤ a * 2 ^ n) (hB : (B.det.natAbs : ℝ) ≤ b * 2 ^ m) :
    ((fromBlocks A 0 0 B).det.natAbs : ℝ) ≤ (a * b) * 2 ^ Fintype.card (Fin n ⊕ Fin m) := by
  simp only [det_fromBlocks_zero₂₁, Int.natAbs_mul, Nat.cast_mul, Fintype.card_sum,
    Fintype.card_fin, pow_add]
  calc
    _ ≤ (a * 2 ^ n) * (b * 2 ^ m) :=
      mul_le_mul hA hB (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hA)
    _ = _ := by ac_rfl

/-- Blocks with a uniform determinant saving and arbitrarily large height gaps
give slab-free products with arbitrarily small normalized determinant. -/
theorem amplify_blocks
    (hblocks : ∀ d : ℕ, ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), M.det ≠ 0 ∧
      ((M.det.natAbs : ℕ) : ℝ) ≤ (47/48 : ℝ) * 2 ^ n ∧
      ∀ v : Fin n → ℤ, (∀ i, |(M *ᵥ v) i| ≤ 1) → M *ᵥ v ≠ 0 →
        (d : ℤ) ≤ |∑ i, (M *ᵥ v) i|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), M.det ≠ 0 ∧
      ((M.det.natAbs : ℕ) : ℝ) ≤ ε * 2 ^ n ∧ SlabFree M := by
  have products (k : ℕ) : ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), M.det ≠ 0 ∧
      (M.det.natAbs : ℝ) ≤ (47/48 : ℝ) ^ k * 2 ^ n ∧ HeightGap M 2 := by
    induction k with
    | zero =>
      refine ⟨0, 1, by simp, by simp, ?_⟩
      intro v _ hn
      exact (hn (funext fun i => Fin.elim0 i)).elim
    | succ k ih =>
      obtain ⟨n, A, hAd, hAb, hAg⟩ := ih
      obtain ⟨m, B, hBd, hBb, hBg⟩ := hblocks (n + 2)
      refine fin_block (fromBlocks A 0 0 B) 2 ?_ ?_ (gap_fromBlocks hAg hBg)
      · rw [det_fromBlocks_zero₂₁]
        exact mul_ne_zero hAd hBd
      · rw [pow_succ]
        exact det_bound_fromBlocks hAb hBb
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (47/48 : ℝ) < 1 by norm_num)
  obtain ⟨n, M, hd, hb, hg⟩ := products k
  refine ⟨n, M, hd, hb.trans (mul_le_mul_of_nonneg_right hk.le (by positivity)), ?_⟩
  intro v hv hs
  by_contra hn
  have htwo : (2 : ℤ) ≤ |∑ i, (M *ᵥ v) i| := hg v hv hn
  omega

end HaarCube
