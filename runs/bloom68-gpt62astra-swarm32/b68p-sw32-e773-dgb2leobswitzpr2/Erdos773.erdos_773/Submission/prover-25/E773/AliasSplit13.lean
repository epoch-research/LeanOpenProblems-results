import Submission.E773.AliasNotation13

/-! # Splitting alias pairs by the order of their difference

Each branch packet is a translate of the full `m`-torsion grid. After one entry is
fixed, the difference to the second entry runs over that grid exactly once.
-/

namespace E773.Alias13
noncomputable section
open Finset

private theorem gridPt_branch {P m : ℕ} (hP : 0 < P) (b v : ℕ) :
    gridPt (P * m) (b + P * v) = gridPt (P * m) b + gridPt m v := by
  simp only [gridPt, Nat.cast_add, Nat.cast_mul, ← AddCircle.coe_add, add_div,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hP.ne' : (P : ℝ) ≠ 0)]

private theorem gridPt_injOn {m : ℕ} (hm : 0 < m) : Set.InjOn (gridPt m) (range m) := by
  let t : T := (((1 : ℝ) / m : ℝ) : T)
  have ht : addOrderOf t = m := AddCircle.addOrderOf_period_div hm
  have hg (u : ℕ) : gridPt m u = u • t := by
    simpa only [gridPt, t, mul_one] using AddCircle.natCast_div_mul_eq_nsmul (1 : ℝ) m 1 u
  intro i hi j hj hij
  rw [hg, hg] at hij
  apply nsmul_injOn_Iio_addOrderOf _ _ hij
  · simpa only [Set.mem_Iio, ht] using mem_range.mp hi
  · simpa only [Set.mem_Iio, ht] using mem_range.mp hj

/-- Reindex a fixed packet by differences from its `v`th branch. -/
private theorem sum_alias_differences {P m : ℕ} (hP : 0 < P) (hm : 0 < m)
    (b : ℕ) {v : ℕ} (hv : v ∈ range m) (f : T → ℝ) :
    (∑ u ∈ range m, f (gridPt (P * m) (b + P * u))) =
      ∑ w ∈ torsionGrid m, f (gridPt (P * m) (b + P * v) + w) := by
  classical
  let d (u : ℕ) := gridPt m u - gridPt m v
  have hd : Set.InjOn d (range m) := fun _ hi _ hj hij =>
    gridPt_injOn hm hi hj (sub_left_inj.mp hij)
  have hz {i : ℕ} (hi : i ∈ range m) : m • gridPt m i = 0 :=
    (mem_torsionGrid_iff hm).mp (mem_image_of_mem (gridPt m) hi)
  have hsub : (range m).image d ⊆ torsionGrid m := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    apply (mem_torsionGrid_iff hm).mpr
    simp only [d, nsmul_sub, hz hu, hz hv, sub_self]
  have heq : (range m).image d = torsionGrid m := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hd, card_range]
    exact card_torsionGrid_le m
  rw [← heq, sum_image hd]
  refine sum_congr rfl fun u _ => congrArg f ?_
  simp only [gridPt_branch hP, d]
  abel

/-- The rectangular packet indices partition the integer interval `[0, P*m)`. -/
private theorem sum_alias_indices (P m : ℕ) (F : ℕ → ℝ) :
    (∑ b ∈ range P, ∑ v ∈ range m, F (b + P * v)) = ∑ j ∈ range (P * m), F j := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    simp only [Nat.add_comm (P * m)]

/-- Every low-order difference lies on the grid of its own positive order. -/
private theorem card_small_orders {m : ℕ} (hm : 0 < m) (Q : ℕ) :
    ((torsionGrid m).filter (fun w => addOrderOf w ≤ Q)).card ≤ (Q + 1) ^ 2 := by
  classical
  have hsub : (torsionGrid m).filter (fun w => addOrderOf w ≤ Q) ⊆
      (range (Q + 1)).biUnion torsionGrid := by
    intro w hw
    obtain ⟨hw, hq⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨addOrderOf w, mem_range.mpr (Nat.lt_succ_of_le hq),
      (mem_torsionGrid_iff (addOrderOf_of_mem_torsionGrid hm hw).1).mpr (addOrderOf_nsmul_eq_zero w)⟩
  apply (card_le_card hsub).trans
  simpa only [card_range, sq] using card_biUnion_le_card_mul (range (Q + 1)) torsionGrid (Q + 1)
    (fun q hq => (card_torsionGrid_le q).trans (mem_range.mp hq).le)

/-- The low-amplitude packet energy squared is bounded by its low-order near-diagonal
contribution plus the untruncated pair correlations at all high-order differences. -/
theorem alias_low_high {P m : ℕ} (hP : 0 < P) (hm : 0 < m) (A : T → ℝ)
    (hA : ∀ x, 0 ≤ A x) {τ : ℝ} (hτ : 0 ≤ τ) (Q : ℕ) :
    (∑ b ∈ range P, (lowSq P m A τ b) ^ 2) ≤
      (Q + 1 : ℝ) ^ 2 * τ ^ 2 * (∑ j ∈ range (P * m), A (gridPt (P * m) j) ^ 2) +
      ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·), ∑ j ∈ range (P * m),
        A (gridPt (P * m) j) ^ 2 * A (gridPt (P * m) j + w) ^ 2 := by
  classical
  let cut (x : T) := if A x < τ then A x ^ 2 else 0
  let C := (Q + 1 : ℝ) ^ 2 * τ ^ 2
  let H := (torsionGrid m).filter (Q < addOrderOf ·)
  have hcut0 (x : T) : 0 ≤ cut x := by
    dsimp only [cut]
    split_ifs <;> positivity
  have hcutA (x : T) : cut x ≤ A x ^ 2 := by
    dsimp only [cut]
    split_ifs <;> simp [sq_nonneg]
  have hcutτ (x : T) : cut x ≤ τ ^ 2 := by
    dsimp only [cut]
    split_ifs with h
    · exact (sq_le_sq₀ (hA x) hτ).mpr h.le
    · exact sq_nonneg τ
  have hrow (x : T) : (∑ w ∈ torsionGrid m, cut (x + w)) ≤
      C + ∑ w ∈ H, A (x + w) ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (torsionGrid m) (addOrderOf · ≤ Q) (fun w => cut (x + w))]
    simp only [not_le]
    apply add_le_add ?_ (sum_le_sum fun w _ => hcutA (x + w))
    let S := (torsionGrid m).filter (addOrderOf · ≤ Q)
    have hn : (S.card : ℝ) ≤ (Q + 1 : ℝ) ^ 2 := by exact_mod_cast card_small_orders hm Q
    calc
      ∑ w ∈ S, cut (x + w) ≤ S.card • τ ^ 2 := sum_le_card_nsmul _ _ _ fun w _ => hcutτ (x + w)
      _ ≤ C := by simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hn (sq_nonneg τ)
  let F (j : ℕ) := C * A (gridPt (P * m) j) ^ 2 +
    ∑ w ∈ H, A (gridPt (P * m) j) ^ 2 * A (gridPt (P * m) j + w) ^ 2
  have hpacket (b : ℕ) : (lowSq P m A τ b) ^ 2 ≤ ∑ v ∈ range m, F (b + P * v) := by
    change (∑ v ∈ range m, cut (gridPt (P * m) (b + P * v))) ^ 2 ≤ _
    rw [sq, sum_mul]
    refine sum_le_sum fun v hv => ?_
    let x := gridPt (P * m) (b + P * v)
    rw [sum_alias_differences hP hm b hv cut]
    calc
      _ ≤ A x ^ 2 * (C + ∑ w ∈ H, A (x + w) ^ 2) :=
        mul_le_mul (hcutA x) (hrow x) (sum_nonneg fun w _ => hcut0 (x + w)) (sq_nonneg _)
      _ = _ := by rw [mul_add, mul_sum, mul_comm (A x ^ 2) C]
  calc
    _ ≤ ∑ b ∈ range P, ∑ v ∈ range m, F (b + P * v) := sum_le_sum fun b _ => hpacket b
    _ = ∑ j ∈ range (P * m), F j := sum_alias_indices P m F
    _ = _ := by
      dsimp only [F]
      rw [sum_add_distrib, ← mul_sum, sum_comm]

end
end E773.Alias13
