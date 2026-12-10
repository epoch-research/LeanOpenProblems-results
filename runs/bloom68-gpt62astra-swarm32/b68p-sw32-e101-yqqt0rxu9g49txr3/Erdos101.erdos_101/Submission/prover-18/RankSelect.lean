import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! # Selecting a dense rank cell with few lines -/

namespace RankLoc

/-- From a dense collection of events, select one cell with many events and few
lines. No separate positivity assumption on `D` is needed. -/
theorem rankSelect_exists_cell {κ : Type*} (C : Finset κ) (w v : κ → ℕ) {M n D : ℕ}
    (hM : 1 ≤ M) (hMn : M ≤ n) (hw : ∀ i ∈ C, w i ≤ M ^ 2)
    (hC : M ^ 2 * C.card ≤ 9 * n ^ 2) (hv : M * (∑ i ∈ C, v i) ≤ 3 * n ^ 2)
    (hd : n ^ 2 ≤ D * (∑ i ∈ C, w i)) :
    ∃ i ∈ C, M ^ 2 ≤ 18 * D * w i ∧ v i ≤ 6 * D * M := by
  have hne : C.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    have hn : n ≠ 0 := (lt_of_lt_of_le hM hMn).ne'
    simp [hn] at hd
  -- The total cost (one fixed charge per cell, plus a charge for its lines)
  -- does not exceed the total scaled event count.
  have hsum : (∑ i ∈ C, (M ^ 2 + 3 * M * v i)) ≤ ∑ i ∈ C, 18 * D * w i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      ← Finset.mul_sum, Nat.mul_comm C.card, Nat.mul_assoc]
    omega
  obtain ⟨i, hi, h⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨i, hi, (Nat.le_add_right _ _).trans h, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 3 * M) _ (by omega)
  calc
    3 * M * v i ≤ 18 * D * w i := (Nat.le_add_left _ _).trans h
    _ ≤ 18 * D * M ^ 2 := Nat.mul_le_mul_left _ (hw i hi)
    _ = 3 * M * (6 * D * M) := by ring

/-- A shifted bin for a rank in `[0,n]` has at most `n / M + 2` possible
values. Thus the image of any family of bounded rank pairs satisfies the
cell-count hypothesis of `rankSelect_exists_cell`, for any two offsets. -/
theorem rankBin_cell_count {α : Type*} (A : Finset α) (p : α → ℕ × ℕ) {M n : ℕ}
    (hM : 1 ≤ M) (hMn : M ≤ n) (u v : Fin M)
    (hp : ∀ a ∈ A, (p a).1 ≤ n ∧ (p a).2 ≤ n) :
    M ^ 2 * (A.image (fun a => (((p a).1 + u) / M, ((p a).2 + v) / M))).card ≤ 9 * n ^ 2 := by
  let B := Finset.range (n / M + 2)
  have hcoord {x : ℕ} (hx : x ≤ n) (s : Fin M) : (x + s) / M ∈ B := by
    apply Finset.mem_range.mpr
    calc
      (x + s) / M ≤ (n + M) / M := Nat.div_le_div_right (Nat.add_le_add hx s.isLt.le)
      _ < n / M + 2 := by rw [Nat.add_div_right n hM]; omega
  have hsub : A.image (fun a => (((p a).1 + u) / M, ((p a).2 + v) / M)) ⊆ B ×ˢ B := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨hcoord (hp a ha).1 u, hcoord (hp a ha).2 v⟩
  have hside : M * (n / M + 2) ≤ 3 * n := by
    rw [Nat.mul_add]
    have := Nat.mul_div_le n M
    omega
  calc
    _ ≤ M ^ 2 * (B ×ˢ B).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ = M ^ 2 * (n / M + 2) ^ 2 := by simp [B, pow_two]
    _ = (M * (n / M + 2)) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left hside 2
    _ = 9 * n ^ 2 := by ring

end RankLoc
