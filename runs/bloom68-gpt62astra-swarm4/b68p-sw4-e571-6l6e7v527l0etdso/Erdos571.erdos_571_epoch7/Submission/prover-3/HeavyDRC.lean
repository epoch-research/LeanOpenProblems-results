import FormalConjecturesUtil

/-!
# Extracting a dense rectangle

First discard columns of small degree. Among the remaining columns, repeatedly choose a
row by averaging and retain just its neighbors. Erasing the chosen row costs each retained
column one neighbor, accounted for by the term `K * k` in the degree invariant below.
-/

namespace E571

open Finset
open scoped BigOperators

open Classical in
private theorem heavy_rows {V : Type*} (r : V → V → Prop) (D K k : ℕ) (hD : 0 < D)
    (N W : Finset V) (hn : N.card ≤ D) (hw : W.Nonempty)
    (hd : ∀ y ∈ W, D + K * k ≤ K * (N.filter (fun x => r x y)).card) :
    ∃ X Y : Finset V, X.card = k ∧ X ⊆ N ∧ Y ⊆ W ∧ W.card ≤ K^k * Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, r x y := by
  classical
  induction k generalizing N W with
  | zero => exact ⟨∅, W, by simp⟩
  | succ k ih =>
    have hdeg (y : V) (hy : y ∈ W) : D ≤ K * (N.filter (fun x => r x y)).card :=
      (Nat.le_add_right D _).trans (hd y hy)
    have hne : N.Nonempty := by
      obtain ⟨y, hy⟩ := hw
      exact (card_pos.mp (Nat.pos_of_mul_pos_left (hD.trans_le (hdeg y hy)))).mono
        (filter_subset _ _)
    have havg : ∃ x ∈ N, W.card ≤ K * (W.filter (r x)).card := by
      apply exists_le_of_sum_le (f := fun _ => W.card) hne
      calc
        (∑ _ ∈ N, W.card) = N.card * W.card := by simp
        _ ≤ D * W.card := Nat.mul_le_mul_right _ hn
        _ = ∑ _ ∈ W, D := by simp [Nat.mul_comm]
        _ ≤ ∑ y ∈ W, K * (N.filter (fun x => r x y)).card := sum_le_sum hdeg
        _ = ∑ x ∈ N, K * (W.filter (r x)).card := by
          rw [← mul_sum, ← mul_sum]
          exact congrArg (K * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := N) (t := W) r).symm
    obtain ⟨x, hx, hsize⟩ := havg
    have hne' := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hw).trans_le hsize))
    have hd' (y : V) (hy : y ∈ W.filter (r x)) :
        D + K * k ≤ K * ((N.erase x).filter (fun u => r u y)).card := by
      obtain ⟨hyW, hxy⟩ := mem_filter.mp hy
      have hx' : x ∈ N.filter (fun u => r u y) := mem_filter.mpr ⟨hx, hxy⟩
      have h := hd y hyW
      rw [← card_erase_add_one hx', Nat.mul_succ, Nat.mul_succ] at h
      rw [filter_erase]
      omega
    obtain ⟨X, Y, hX, hXN, hYW, hY, hrect⟩ :=
      ih (N.erase x) (W.filter (r x)) (card_erase_le.trans hn) hne' hd'
    have hxX : x ∉ X := fun h => notMem_erase x N (hXN h)
    refine ⟨insert x X, Y, by rw [card_insert_of_notMem hxX, hX],
      insert_subset hx (hXN.trans (erase_subset _ _)), hYW.trans (filter_subset _ _), ?_, ?_⟩
    · calc W.card ≤ K * (W.filter (r x)).card := hsize
           _ ≤ K * (K^k * Y.card) := Nat.mul_le_mul_left _ hY
           _ = K^(k+1) * Y.card := by rw [pow_succ']; ac_rfl
    · intro u hu y hy
      rcases mem_insert.mp hu with rfl | hu
      · exact (mem_filter.mp (hYW hy)).2
      · exact hrect u hu y hy

open Classical in
/-- A dense relation on `N ×ˢ W` contains `s` rows with a positive fraction of the
column scale as common neighbors. The constants are independent of the exponent `j`. -/
theorem heavy_drc (s A : ℕ) : ∃ C D0 : ℕ, ∀ {V : Type} (N W : Finset V)
    (r : V → V → Prop) (D j : ℕ), 1 ≤ D → D0 ≤ D → 2 ≤ j → N.card ≤ D →
    W.card ≤ D^(j-1) → D^j ≤ A * ((N ×ˢ W).filter (fun z => r z.1 z.2)).card →
    ∃ X Y : Finset V, s ≤ X.card ∧ X ⊆ N ∧ D^(j-1) ≤ C * Y.card ∧
      (∀ x ∈ X, ∀ y ∈ Y, r x y) := by
  classical
  refine ⟨(2*A) * (4*A)^s, 4*A*s, ?_⟩
  intro V N W r D j hD hD0 hj hn hw he
  let B := D^(j-1)
  let d (y : V) := (N.filter (fun x => r x y)).card
  let H := W.filter (fun y => D ≤ 2*A*d y)
  have hd (y : V) : d y ≤ D := (card_filter_le _ _).trans hn
  have heq : ((N ×ˢ W).filter (fun z => r z.1 z.2)).card = ∑ y ∈ W, d y := by
    simp only [card_filter, sum_product_right, d]
  have hp : B * D = D^j := by
    dsimp [B]
    rw [← pow_succ, show j - 1 + 1 = j by omega]
  have hsum : ∑ y ∈ W, 2*A*d y ≤ W.card * D + H.card * (2*A*D) := by
    calc
      (∑ y ∈ W, 2*A*d y) ≤ ∑ y ∈ W, (D + if D ≤ 2*A*d y then 2*A*D else 0) := by
        apply sum_le_sum
        intro y _
        split_ifs with h
        · exact (Nat.mul_le_mul_left (2*A) (hd y)).trans (Nat.le_add_left _ _)
        · omega
      _ = _ := by simp [sum_add_distrib, ← sum_filter, H]
  have hH : B ≤ 2*A*H.card := by
    apply Nat.le_of_mul_le_mul_right _ hD
    apply Nat.le_of_add_le_add_right (b := B * D)
    calc
      B * D + B * D = 2 * D^j := by rw [← hp]; omega
      _ ≤ 2 * (A * ((N ×ˢ W).filter (fun z => r z.1 z.2)).card) :=
        Nat.mul_le_mul_left 2 he
      _ = ∑ y ∈ W, 2*A*d y := by rw [heq, ← Nat.mul_assoc, mul_sum]
      _ ≤ W.card * D + H.card * (2*A*D) := hsum
      _ ≤ B * D + H.card * (2*A*D) := Nat.add_le_add_right (Nat.mul_le_mul_right D hw) _
      _ = 2*A*H.card * D + B * D := by ac_rfl
  have hHne : H.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (pow_pos (show 0 < D from hD) _) hH))
  have hHdeg (y : V) (hy : y ∈ H) : D + 4*A*s ≤ (4*A)*d y := by
    have h := (mem_filter.mp hy).2
    calc D + 4*A*s ≤ D + D := Nat.add_le_add_left hD0 _
         _ ≤ 2*A*d y + 2*A*d y := Nat.add_le_add h h
         _ = 4*A*d y := by ring
  obtain ⟨X, Y, hX, hXN, _, hY, hrect⟩ := heavy_rows r D (4*A) s hD N H hn hHne hHdeg
  refine ⟨X, Y, hX.ge, hXN, ?_, hrect⟩
  calc B ≤ 2*A*H.card := hH
       _ ≤ 2*A*((4*A)^s * Y.card) := Nat.mul_le_mul_left _ hY
       _ = (2*A) * (4*A)^s * Y.card := by ac_rfl

end E571
