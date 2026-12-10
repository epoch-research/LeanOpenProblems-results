import Mathlib

namespace Erdos571.Fan

open Finset

/-- If every column still has at least `k` neighbors, choose `k` distinct rows,
retaining at least a `1/d` fraction of the remaining columns at each step. -/
private lemma selectRows {V : Type*} (R : V → V → Prop) [DecidableRel R]
    (d k : ℕ) (X Y : Finset V) (hk : k ≤ X.card) (hd : X.card ≤ d)
    (hdeg : ∀ y ∈ Y, k ≤ (X.filter fun x => R x y).card) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧ A.card = k ∧ Y.card ≤ d ^ k * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, R x y := by
  classical
  induction k generalizing X Y with
  | zero => exact ⟨∅, Y, by simp, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, hmax⟩ := X.exists_max_image (fun z => (Y.filter (R z)).card)
      (card_pos.mp (by omega))
    have havg : Y.card ≤ X.card * (Y.filter (R x)).card := by
      simpa only [mul_one] using card_mul_le_card_mul' (s := X) (t := Y) R
        (n := 1) (fun y hy => (Nat.succ_le_succ (Nat.zero_le k)).trans (hdeg y hy)) hmax
    have hdeg' : ∀ y ∈ Y.filter (R x), k ≤ ((X.erase x).filter fun z => R z y).card := by
      intro y hy
      obtain ⟨hyY, hxy⟩ := mem_filter.mp hy
      have := hdeg y hyY
      rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, hxy⟩)]
      omega
    obtain ⟨A, B, hA, hB, hAc, hBc, hAB⟩ := ih (X.erase x) (Y.filter (R x))
      (by rw [card_erase_of_mem hx]; omega) ((card_le_card (erase_subset _ _)).trans hd) hdeg'
    have hxA : x ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
    refine ⟨insert x A, B, insert_subset hx (hA.trans (erase_subset _ _)),
      hB.trans (filter_subset _ _), by rw [card_insert_of_notMem hxA, hAc], ?_, ?_⟩
    · calc
        Y.card ≤ X.card * (Y.filter (R x)).card := havg
        _ ≤ d * (d ^ k * B.card) := Nat.mul_le_mul hd hBc
        _ = _ := by rw [pow_succ', mul_assoc]
    · intro z hz y hy
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp (hB hy)).2
      · exact hAB z hz y hy

/-- A uniformly dense family of rows contains a rectangle on `u` rows and
at least a `1/c` fraction of all columns, with constants independent of `V`. -/
theorem rectangle (u C : ℕ) (hC : 0 < C) :
    ∃ c d0 : ℕ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (X Y : Finset V)
      (R : V → V → Prop) [DecidableRel R], d0 ≤ X.card →
      (∀ x ∈ X, Y.card ≤ C * (Y.filter (R x)).card) →
      ∃ (A B : Finset V), A ⊆ X ∧ B ⊆ Y ∧ A.card = u ∧ Y.card ≤ c * B.card ∧
        ∀ x ∈ A, ∀ y ∈ B, R x y := by
  classical
  let d := C * u + 1
  refine ⟨C * d * d ^ u, d, by dsimp [d]; positivity, ?_⟩
  intro V _ X Y R _ hX hR
  obtain ⟨S, hSX, hSc⟩ := exists_subset_card_eq hX
  let deg (y : V) := (S.filter fun x => R x y).card
  let P := Y.filter fun y => u ≤ deg y
  have hinc : S.card * Y.card ≤ C * ∑ y ∈ Y, deg y := calc
    _ = ∑ _x ∈ S, Y.card := by simp
    _ ≤ ∑ x ∈ S, C * (Y.filter (R x)).card := sum_le_sum fun x hx => hR x (hSX hx)
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (C * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := Y) R)
  have hupper : (∑ y ∈ Y, deg y) ≤ Y.card * u + P.card * d := calc
    _ ≤ ∑ y ∈ Y, (u + if u ≤ deg y then d else 0) := by
      apply sum_le_sum
      intro y _
      have hdy : deg y ≤ d := (card_filter_le ..).trans hSc.le
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [P]
  have hP : Y.card ≤ C * d * P.card := by
    have h := hinc.trans (Nat.mul_le_mul_left C hupper)
    rw [hSc] at h
    dsimp [d] at h ⊢
    nlinarith only [h]
  have hu : u ≤ S.card := by
    rw [hSc]
    dsimp [d]
    have := Nat.mul_le_mul_right u hC
    omega
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB⟩ := selectRows R d u S P hu hSc.le
    (fun _ hy => (mem_filter.mp hy).2)
  exact ⟨A, B, hA.trans hSX, hB.trans (filter_subset _ _), hAc,
    hP.trans (by simpa only [← mul_assoc] using Nat.mul_le_mul_left (C * d) hBc), hAB⟩

end Erdos571.Fan
