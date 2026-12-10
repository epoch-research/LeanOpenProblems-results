import Submission.GapGroup

/-!
# Large matchings in most multiplication rows

In a separated finset, all admissible pairs for a fixed left translation already
form a matching. Counting the inadmissible inputs by row gives a single integer
budget for both the number of discarded rows and the loss in each remaining row.
-/

namespace E713.Scale

variable {U : Type*} [Group U]

open Classical in
/-- All admissible edges in one row form a matching covering every input
for which there exists an admissible output. -/
private theorem matching_in_row (m : BiDist U) (A : Finset U) {eps : ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * eps < m.d x y) (z : U) :
    ∃ M : Finset (↥A × ↥A),
      Set.InjOn Prod.fst (M : Set (↥A × ↥A)) ∧ Set.InjOn Prod.snd (M : Set (↥A × ↥A)) ∧
      (∀ p ∈ M, m.d (z * p.1.val) p.2.val ≤ eps) ∧
      A.card ≤ M.card + (A.filter fun x ↦ ¬ ∃ w ∈ A, m.d (z * x) w ≤ eps).card := by
  classical
  let M : Finset (↥A × ↥A) := Finset.univ.filter fun p ↦ m.d (z * p.1.val) p.2.val ≤ eps
  have close (p : ↥A × ↥A) (hp : p ∈ M) : m.d (z * p.1.val) p.2.val ≤ eps :=
    (Finset.mem_filter.mp hp).2
  have separated {x y : ↥A} (h : m.d x.val y.val ≤ 2 * eps) : x = y := by
    apply Subtype.ext
    by_contra hne
    exact (not_lt_of_ge h) (hsep x.val x.property y.val y.property hne)
  have via {x y c : U} (hx : m.d c x ≤ eps) (hy : m.d c y ≤ eps) : m.d x y ≤ 2 * eps := by
    linarith only [m.triangle x c y, m.symm x c, hx, hy]
  refine ⟨M, ?_, ?_, close, ?_⟩
  · intro p hp q hq h
    refine Prod.ext h (separated ?_)
    apply via (close p hp)
    rw [h]
    exact close q hq
  · intro p hp q hq h
    refine Prod.ext (separated ?_) h
    rw [← m.mul_left z p.1.val q.1.val]
    apply via (c := p.2.val)
    · rw [m.symm]; exact close p hp
    · rw [h, m.symm]; exact close q hq
  · let good (x : U) : Prop := ∃ w ∈ A, m.d (z * x) w ≤ eps
    have cover : A.filter good ⊆ M.image (fun p ↦ p.1.val) := by
      intro x hx
      obtain ⟨hxa, w, hwa, hd⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_image.mpr ⟨(⟨x, hxa⟩, ⟨w, hwa⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    have hcard : (A.filter good).card ≤ M.card :=
      (Finset.card_le_card cover).trans Finset.card_image_le
    exact (Finset.card_filter_add_card_filter_not (s := A) good).symm.le.trans
      (Nat.add_le_add_right hcard _)

open Classical in
/-- If at most `lam ^ 2 * A.card ^ 2` products have no output within `eps`,
we can remove at most `H ≤ lam * A.card` rows so that each retained row has a
matching missing at most `H` inputs. -/
theorem exists_matching_rows (m : BiDist U) (A : Finset U) {eps lam : ℝ}
    (_heps : 0 ≤ eps) (hA : 0 < A.card) (hlam : 0 < lam) (_hlam₁ : lam < 1)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * eps < m.d x y)
    (hbad : (((A ×ˢ A).filter (fun p ↦ ¬ ∃ w ∈ A, m.d (p.1 * p.2) w ≤ eps)).card : ℝ) ≤
      lam ^ 2 * (A.card : ℝ) ^ 2) :
    ∃ (B : Finset U) (H : ℕ), B ⊆ A ∧ (H : ℝ) ≤ lam * (A.card : ℝ) ∧
      A.card ≤ B.card + H ∧ ∀ z ∈ B, ∃ M : Finset (↥A × ↥A),
        Set.InjOn Prod.fst (M : Set (↥A × ↥A)) ∧ Set.InjOn Prod.snd (M : Set (↥A × ↥A)) ∧
        (∀ p ∈ M, m.d (z * p.1.val) p.2.val ≤ eps) ∧ A.card ≤ M.card + H := by
  classical
  let good (z x : U) : Prop := ∃ w ∈ A, m.d (z * x) w ≤ eps
  let bad (z : U) := (A.filter fun x ↦ ¬ good z x).card
  let t : ℝ := lam * (A.card : ℝ)
  have ht : 0 < t := mul_pos hlam (by exact_mod_cast hA)
  let H := ⌊t⌋₊
  let B := A.filter fun z ↦ bad z ≤ H
  let C := A.filter fun z ↦ ¬ bad z ≤ H
  have hsum : ∑ z ∈ A, bad z = ((A ×ˢ A).filter (fun p ↦ ¬ good p.1 p.2)).card := by
    simp only [bad, Finset.card_filter, Finset.sum_product]
  have htotal : ∑ z ∈ A, (bad z : ℝ) ≤ t * t := by
    rw [← Nat.cast_sum, hsum]
    calc
      _ ≤ lam ^ 2 * (A.card : ℝ) ^ 2 := hbad
      _ = t * t := by dsimp only [t]; ring
  -- Every discarded row contributes at least `t` to the total bad-pair count.
  have hC : C.card ≤ H := by
    apply Nat.le_floor
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      (C.card : ℝ) * t = ∑ _z ∈ C, t := by simp
      _ ≤ ∑ z ∈ C, (bad z : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hh : ¬ bad z ≤ H := (Finset.mem_filter.mp hz).2
        exact (Nat.lt_of_floor_lt (lt_of_not_ge hh)).le
      _ ≤ ∑ z ∈ A, (bad z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
          (fun z _ _ ↦ Nat.cast_nonneg (bad z))
      _ ≤ t * t := htotal
  have hBC : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not _
  refine ⟨B, H, Finset.filter_subset _ A, Nat.floor_le ht.le,
    hBC.symm.le.trans (Nat.add_le_add_left hC _), ?_⟩
  intro z hz
  have hz' : bad z ≤ H := (Finset.mem_filter.mp hz).2
  obtain ⟨M, hf, hs, hd, hc⟩ := matching_in_row m A hsep z
  exact ⟨M, hf, hs, hd, hc.trans (Nat.add_le_add_left hz' M.card)⟩

end E713.Scale
