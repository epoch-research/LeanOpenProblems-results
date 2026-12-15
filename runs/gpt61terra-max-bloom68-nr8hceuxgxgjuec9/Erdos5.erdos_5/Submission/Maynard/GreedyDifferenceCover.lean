import Submission.Maynard.NaturalDifferenceDensity

/-!
# Ordered greedy covering by good differences

A finite set can be scanned in increasing order, accepting a point only if
it has no good difference from an earlier accepted point.  If every `k`
eligible points have a good difference, the accepted set has at most `k-1`
points.  The accepted points and their translates by good differences cover
the whole original set.  The argument is finite and uses no prime arithmetic.
-/

open Finset Set

namespace Maynard.GreedyDifferenceCover

open Maynard.DifferenceSyndetic Maynard.NaturalDifferenceDensity

/-- Ordered greedy selection produces an avoiding set that covers every
other point by a relation from an earlier selected point. -/
theorem exists_greedy_cover {α : Type*} [LinearOrder α] (r : α → α → Prop) (A : Finset α) :
    ∃ T : Finset α, T ⊆ A ∧ PairAvoiding r T ∧
      ∀ x ∈ A, x ∈ T ∨ ∃ t ∈ T, t < x ∧ r t x := by
  classical
  induction A using Finset.induction_on_max with
  | empty =>
      refine ⟨∅, by simp, ?_, ?_⟩
      · simp [PairAvoiding]
      · simp
  | insert a A hmax ih =>
      obtain ⟨T, hTA, havoid, hcover⟩ := ih
      by_cases hnew : ∃ t ∈ T, r t a
      · refine ⟨T, ?_, havoid, ?_⟩
        · exact hTA.trans (Finset.subset_insert _ _)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · obtain ⟨t, ht, hrel⟩ := hnew
            exact Or.inr ⟨t, ht, hmax t (hTA ht), hrel⟩
          · exact hcover x hxA
      · have hnew' : ∀ t ∈ T, ¬ r t a := by
          intro t ht hrel
          exact hnew ⟨t, ht, hrel⟩
        let U := insert a T
        have hsub : U ⊆ insert a A := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hTA hxT)
        have havoid' : PairAvoiding r U := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · rcases Finset.mem_insert.mp hy with rfl | hyT
            · exact (lt_irrefl _ hxy).elim
            · exact (not_lt_of_ge (hmax y (hTA hyT)).le hxy).elim
          · rcases Finset.mem_insert.mp hy with rfl | hyT
            · exact hnew' x hxT
            · exact havoid x hxT y hyT hxy
        refine ⟨U, hsub, havoid', ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases hcover x hxA with hxT | ⟨t, ht, htx, hrel⟩
          · exact Or.inl (Finset.mem_insert_of_mem hxT)
          · exact Or.inr ⟨t, Finset.mem_insert_of_mem ht, htx, hrel⟩

/-- A local `k`-position property on an eligible finite set implies that its
cardinality is bounded by `(k-1)` times one plus the number of good
differences up to its maximum. -/
theorem eligible_card_le_difference_count (S : Set ℕ) (A : Finset ℕ) (X k : ℕ)
    (hk : 2 ≤ k) (hA : ∀ x ∈ A, x ≤ X)
    (hglobal : ∀ U : Finset ℕ, U ⊆ A → U.card = k →
      ∃ x ∈ U, ∃ y ∈ U, x < y ∧ y - x ∈ S) :
    A.card ≤ (k - 1) * (countUpTo S X + 1) := by
  classical
  let r : ℕ → ℕ → Prop := fun x y => y - x ∈ S
  obtain ⟨T, hTA, havoid, hcover⟩ := exists_greedy_cover r A
  have hcard : T.card < k := by
    by_contra hn
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
    obtain ⟨x, hx, y, hy, hxy, hrel⟩ := hglobal U (hUT.trans hTA) hUcard
    exact havoid x (hUT hx) y (hUT hy) hxy hrel
  let D := (Finset.Icc 0 X).filter (fun d => d ∈ S)
  let V := (T ×ˢ D).image (fun z : ℕ × ℕ => z.1 + z.2)
  have hsub : A ⊆ T ∪ V := by
    intro x hx
    rcases hcover x hx with hxT | ⟨t, ht, htx, hrel⟩
    · exact Finset.mem_union_left V hxT
    · have hd : x - t ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := hA x hx; omega⟩, hrel⟩
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(t, x - t), Finset.mem_product.mpr ⟨ht, hd⟩, ?_⟩
      dsimp
      omega
  have hAcard := Finset.card_le_card hsub
  have hUcard := Finset.card_union_le T V
  have hVcard : V.card ≤ T.card * D.card := by
    dsimp [V]
    exact Finset.card_image_le.trans_eq (Finset.card_product T D)
  have hT : T.card ≤ k - 1 := by omega
  have hprod := Nat.mul_le_mul_right (D.card + 1) hT
  have hD : D.card = countUpTo S X := rfl
  calc
    A.card ≤ (T ∪ V).card := hAcard
    _ ≤ T.card + V.card := hUcard
    _ ≤ T.card + T.card * D.card := Nat.add_le_add_left hVcard _
    _ = T.card * (D.card + 1) := by ring
    _ ≤ (k - 1) * (D.card + 1) := hprod
    _ = (k - 1) * (countUpTo S X + 1) := by rw [hD]

#print axioms exists_greedy_cover
#print axioms eligible_card_le_difference_count

end Maynard.GreedyDifferenceCover
