import FormalConjecturesUtil

/-!
# Finite selection by weight ranks

For each of finitely many weight functions, discard positive-weight points with
at most `k` points other than a distinguished point of at least the same weight.
There are at most `k` such points for each weight function, including when
weights are tied. The ranks in the conclusions are always computed in the
original set `A`, not in the selected subset.
-/

namespace Erdos126Aux

/-- Discard at most `k` points for each index in `S`, preserving a distinguished
point of weight zero. Every remaining positive weight has at least `k + 1`
points of at least that weight in the original set, excluding `H`.

The point type and the index type need not be natural numbers; in particular,
no primality assumptions on the indices are needed. -/
theorem exists_subset_remove_largest_weights
    {α ι : Type*} [DecidableEq α]
    (A : Finset α) (H : α) (hH : H ∈ A) (S : Finset ι) (k : ℕ)
    (w : ι → α → ℕ) (hwH : ∀ p ∈ S, w p H = 0) :
    ∃ B ⊆ A, H ∈ B ∧ A.card ≤ B.card + S.card * k ∧
      ∀ a ∈ B, ∀ p ∈ S, 0 < w p a →
        k + 1 ≤ (A.filter (fun b => b ≠ H ∧ w p a ≤ w p b)).card := by
  classical
  let bad : ι → Finset α := fun p =>
    A.filter (fun a => 0 < w p a ∧
      (A.filter (fun b => b ≠ H ∧ w p a ≤ w p b)).card ≤ k)
  have hbad : ∀ p ∈ S, (bad p).card ≤ k := by
    intro p hp
    by_cases hn : (bad p).Nonempty
    · obtain ⟨a, ha, hmin⟩ := (bad p).exists_min_image (w p) hn
      have ha' := Finset.mem_filter.mp ha
      have hsub : bad p ⊆ A.filter (fun b => b ≠ H ∧ w p a ≤ w p b) := by
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        refine Finset.mem_filter.mpr ⟨hb'.1, ?_, hmin b hb⟩
        intro hbH
        subst b
        simpa [hwH p hp] using hb'.2.1
      exact (Finset.card_le_card hsub).trans ha'.2.2
    · have hempty : bad p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [hempty]
  let D := S.biUnion bad
  refine ⟨A \ D, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · refine Finset.mem_sdiff.mpr ⟨hH, ?_⟩
    intro hD
    obtain ⟨p, hp, hbadH⟩ := Finset.mem_biUnion.mp hD
    have hpos := (Finset.mem_filter.mp hbadH).2.1
    simp [hwH p hp] at hpos
  · calc
      A.card ≤ (A \ D).card + D.card := Finset.card_le_card_sdiff_add_card
      _ ≤ (A \ D).card + S.card * k :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul S bad k hbad) _
  · intro a ha p hp hpos
    have haA := (Finset.mem_sdiff.mp ha).1
    have haD := (Finset.mem_sdiff.mp ha).2
    have hrank : ¬ (A.filter (fun b => b ≠ H ∧ w p a ≤ w p b)).card ≤ k := by
      intro hle
      apply haD
      exact Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨haA, hpos, hle⟩⟩
    omega

/-- A sufficiently large finite set containing `H` has a subset of any positive
prescribed cardinality containing `H`. -/
theorem exists_subset_card_eq_containing
    {α : Type*} [DecidableEq α]
    (B : Finset α) (H : α) (s : ℕ)
    (hcard : s ≤ B.card) (hH : H ∈ B) (hs : 1 ≤ s) :
    ∃ T ⊆ B, H ∈ T ∧ T.card = s := by
  obtain ⟨T, hHT, hTB, hTcard⟩ := Finset.exists_subsuperset_card_eq
    (s := {H}) (t := B) (n := s)
    (Finset.singleton_subset_iff.mpr hH) (by simpa using hs) hcard
  exact ⟨T, hTB, Finset.singleton_subset_iff.mp hHT, hTcard⟩

end Erdos126Aux
