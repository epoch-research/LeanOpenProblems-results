import Submission.ClustersCut

/-! A common bipartition for all neighbor lists. Assigning one column to either
side changes the row discrepancies by opposite amounts; the average squared
energy increases by at most the number of rows. -/

namespace EG.Clustering
open Finset
variable {V : Type*} (G : SimpleGraph V)

private noncomputable def energy (P A B : Finset V) : ℤ :=
  ∑ v ∈ P, ((degIn G A v : ℤ) - degIn G B v)^2

private theorem energy_comm (P A B : Finset V) : energy G P A B = energy G P B A := by
  unfold energy
  apply sum_congr rfl
  intro v hv
  ring

open Classical in
private theorem energy_insert (P A B : Finset V) (a : V) (ha : a ∉ A) (hb : a ∉ B) :
    energy G P (insert a A) B + energy G P A (insert a B) ≤
      2 * energy G P A B + 2 * P.card := by
  classical
  unfold energy
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ v ∈ P, (2 * ((degIn G A v : ℤ) - degIn G B v)^2 + 2) := by
      apply sum_le_sum
      intro v _
      rw [degree_insert G ha, degree_insert G hb]
      by_cases h : G.Adj v a
      · simp only [if_pos h, Nat.cast_add, Nat.cast_one]; exact le_of_eq (by ring)
      · simp only [if_neg h, zero_add]; linarith
    _ = _ := by simp [sum_add_distrib, ← mul_sum, mul_comm]

open Classical in
private theorem signing (P X : Finset V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = X ∧
      energy G P A B ≤ (P.card : ℤ) * X.card := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [energy, degIn]⟩
  | insert a X hax ih =>
    obtain ⟨A, B, hd, hu, he⟩ := ih
    have ha : a ∉ A := fun h => hax (hu ▸ mem_union_left B h)
    have hb : a ∉ B := fun h => hax (hu ▸ mem_union_right A h)
    have hbound := energy_insert G P A B a ha hb
    by_cases h : energy G P (insert a A) B ≤ (P.card : ℤ) * (X.card + 1)
    · exact ⟨insert a A, B, disjoint_insert_left.mpr ⟨hb, hd⟩,
        by rw [insert_union, hu], by simpa [card_insert_of_notMem hax] using h⟩
    · refine ⟨A, insert a B, disjoint_insert_right.mpr ⟨ha, hd⟩, by rw [union_insert, hu], ?_⟩
      rw [card_insert_of_notMem hax, Nat.cast_add, Nat.cast_one]
      linarith

open Classical in
private theorem cut_of_energy {W A B : Finset V} (hd : Disjoint A B) (hu : A ∪ B = W)
    {a : ℕ} (ha : 0 < a) (hw : W.card ≤ a^2)
    (he : energy G W A B ≤ (W.card : ℤ) * W.card) (X : Finset V) (hx : X ⊆ W) :
    cutSize G X W ≤ 2 * cutSize G X A + a * W.card := by
  classical
  have heX : energy G X A B ≤ energy G W A B :=
    sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  have hs := sum_le_sum (s := X) (fun v _ => show
      2 * (a : ℤ) * ((degIn G B v : ℤ) - degIn G A v) ≤
        ((degIn G A v : ℤ) - degIn G B v)^2 + (a : ℤ)^2 by
      nlinarith only [sq_nonneg ((a : ℤ) + (degIn G A v : ℤ) - degIn G B v)])
  have hs' : 2 * (a : ℤ) * ((cutSize G X B : ℤ) - cutSize G X A) ≤
      energy G X A B + (X.card : ℤ) * (a : ℤ)^2 := by
    simpa only [cutSize, energy, Nat.cast_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul] using hs
  have hw' : (W.card : ℤ) ≤ (a : ℤ)^2 := by exact_mod_cast hw
  have hx' : (X.card : ℤ) ≤ W.card := by exact_mod_cast card_le_card hx
  have hh : 2 * (a : ℤ) * ((cutSize G X B : ℤ) - cutSize G X A) ≤
      2 * (a : ℤ) * (a * (W.card : ℤ)) := calc
    _ ≤ _ := hs'
    _ ≤ (W.card : ℤ) * (a : ℤ)^2 + (W.card : ℤ) * (a : ℤ)^2 := by
      apply add_le_add (heX.trans (he.trans _)) _ <;> gcongr
    _ = _ := by ring
  have hpos : (0 : ℤ) < 2 * a := by positivity
  have hdiff := (mul_le_mul_iff_right₀ hpos).mp hh
  have heq : cutSize G X W = cutSize G X A + cutSize G X B := hu ▸ cut_union_right G X hd
  rw [heq]
  exact_mod_cast (show (cutSize G X A : ℤ) + cutSize G X B ≤
      2 * (cutSize G X A : ℤ) + a * (W.card : ℤ) by linarith only [hdiff])

open Classical in
/-- After orienting the split, at least half the distinguished set is outside
`U`. For *every* set of rows, twice its cut to `U` undercounts its full cut
by at most `a * W.card`, provided `W.card ≤ a²`. -/
theorem balanced_split (W H : Finset V) (a : ℕ) (ha : 0 < a) (hw : W.card ≤ a^2) :
    ∃ U ⊆ W, H.card ≤ 2 * (H \ U).card ∧ ∀ X ⊆ W,
      cutSize G X W ≤ 2 * cutSize G X U + a * W.card := by
  classical
  obtain ⟨A, B, hd, hu, he⟩ := signing G W W
  have hH : H ⊆ (H \ A) ∪ (H \ B) := by
    intro v hv
    by_cases h : v ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, disjoint_left.mp hd h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
  have hh := (card_le_card hH).trans (card_union_le _ _)
  by_cases h : H.card ≤ 2 * (H \ A).card
  · exact ⟨A, hu ▸ subset_union_left, h, cut_of_energy G hd hu ha hw he⟩
  · refine ⟨B, hu ▸ subset_union_right, by omega, cut_of_energy G hd.symm ?_ ha hw ?_⟩
    · rwa [union_comm]
    · rwa [energy_comm G W B A]

end EG.Clustering
