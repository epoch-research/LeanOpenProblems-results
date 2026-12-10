import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Finite subset double counts
All families below are actual finite sets on the original carrier. In particular,
none of the bounds in this file is an assumed asymptotic counting interface.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision

/-- A finite cover, allowing repeated indexed cover sets, bounds actual cardinality. -/
lemma card_le_sum_of_cover {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (A : Finset α) (I : Finset ι) (B : ι → Finset α)
    (h : ∀ a ∈ A, ∃ i ∈ I, a ∈ B i) : #A ≤ ∑ i ∈ I, #(B i) := by
  apply (card_le_card (show A ⊆ I.biUnion B from ?_)).trans card_biUnion_le
  intro a ha
  exact mem_biUnion.2 (h a ha)

/-- Double-count `R`-subsets against two-element seeds they contain. The seeds
need not be distinct: the statement counts physical indices, not a packing. -/
lemma pair_cover_choose {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset α) (I : Finset ι) (q : ι → Finset α) {R : ℕ} (hR : 2 ≤ R)
    (hq : ∀ i ∈ I, q i ⊆ s ∧ #(q i) = 2)
    (hcover : ∀ C ∈ s.powersetCard R, ∃ i ∈ I, q i ⊆ C) :
    s.card.choose R ≤ I.card * (s.card - 2).choose (R - 2) := by
  calc
    _ = #(s.powersetCard R) := (card_powersetCard R s).symm
    _ ≤ ∑ i ∈ I, #((s.powersetCard R).filter (q i ⊆ ·)) := by
      apply card_le_sum_of_cover
      intro C hC
      obtain ⟨i, hi, hsub⟩ := hcover C hC
      exact ⟨i, hi, mem_filter.2 ⟨hC, hsub⟩⟩
    _ = _ := sum_const_nat (fun i hi => by
      rw [card_filter_powersetCard_subset _ _ _ (hq i hi).1 (by simpa [(hq i hi).2] using hR),
        (hq i hi).2])

/-- A uniform quadratic lower bound, valid also below the Ramsey threshold.
Rearranging gives `|I| ≥ d²/(2R²) - d/2`. -/
lemma pair_cover_square {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset α) (I : Finset ι) (q : ι → Finset α) {R : ℕ} (hR : 2 ≤ R)
    (hq : ∀ i ∈ I, q i ⊆ s ∧ #(q i) = 2)
    (hcover : ∀ C ∈ s.powersetCard R, ∃ i ∈ I, q i ⊆ C) :
    (s.card : ℝ)^2 ≤ (R : ℝ)^2 * (2 * I.card + s.card) := by
  have hRreal : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hd0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  by_cases hd : R ≤ s.card
  · have hcount := pair_cover_choose s I q hR hq hcover
    have hx : 0 < (s.card - 2).choose (R - 2) := Nat.choose_pos (Nat.sub_le_sub_right hd 2)
    have hcancel : s.card.choose 2 ≤ I.card * R.choose 2 := by
      have hm : s.card.choose 2 * (s.card - 2).choose (R - 2) ≤
          (I.card * R.choose 2) * (s.card - 2).choose (R - 2) := by
        calc
          s.card.choose 2 * (s.card - 2).choose (R - 2) = s.card.choose R * R.choose 2 :=
            (Nat.choose_mul hR).symm
          _ ≤ (I.card * (s.card - 2).choose (R - 2)) * R.choose 2 :=
            Nat.mul_le_mul_right _ hcount
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hm hx
    have hr : (s.card.choose 2 : ℝ) ≤ (I.card : ℝ) * R.choose 2 := by exact_mod_cast hcancel
    have hb : (R.choose 2 : ℝ) ≤ (R : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow R 2
    have hb' := mul_le_mul_of_nonneg_left hb hI0
    rw [Nat.cast_choose_two] at hr
    have hRd : (s.card : ℝ) ≤ (R : ℝ)^2 * s.card := by
      have : (1 : ℝ) ≤ (R : ℝ)^2 := by nlinarith
      simpa using mul_le_mul_of_nonneg_right this hd0
    nlinarith
  · have hdR : (s.card : ℝ) ≤ R := by exact_mod_cast (le_of_not_ge hd)
    have hRs : (s.card : ℝ) ≤ (R : ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hRs hd0
    have hz : 0 ≤ (R : ℝ)^2 * (2 * I.card : ℝ) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith

/-- Number of fixed-size subsets containing a given seed, bounded by arbitrary
assignments to the remaining coordinates. No ordering of a clique is assumed. -/
lemma card_supersets_le_pow {α : Type*} [Fintype α] [DecidableEq α]
    (q : Finset α) {t : ℕ} (hqt : q.card ≤ t) :
    #((univ.powersetCard t).filter (q ⊆ ·)) ≤ (Fintype.card α) ^ (t - q.card) := by
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hqt, card_univ]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- If every member of a family of `t`-sets contains three neighbors of some
root, its cardinality is at most the actual neighborhood-triple union bound.
This includes both three- and four-endpoint repeated-witness collisions. -/
lemma triple_cover_count {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Finset α)) (W : α → Finset α) {t : ℕ} (ht : 3 ≤ t)
    (hsize : ∀ C ∈ A, C.card = t)
    (hcover : ∀ C ∈ A, ∃ v, 3 ≤ (C ∩ W v).card) :
    A.card ≤ ∑ v : α, (W v).card ^ 3 * (Fintype.card α) ^ (t - 3) := by
  let B (v : α) := (W v).powersetCard 3 |>.biUnion
    (fun q => (univ.powersetCard t).filter (q ⊆ ·))
  calc
    A.card ≤ ∑ v : α, (B v).card := by
      apply card_le_sum_of_cover
      intro C hC
      obtain ⟨v, hv⟩ := hcover C hC
      obtain ⟨q, hq, hqcard⟩ := exists_subset_card_eq hv
      refine ⟨v, mem_univ _, mem_biUnion.2 ⟨q, ?_, ?_⟩⟩
      · exact mem_powersetCard.2 ⟨hq.trans inter_subset_right, hqcard⟩
      · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hsize C hC⟩,
          hq.trans inter_subset_left⟩
    _ ≤ ∑ v : α, (W v).card ^ 3 * (Fintype.card α) ^ (t-3) := by
      apply sum_le_sum
      intro v _
      calc
        (B v).card ≤ ∑ q ∈ (W v).powersetCard 3,
            #((univ.powersetCard t).filter (q ⊆ ·)) := card_biUnion_le
        _ ≤ ∑ _q ∈ (W v).powersetCard 3, (Fintype.card α) ^ (t-3) := by
          apply sum_le_sum
          intro q hq
          have hqc := (mem_powersetCard.1 hq).2
          simpa [hqc] using card_supersets_le_pow q (by omega : q.card ≤ t)
        _ = (W v).card.choose 3 * (Fintype.card α) ^ (t-3) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

end Subdivision
