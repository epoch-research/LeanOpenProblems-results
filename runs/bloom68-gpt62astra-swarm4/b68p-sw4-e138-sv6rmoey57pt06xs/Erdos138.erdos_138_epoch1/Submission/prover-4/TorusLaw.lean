import Submission.TorusBits

/-! # Laws of a finite table of independent Bernoulli bits -/

namespace Torus138

open Finset

noncomputable section

variable {I : Type*}

theorem bitWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (U r : Finset I) :
    0 ≤ bitWeight p U r :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem bitProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset I)
    (P : Finset I → Prop) : 0 ≤ bitProb p U P := by
  classical
  unfold bitProb
  exact sum_nonneg fun r _ => ite_nonneg (bitWeight_nonneg hp hp1 U r) le_rfl

@[simp] theorem bitProb_true (p : ℝ) (U : Finset I) : bitProb p U (fun _ => True) = 1 := by
  classical
  simp only [bitProb, if_true, bitWeight, sum_pow_mul_eq_add_pow]
  rw [show p + (1 - p) = 1 by ring, one_pow]

theorem bitProb_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {U : Finset I}
    {P Q : Finset I → Prop} (h : ∀ r ⊆ U, P r → Q r) : bitProb p U P ≤ bitProb p U Q := by
  classical
  unfold bitProb
  apply sum_le_sum
  intro r hr
  by_cases hP : P r
  · simp [hP, h r (mem_powerset.mp hr) hP]
  · rw [if_neg hP]
    exact ite_nonneg (bitWeight_nonneg hp hp1 U r) le_rfl

theorem bitProb_union_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset I)
    (P Q : Finset I → Prop) :
    bitProb p U (fun r => P r ∨ Q r) ≤ bitProb p U P + bitProb p U Q := by
  classical
  unfold bitProb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  by_cases hP : P r <;> by_cases hQ : Q r <;> simp [hP, hQ, bitWeight_nonneg hp hp1]

theorem bitProb_biUnion_le {J : Type*} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset I)
    (T : Finset J) (E : J → Finset I → Prop) :
    bitProb p U (fun r => ∃ j ∈ T, E j r) ≤ ∑ j ∈ T, bitProb p U (E j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [bitProb]
  | @insert j T hj ih =>
    simpa only [exists_mem_insert, sum_insert hj] using
      (bitProb_union_le hp hp1 U (E j) (fun r => ∃ i ∈ T, E i r)).trans (add_le_add le_rfl ih)

/-- The exponent of each of `p` and `1-p` adds over disjoint parts of a table. -/
theorem bitWeight_union [DecidableEq I] (p : ℝ) {A B a b : Finset I} (hd : Disjoint A B)
    (ha : a ⊆ A) (hb : b ⊆ B) :
    bitWeight p (A ∪ B) (a ∪ b) = bitWeight p A a * bitWeight p B b := by
  have hsub : A.card + B.card - (a.card + b.card) = (A.card - a.card) + (B.card - b.card) := by
    have := card_le_card ha
    have := card_le_card hb
    omega
  rw [bitWeight, card_union_of_disjoint hd, card_union_of_disjoint (hd.mono ha hb), hsub]
  simp only [bitWeight, pow_add]
  ring

private theorem union_parts [DecidableEq I] {A B a b : Finset I} (hd : Disjoint A B)
    (ha : a ⊆ A) (hb : b ⊆ B) : (a ∪ b) ∩ A = a ∧ (a ∪ b) ∩ B = b := by
  constructor
  · rw [union_inter_distrib_right, inter_eq_left.mpr ha,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb), union_empty]
  · rw [union_inter_distrib_right, inter_eq_left.mpr hb,
      disjoint_iff_inter_eq_empty.mp (hd.mono_left ha), empty_union]

/-- Weighted powerset reindexing for an arbitrary observable of the two restrictions. -/
theorem sum_bitWeight_disjoint_union [DecidableEq I] (p : ℝ) {A B : Finset I}
    (hd : Disjoint A B) (f : Finset I → Finset I → ℝ) :
    (∑ r ∈ (A ∪ B).powerset, bitWeight p (A ∪ B) r * f (r ∩ A) (r ∩ B)) =
      ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, (bitWeight p A a * bitWeight p B b) * f a b := by
  rw [← sum_product']
  symm
  apply sum_nbij' (fun t : Finset I × Finset I => t.1 ∪ t.2) (fun r => (r ∩ A, r ∩ B))
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro r _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨hl, hr⟩ := union_parts hd (mem_powerset.mp ha) (mem_powerset.mp hb)
    exact Prod.ext hl hr
  · intro r hr
    change r ∩ A ∪ r ∩ B = r
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hr)]
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ : a ⊆ A ∧ b ⊆ B := by simpa only [mem_product, mem_powerset] using h
    obtain ⟨hl, hr⟩ := union_parts hd ha hb
    change (bitWeight p A a * bitWeight p B b) * f a b =
      bitWeight p (A ∪ B) (a ∪ b) * f ((a ∪ b) ∩ A) ((a ∪ b) ∩ B)
    rw [hl, hr, bitWeight_union p hd ha hb]

theorem sum_bitWeight_split [DecidableEq I] (p : ℝ) {U A : Finset I} (hA : A ⊆ U)
    (f : Finset I → Finset I → ℝ) :
    (∑ r ∈ U.powerset, bitWeight p U r * f (r ∩ A) (r ∩ (U \ A))) =
      ∑ a ∈ A.powerset, ∑ b ∈ (U \ A).powerset, (bitWeight p A a * bitWeight p (U \ A) b) * f a b := by
  simpa only [union_sdiff_of_subset hA] using
    (sum_bitWeight_disjoint_union p (disjoint_sdiff : Disjoint A (U \ A)) f)

/-- Events testing complementary sets of bits are independent. -/
theorem bitProb_inter_restrict [DecidableEq I] (p : ℝ) {U A : Finset I} (hA : A ⊆ U)
    (P Q : Finset I → Prop) :
    bitProb p U (fun r => P (r ∩ A) ∧ Q (r ∩ (U \ A))) = bitProb p A P * bitProb p (U \ A) Q := by
  classical
  unfold bitProb
  rw [sum_mul_sum]
  calc
    _ = ∑ r ∈ U.powerset, if P (r ∩ A) ∧ Q (r ∩ (U \ A)) then bitWeight p U r else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases h : P (r ∩ A) ∧ Q (r ∩ (U \ A)) <;> simp [h]
    _ = ∑ a ∈ A.powerset, ∑ b ∈ (U \ A).powerset,
        if P a ∧ Q b then bitWeight p A a * bitWeight p (U \ A) b else 0 := by
      simpa only [mul_ite, mul_one, mul_zero] using
        (sum_bitWeight_split p hA (fun a b => if P a ∧ Q b then (1 : ℝ) else 0))
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases hP : P a <;> by_cases hQ : Q b <;> simp [hP, hQ]

/-- Restricting a table to a smaller set of keys preserves the smaller table law. -/
theorem bitProb_restrict [DecidableEq I] (p : ℝ) {U A : Finset I} (hA : A ⊆ U)
    (P : Finset I → Prop) : bitProb p U (fun r => P (r ∩ A)) = bitProb p A P := by
  simpa only [and_true, bitProb_true, mul_one] using
    (bitProb_inter_restrict p hA P (fun _ => True))

end

end Torus138
