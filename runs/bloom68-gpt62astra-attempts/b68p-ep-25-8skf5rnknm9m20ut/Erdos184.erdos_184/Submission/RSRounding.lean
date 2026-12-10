import Submission.Interfaces

/-! Simultaneous one-sided rounding for a finite collection of nonnegative row weights. -/
namespace EG184.RS
open Finset

private def fractional {α : Type*} (Z : Finset α) (a : α → ℚ) :=
  Z.filter fun x => 0 < a x ∧ a x < 4

/-- Follow a linear dependence to the first face of the box hit by the moving
coefficients. This preserves the entire vector sum and fixes a new coefficient. -/
private theorem pivot {α δ : Type*} [Fintype δ] (Z : Finset α) (w : α → δ → ℚ)
    (a : α → ℚ) (ha : ∀ x ∈ Z, 0 ≤ a x ∧ a x ≤ 4)
    (hlarge : Fintype.card δ < (fractional Z a).card) :
    ∃ b : α → ℚ, (∀ x ∈ Z, 0 ≤ b x ∧ b x ≤ 4) ∧
      (∑ x ∈ Z, b x • w x) = (∑ x ∈ Z, a x • w x) ∧ fractional Z b ⊂ fractional Z a := by
  classical
  let S := fractional Z a
  have hSZ : S ⊆ Z := filter_subset ..
  have hdep : ¬LinearIndepOn ℚ w (S : Set α) := by
    intro hi
    change LinearIndependent ℚ (fun i : ↥S => w i.val) at hi
    have hdim := LinearIndependent.fintype_card_le_finrank hi
    exact hlarge.not_ge (by simpa only [Fintype.card_coe, Module.finrank_pi] using hdim)
  obtain ⟨c, hrel, x₀, hx₀, hc₀⟩ := not_linearIndepOn_finset_iff.mp hdep
  let G := S.filter fun x => c x ≠ 0
  let step (x : α) := if 0 < c x then (4 - a x) / c x else -a x / c x
  obtain ⟨z, hz, hmin⟩ := G.exists_min_image step ⟨x₀, mem_filter.mpr ⟨hx₀, hc₀⟩⟩
  have face (x) (hx : x ∈ G) :
      step x * c x = if 0 < c x then 4 - a x else -a x := by
    have hn := (mem_filter.mp hx).2
    by_cases h : 0 < c x <;> simp [step, h, hn]
  obtain ⟨hzS, hcz⟩ := mem_filter.mp hz
  obtain ⟨_, hz₀, hz₄⟩ := mem_filter.mp hzS
  have hpos : 0 < step z := by
    by_cases h : 0 < c z
    · simpa only [step, if_pos h] using div_pos (sub_pos.mpr hz₄) h
    · simpa only [step, if_neg h] using div_pos_of_neg_of_neg (neg_neg_of_pos hz₀)
        (lt_of_le_of_ne (le_of_not_gt h) hcz)
  let d (x : α) := if x ∈ S then c x else 0
  let b (x : α) := a x + step z * d x
  have hb (x) (hx : x ∈ Z) : 0 ≤ b x ∧ b x ≤ 4 := by
    obtain ⟨hlo, hhi⟩ := ha x hx
    by_cases hxS : x ∈ S
    · by_cases hc : c x = 0
      · simpa [b, d, hxS, hc] using ha x hx
      · have hxG : x ∈ G := mem_filter.mpr ⟨hxS, hc⟩
        have hf := face x hxG
        simp only [b, d, if_pos hxS]
        by_cases h : 0 < c x
        · rw [if_pos h] at hf
          have hu := mul_le_mul_of_nonneg_right (hmin x hxG) h.le
          have hl := mul_nonneg hpos.le h.le
          constructor <;> linarith
        · rw [if_neg h] at hf
          have hl := mul_le_mul_of_nonpos_right (hmin x hxG) (le_of_not_gt h)
          have hu := mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_not_gt h)
          constructor <;> linarith
    · simpa [b, d, hxS] using ha x hx
  have hd : (∑ x ∈ Z, d x • w x) = 0 := calc
    _ = ∑ x ∈ S, d x • w x := (sum_subset hSZ (fun x _ hx => by simp [d, hx])).symm
    _ = ∑ x ∈ S, c x • w x := sum_congr rfl fun x hx => by simp [d, hx]
    _ = 0 := hrel
  have hsub : fractional Z b ⊆ S := by
    intro x hx
    by_contra hn
    have heq : b x = a x := by simp [b, d, hn]
    exact hn (mem_filter.mpr (by simpa only [heq] using mem_filter.mp hx))
  refine ⟨b, hb, ?_, (ssubset_iff_of_subset hsub).mpr ⟨z, hzS, ?_⟩⟩
  · simp only [b, add_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum, hd, smul_zero, add_zero]
  · intro h
    obtain ⟨_, h₀, h₄⟩ := mem_filter.mp h
    have hf := face z hz
    simp only [b, d, if_pos hzS] at h₀ h₄
    split at hf <;> linarith

private theorem float {α δ : Type*} [Fintype δ] (Z : Finset α) (w : α → δ → ℚ)
    (a : α → ℚ) (ha : ∀ x ∈ Z, 0 ≤ a x ∧ a x ≤ 4) :
    ∃ b : α → ℚ, (∀ x ∈ Z, 0 ≤ b x ∧ b x ≤ 4) ∧
      (∑ x ∈ Z, b x • w x) = (∑ x ∈ Z, a x • w x) ∧ (fractional Z b).card ≤ Fintype.card δ := by
  by_cases h : (fractional Z a).card ≤ Fintype.card δ
  · exact ⟨a, ha, rfl, h⟩
  · obtain ⟨b, hb, he, hs⟩ := pivot Z w a ha (lt_of_not_ge h)
    obtain ⟨b', hb', he', hs'⟩ := float Z w b hb
    exact ⟨b', hb', he'.trans he, hs'⟩
termination_by (fractional Z a).card
decreasing_by exact card_lt_card hs

/-- Thin to a quarter of each budget, losing at most `J.card + 1` vertices
relative to a quarter of the total size. The extra coordinate tracks size. -/
theorem thin {α ρ : Type*} (Z : Finset α) (J : Finset ρ) (v : ρ → α → ℕ) :
    ∃ A ⊆ Z, Z.card ≤ 4 * A.card + 4 * (J.card + 1) ∧
      ∀ q ∈ J, 4 * (∑ x ∈ A, v q x) ≤ ∑ x ∈ Z, v q x := by
  classical
  let w (x : α) : Option ↥J → ℚ
    | none => 1
    | some q => v q.val x
  obtain ⟨a, ha, he, hfrac⟩ := float Z w (fun _ => 1) (fun _ _ => by norm_num)
  let A := Z.filter fun x => a x = 4
  let T := Z.filter fun x => 0 < a x
  have hAZ : A ⊆ Z := filter_subset ..
  have hT : T ⊆ A ∪ fractional Z a := by
    intro x hx
    obtain ⟨hxZ, hp⟩ := mem_filter.mp hx
    by_cases h : a x = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hxZ, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxZ, hp, lt_of_le_of_ne (ha x hxZ).2 h⟩)
  have hsize : (∑ x ∈ Z, a x) = Z.card := by
    simpa [Finset.sum_apply, w] using congrFun he none
  have hm : (Z.card : ℚ) ≤ 4 * T.card := calc
    _ = ∑ x ∈ Z, a x := hsize.symm
    _ = ∑ x ∈ T, a x := (sum_subset (filter_subset ..) (fun x hx hn => by
      have hl : ¬0 < a x := fun hp => hn (mem_filter.mpr ⟨hx, hp⟩)
      exact le_antisymm (le_of_not_gt hl) (ha x hx).1)).symm
    _ ≤ ∑ _x ∈ T, (4 : ℚ) := sum_le_sum fun x hx => (ha x (mem_filter.mp hx).1).2
    _ = _ := by simp [mul_comm]
  have hm' : Z.card ≤ 4 * T.card := by exact_mod_cast hm
  have hc := (card_le_card hT).trans (card_union_le ..)
  simp only [Fintype.card_option, Fintype.card_coe] at hfrac
  refine ⟨A, hAZ, by omega, ?_⟩
  intro q hq
  have hrow : (∑ x ∈ Z, a x * (v q x : ℚ)) = ∑ x ∈ Z, (v q x : ℚ) := by
    simpa [Finset.sum_apply, w] using congrFun he (some ⟨q, hq⟩)
  have hr : 4 * (∑ x ∈ A, (v q x : ℚ)) ≤ ∑ x ∈ Z, (v q x : ℚ) := calc
    _ = ∑ x ∈ A, a x * (v q x : ℚ) := by
      rw [mul_sum]; exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ ∑ x ∈ Z, a x * (v q x : ℚ) := sum_le_sum_of_subset_of_nonneg hAZ
      fun x hx _ => mul_nonneg (ha x hx).1 (Nat.cast_nonneg _)
    _ = _ := hrow
  exact_mod_cast hr

end EG184.RS
