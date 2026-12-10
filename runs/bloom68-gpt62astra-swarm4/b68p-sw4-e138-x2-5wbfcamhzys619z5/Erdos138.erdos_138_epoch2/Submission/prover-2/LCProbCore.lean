import FormalConjecturesUtil

/-! # Choosing a table of bits by conditional expectation

The keys need not form a finite type. Only a finite union of supports matters.
All the estimates are in `ℚ`; there is no probability-space infrastructure.
-/

namespace LogCut

open Finset

/-- One of the Boolean choices is at most its convex average. -/
private theorem exists_bit_le_mix (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Bool → ℚ) :
    ∃ c, m c ≤ p * m true + (1-p) * m false := by
  by_cases h : m true ≤ m false
  · exact ⟨true, by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]⟩
  · exact ⟨false, by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr (le_of_not_ge h))]⟩

/-- Conditional expectation with arbitrary coefficients, for a common support. -/
private theorem exists_sum_on_support_le {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (s : Finset α) (g : ι → α → Bool → ℚ) (A : ι → ℚ)
    (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ f : α → Bool,
      (∑ i ∈ I, A i * ∏ a ∈ s, g i a (f a)) ≤
      ∑ i ∈ I, A i * ∏ a ∈ s, (p*g i a true + (1-p)*g i a false) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert a s ha ih =>
    let M (c : Bool) : ℚ := ∑ i ∈ I, (A i * g i a c) *
      ∏ x ∈ s, (p*g i x true + (1-p)*g i x false)
    obtain ⟨c,hc⟩ := exists_bit_le_mix p hp0 hp1 M
    obtain ⟨f,hf⟩ := ih (fun i => A i * g i a c)
    refine ⟨Function.update f a c, ?_⟩
    calc
      _ = ∑ i ∈ I, (A i * g i a c) * ∏ x ∈ s, g i x (f x) := by
        apply sum_congr rfl
        intro i _
        rw [prod_insert ha, Function.update_self, mul_assoc]
        congr 2
        apply prod_congr rfl
        intro x hx
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]
      _ ≤ M c := hf
      _ ≤ p * M true + (1-p) * M false := hc
      _ = _ := by
        simp only [M, mul_sum, ← sum_add_distrib, prod_insert ha]
        apply sum_congr rfl
        intro i _
        ring

/-- Boolean independent-table estimate: some table has sum of costs at most the
sum of the products of their one-key averages. Each cost may use its own support. -/
theorem exists_sum_prod_le_mean {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (K : ι → Finset α) (g : ι → α → Bool → ℚ)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ f : α → Bool,
      (∑ i ∈ I, ∏ a ∈ K i, g i a (f a)) ≤
      ∑ i ∈ I, ∏ a ∈ K i, (p*g i a true + (1-p)*g i a false) := by
  classical
  let s := I.biUnion K
  let G (i : ι) (a : α) (c : Bool) : ℚ := if a ∈ K i then g i a c else 1
  have hs {i : ι} (hi : i ∈ I) : K i ⊆ s := fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩
  obtain ⟨f, hf⟩ := exists_sum_on_support_le I s G (fun _ => 1) p hp0 hp1
  simp only [one_mul] at hf
  refine ⟨f, ?_⟩
  calc
    _ = ∑ i ∈ I, ∏ a ∈ s, G i a (f a) := by
      apply sum_congr rfl
      intro i hi
      rw [← prod_subset (hs hi) (f := fun a => G i a (f a)) (fun a _ hn => by simp [G, hn])]
      exact prod_congr rfl (fun a ha => by simp [G, ha])
    _ ≤ _ := hf
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← prod_subset (hs hi) (f := fun a => p*G i a true + (1-p)*G i a false)
        (fun a _ hn => by simp [G, hn])]
      exact prod_congr rfl (fun a ha => by simp [G, ha])

/-- Finite weighted union bound. Think of the product cost as at least one on
its bad event. An expectation budget strictly below one avoids every event. -/
theorem exists_bool_prod_lt_one {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (K : ι → Finset α) (g : ι → α → Bool → ℚ)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hg : ∀ i ∈ I, ∀ a ∈ K i, ∀ c, 0 ≤ g i a c)
    (h : (∑ i ∈ I, ∏ a ∈ K i, (p*g i a true + (1-p)*g i a false)) < 1) :
    ∃ f : α → Bool, ∀ i ∈ I, (∏ a ∈ K i, g i a (f a)) < 1 := by
  obtain ⟨f,hf⟩ := exists_sum_prod_le_mean I K g hp0 hp1
  refine ⟨f, fun i hi => lt_of_le_of_lt ?_ (lt_of_le_of_lt hf h)⟩
  exact single_le_sum (fun j hj => prod_nonneg (fun a ha => hg j hj a ha (f a))) hi

end LogCut
