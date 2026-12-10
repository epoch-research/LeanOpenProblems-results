import Submission.TorusTwoGroups

/-! # A fair bit table for two groups of actual words -/

namespace Torus138

open scoped Classical in
/-- Charge each distinct ordered word only once in each group, even when many indices
produce it. The resulting single table balances every index in either group. -/
theorem exists_balanced_pairTable {A C : Type*} {k : ℕ} (hk : 2 ≤ k)
    (S T : Finset A) (K : A → Fin k → C)
    (m n : ℕ) (ea eb : ℝ) (hea : 0 ≤ ea) (heb : 0 ≤ eb)
    (hcS : ∀ x : C, ((S.image K).filter (fun w => x ∈ wordKeys w)).card ≤ m)
    (hcT : ∀ x : C, ((T.image K).filter (fun w => x ∈ wordKeys w)).card ≤ n)
    (hA : ∀ a ∈ S, bitProb (1/2) (wordKeys (K a))
      (fun r => ¬ Balanced (fun t => K a t ∈ r)) ≤ ea)
    (hB : ∀ a ∈ T, bitProb (1/2) (wordKeys (K a))
      (fun r => ¬ Balanced (fun t => K a t ∈ r)) ≤ eb)
    (hbudget : (m : ℝ) * ea + (n : ℝ) * eb ≤ 1 / (4 * (k : ℝ))) :
    ∃ b : Finset C, ∀ a ∈ S ∪ T, Balanced (fun t => K a t ∈ b) := by
  let bad (w : Fin k → C) (r : Finset C) := ¬ Balanced (fun t => w t ∈ r)
  have tail (U : Finset A) (e : ℝ)
      (hu : ∀ a ∈ U, bitProb (1/2) (wordKeys (K a)) (bad (K a)) ≤ e) :
      ∀ w ∈ U.image K, bitProb (1/2) (wordKeys w) (bad w) ≤ e := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact hu a ha
  obtain ⟨b, hS, hT⟩ := exists_avoid_two_groups hk (p := 1/2) (by norm_num) (by norm_num)
    (S.image K) (T.image K) id id bad bad m n ea eb hea heb hcS hcT
    (tail S ea hA) (tail T eb hB) hbudget
  refine ⟨b, fun a ha => ?_⟩
  have h : ¬ bad (K a) (b ∩ wordKeys (K a)) := by
    rcases Finset.mem_union.mp ha with h | h
    · exact hS (K a) (Finset.mem_image_of_mem K h)
    · exact hT (K a) (Finset.mem_image_of_mem K h)
  simpa only [bad, not_not, Finset.mem_inter, mem_wordKeys_apply, and_true] using h

end Torus138
