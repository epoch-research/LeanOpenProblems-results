import Submission.TorusTwoGroups

/-! # A sparse flip table for a fixed baseline -/

namespace Torus138

open scoped Classical in
/-- Use one flip table on the fine keys. The first group is charged once per index in
`S ∪ T`; in `U` only distinct joint words through a fine key count against its budget.
The joint word retains both the baseline lookup and the flip lookup. -/
theorem exists_sparse_pairTable {A C F : Type*} {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S T U : Finset A) (K : A → Fin k → C) (J : A → Fin k → F) (B : Finset C)
    (m n : ℕ) (e f : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hcST : (S ∪ T).card ≤ m)
    (hcU : ∀ x : F, ((U.image (fun a t => (K a t, J a t))).filter
      (fun w => x ∈ wordKeys (fun t => (w t).2))).card ≤ n)
    (hST : ∀ a ∈ S ∪ T, bitProb p (wordKeys (J a))
      (MonoFlip (J a) (fun t => K a t ∈ B)) ≤ e)
    (hU : ∀ a ∈ U, bitProb p (wordKeys (J a))
      (MonoFlip (J a) (fun t => K a t ∈ B)) ≤ f)
    (hbudget : (m : ℝ) * e + (n : ℝ) * f ≤ 1 / (4 * (k : ℝ))) :
    ∃ r : Finset F, ∀ a ∈ (S ∪ T) ∪ U, ¬ MonoFlip (J a) (fun t => K a t ∈ B) r := by
  let pair (a : A) (t : Fin k) := (K a t, J a t)
  let fine (w : Fin k → C × F) (t : Fin k) := (w t).2
  let badST (a : A) := MonoFlip (J a) (fun t => K a t ∈ B)
  let badU (w : Fin k → C × F) := MonoFlip (fine w) (fun t => (w t).1 ∈ B)
  have tailU (w) (hw : w ∈ U.image pair) : bitProb p (wordKeys (fine w)) (badU w) ≤ f := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact hU a ha
  obtain ⟨r, h₀, h₁⟩ := exists_avoid_two_groups hk hp hp1 (S ∪ T) (U.image pair)
    J fine badST badU m n e f he hf (fun _ => (Finset.card_filter_le _ _).trans hcST)
    hcU hST tailU hbudget
  refine ⟨r, fun a ha => ?_⟩
  have avoid : ¬ MonoFlip (J a) (fun t => K a t ∈ B) (r ∩ wordKeys (J a)) := by
    rcases Finset.mem_union.mp ha with h | h
    · exact h₀ a h
    · exact h₁ (pair a) (Finset.mem_image_of_mem pair h)
  simpa only [MonoFlip, Finset.mem_inter, mem_wordKeys_apply, and_true] using avoid

/-- If the flip event is avoided, XOR of the baseline bit and the marked-key bit
cannot have a single color at all times. -/
theorem not_forall_same_xor {F : Type*} {k : ℕ} {w : Fin k → F} {P : Fin k → Prop}
    {r : Finset F} [DecidablePred P] [DecidableEq F] (hn : ¬ MonoFlip w P r) :
    ¬ ∃ b : Bool, ∀ t, (decide (P t) ^^ decide (w t ∈ r)) = b := by
  rintro ⟨b, hb⟩
  apply hn
  cases b
  · left; intro t
    by_cases ht : P t <;> simpa [ht] using hb t
  · right; intro t
    by_cases ht : P t <;> simpa [ht] using hb t

end Torus138
