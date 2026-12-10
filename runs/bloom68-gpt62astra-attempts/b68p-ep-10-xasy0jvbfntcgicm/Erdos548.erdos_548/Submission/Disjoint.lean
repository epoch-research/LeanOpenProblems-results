import Submission.Prefix

/-! # Searching for two disjoint witnesses

In a random ordering of the available positions, search for a witness for `P` first.
After it is found, forget the prefix used in the search and search the suffix for `Q`.
The proof below writes the resulting waiting-time bound as a finite induction. -/

namespace E548

variable {V : Type*} [DecidableEq V]

/-- Subadditivity of the expected waiting time. If disjoint witnesses of `P` and `Q`
inside `S` suffice for `R S`, then the normalized bad prefix mass for `R` is at most
the sum of the two individual masses. -/
theorem risk_disjoint (W : Finset V) (P Q R : Finset V → Prop)
    (join : ∀ S ⊆ W, ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → P A → Q B → R S) :
    risk R W ≤ risk P W + risk Q W := by
  classical
  induction W using Finset.eraseInduction generalizing P R with
  | H W ih =>
    by_cases hP : P ∅
    · have hle : risk R W ≤ risk Q W := risk_antitone fun U hU hQ =>
        join U hU ∅ (Finset.empty_subset _) U (by rfl) (by simp) hP hQ
      linarith [risk_nonneg P W]
    · have hstep (z : V) (hz : z ∈ W) :
          risk (fun U => R (insert z U)) (W.erase z) ≤
            risk (fun U => P (insert z U)) (W.erase z) + risk Q (W.erase z) := by
        apply ih z hz
        intro S hS A hA B hB hAB hp hq
        obtain ⟨hSW, hzS⟩ := Finset.subset_erase.mp hS
        apply join (insert z S) (Finset.insert_subset hz hSW) (insert z A)
          (Finset.insert_subset_insert _ hA) B (hB.trans (Finset.subset_insert ..)) _ hp hq
        exact Finset.disjoint_insert_left.mpr ⟨fun h => hzS (hB h), hAB⟩
      have hs := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib] at hs
      have h₁ := risk_first R W
      have h₂ := risk_first P W
      have h₃ := risk_last Q W
      have hp₀ : miss (P ∅) = 1 := by simp [miss, hP]
      have hr₀ : miss (R ∅) ≤ 1 := by by_cases h : R ∅ <;> simp [miss, h]
      have hq₀ : 0 ≤ miss (Q W) := by by_cases h : Q W <;> simp [miss, h]
      apply (mul_le_mul_iff_right₀ (show 0 < (W.card : ℚ) + 1 by positivity)).mp
      rw [mul_add]
      linarith

end E548
