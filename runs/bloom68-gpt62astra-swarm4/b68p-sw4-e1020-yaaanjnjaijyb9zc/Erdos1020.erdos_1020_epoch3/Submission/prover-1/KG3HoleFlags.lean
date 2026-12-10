import Submission.KG3Base

/-! # Ordered disjoint triples of slice elements

The allowed vertex set `s` will be either the complement of a single hole or the
full universe. We use unnormalized sums, so the two cases use the same flags.
-/
namespace K3Flags.Hole
open Finset
noncomputable section
variable {n r : ℕ}

/-- Three labeled, pairwise disjoint rows contained in the allowed vertex set. -/
def Valid (s : Finset (Fin n)) (A B C : Slice n r) : Prop :=
  A.val ⊆ s ∧ B.val ⊆ s ∧ C.val ⊆ s ∧
  Disjoint A.val B.val ∧ Disjoint A.val C.val ∧ Disjoint B.val C.val

open Classical in
def weight (s : Finset (Fin n)) (A B C : Slice n r) : ℝ := if Valid s A B C then 1 else 0

def flags (s : Finset (Fin n)) (f : Slice n r → Slice n r → Slice n r → ℝ) : ℝ :=
  ∑ A, ∑ B, ∑ C, weight s A B C * f A B C

/-- The indicator that none of the three rows was selected. -/
def missing (F : Finset (Finset (Fin n))) (A B C : Slice n r) : ℝ :=
  if A.val ∉ F ∧ B.val ∉ F ∧ C.val ∉ F then 1 else 0

lemma flags_congr (s : Finset (Fin n)) {f g : Slice n r → Slice n r → Slice n r → ℝ}
    (h : ∀ A B C, Valid s A B C → f A B C = g A B C) : flags s f = flags s g := by
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ sum_congr rfl fun C _ ↦ ?_
  by_cases hv : Valid s A B C
  · rw [h A B C hv]
  · simp [weight, hv]

lemma flags_missing_nonneg (s : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    0 ≤ flags s (missing (r := r) F) := by
  unfold flags
  refine sum_nonneg fun A _ ↦ sum_nonneg fun B _ ↦ sum_nonneg fun C _ ↦ ?_
  unfold weight missing
  positivity

lemma weight_swap₁₂ (s : Finset (Fin n)) (A B C : Slice n r) :
    weight s B A C = weight s A B C := by
  have h : Valid s B A C ↔ Valid s A B C := by
    unfold Valid
    rw [disjoint_comm (a := B.val) (b := A.val)]
    tauto
  by_cases hv : Valid s A B C
  · simp [weight, hv, h.mpr hv]
  · simp [weight, hv, mt h.mp hv]

lemma weight_swap₂₃ (s : Finset (Fin n)) (A B C : Slice n r) :
    weight s A C B = weight s A B C := by
  have h : Valid s A C B ↔ Valid s A B C := by
    unfold Valid
    rw [disjoint_comm (a := C.val) (b := B.val)]
    tauto
  by_cases hv : Valid s A B C
  · simp [weight, hv, h.mpr hv]
  · simp [weight, hv, mt h.mp hv]

lemma flags_swap₁₂ (s : Finset (Fin n)) (f : Slice n r → Slice n r → Slice n r → ℝ) :
    flags s (fun A B C ↦ f B A C) = flags s f := by
  unfold flags
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ sum_congr rfl fun C _ ↦ ?_
  rw [weight_swap₁₂ s A B C]

lemma flags_swap₂₃ (s : Finset (Fin n)) (f : Slice n r → Slice n r → Slice n r → ℝ) :
    flags s (fun A B C ↦ f A C B) = flags s f := by
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun C _ ↦ ?_
  rw [weight_swap₂₃ s A B C]

/-- Inclusion--exclusion for the all-missing event. The would-be triple term
vanishes precisely because the three rows form a matching. -/
lemma missing_eq (s : Finset (Fin n)) {F : Finset (Finset (Fin n))} (hn : NoThree F) :
    flags s (missing (r := r) F) = flags s (fun _ _ _ : Slice n r ↦ 1)
      - 3 * flags (r := r) s (fun A _ _ ↦ ind F A) +
        3 * flags (r := r) s (fun A B _ ↦ ind F A * ind F B) := by
  let x := ind (r := r) F
  have he := flags_congr (r := r) s (f := missing F)
    (g := fun A B C ↦ 1 - x A - x B - x C + x A * x B + x A * x C + x B * x C) (by
      intro A B C hv
      obtain ⟨_, _, _, hAB, hAC, hBC⟩ := hv
      by_cases hA : A.val ∈ F <;> by_cases hB : B.val ∈ F <;> by_cases hC : C.val ∈ F
      · exact (hn _ hA _ hB _ hC hAB hAC hBC).elim
      all_goals norm_num [missing, x, ind, hA, hB, hC])
  have eB := flags_swap₁₂ s (fun A _ _ ↦ x A)
  have eC := flags_swap₂₃ s (fun _ B _ ↦ x B)
  have eAC := flags_swap₂₃ s (fun A B _ ↦ x A * x B)
  have eBC := flags_swap₁₂ s (fun A _ C ↦ x A * x C)
  change _ = _ - 3 * flags s (fun A _ _ ↦ x A) + 3 * flags s (fun A B _ ↦ x A * x B)
  rw [he]
  calc
    _ = flags s (fun _ _ _ : Slice n r ↦ 1) - flags s (fun A _ _ ↦ x A) -
          flags s (fun _ B _ ↦ x B) - flags s (fun _ _ C ↦ x C) +
          flags s (fun A B _ ↦ x A * x B) + flags s (fun A _ C ↦ x A * x C) +
          flags s (fun _ B C ↦ x B * x C) := by
      simp only [flags, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    _ = _ := by rw [eC, eB, eBC, eAC]; ring

end
end K3Flags.Hole
