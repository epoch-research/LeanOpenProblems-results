import Submission.E101.Field.PeriodsCamera

/-! # Countable public-field rank tests

For finite lists it suffices to enumerate indices of a spanning sublist and
public coefficients. A uniform bound on *all* finite lists gives genuine
finite dimensionality, not just an inequality for natural-valued `finrank`
(which would also hold for an infinite-dimensional space).
-/
namespace E101.Periods
open MeasureTheory Module Submodule
noncomputable section
variable {I Ω : Type*} {K : Subfield ℝ}

def Spanned (K : Subfield ℝ) (r : ℕ) (X : I → Col) : Prop := ∃ m ≤ r, ∃ b : Fin m → I,
  ∀ i, ∃ c : Fin m → K, ∑ j, c j • X (b j) = X i

theorem spanned_iff (r : ℕ) (X : I → Col) : Spanned K r X ↔
    FiniteDimensional K (NameSpan K X) ∧ finrank K (NameSpan K X) ≤ r := by
  constructor
  · rintro ⟨m,hm,b,h⟩
    have he : NameSpan K X = span K (Set.range (X ∘ b)) := le_antisymm (span_le.mpr
      (Set.range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun K).mpr (h i))) (span_mono (Set.range_comp_subset_range ..))
    rw [he]; exact ⟨Module.Finite.span_of_finite K (Set.finite_range _), (finrank_range_le_card _).trans (by simpa using hm)⟩
  · rintro ⟨hf,hr⟩
    obtain ⟨f,hmem,he,_⟩ := exists_fun_fin_finrank_span_eq K (Set.range X)
    choose b hb using hmem
    refine ⟨_,hr,b,fun i => (mem_span_range_iff_exists_fun K (v := X ∘ b)).mp ?_⟩
    rw [show X ∘ b = f from funext hb, he]; exact subset_span ⟨i,rfl⟩

theorem measurable_spanned [Countable I] [Countable K] [MeasurableSpace Ω] (r : ℕ) {X : Ω → I → Col}
    (hX : ∀ i, Measurable fun ω => X ω i) : Measurable fun ω => Spanned K r (X ω) := by
  refine .exists fun m => measurable_const.and (.exists fun b => .forall fun i => .exists fun c => ?_)
  refine Measurable.eq ?_ (hX i)
  exact Finset.measurable_sum _ fun j _ => (hX _).const_smul ((c j : K) : ℝ)

theorem finite_of_lists {r : ℕ} (X : I → Col) (H : ∀ n (b : Fin n → I), finrank K (NameSpan K (X ∘ b)) ≤ r) :
    FiniteDimensional K (NameSpan K X) ∧ finrank K (NameSpan K X) ≤ r := by
  obtain ⟨κ,b,_,he,li⟩ := exists_linearIndependent' K X
  cases finite_or_infinite κ with
  | inl h =>
    let _ := Fintype.ofFinite κ
    let e := (Fintype.equivFin κ).symm
    have hf : FiniteDimensional K (NameSpan K X) := by unfold NameSpan; rw [← he]; exact Module.Finite.span_of_finite _ (Set.finite_range _)
    refine ⟨hf,?_⟩
    have h := H _ (b ∘ e)
    change finrank K (span K (Set.range ((X ∘ b) ∘ e))) ≤ r at h
    rwa [e.surjective.range_comp,he] at h
  | inr h =>
    let e : Fin (r+1) → κ := (Infinite.natEmbedding κ) ∘ Fin.val
    have hi := li.comp e ((Infinite.natEmbedding κ).injective.comp Fin.val_injective)
    have hr := H _ (b ∘ e)
    change finrank K (span K (Set.range ((X ∘ b) ∘ e))) ≤ r at hr
    rw [finrank_span_eq_card hi,Fintype.card_fin] at hr; omega

end
end E101.Periods
