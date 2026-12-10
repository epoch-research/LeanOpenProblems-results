import Submission.RunDiagram

/-! Transfer pair caps and whole-run exception bounds from the original row masks
 to their disjoint-union diagram. -/
namespace Erdos104.RunSidon
open Finset RunExits

open Classical in
/-- Restrict all three cyclic pair-fiber bounds to a submask of the same row. -/
theorem caps_on {E A B C : Type*} (R : Row E A B C) {d : ℕ} (hd : R.Caps d)
    {M : Finset E} (hM : M ⊆ R.root) :
    PairCap M R.a R.b d ∧ PairCap M R.b R.c d ∧ PairCap M R.c R.a d :=
  ⟨fun i j => (card_le_card (filter_subset_filter _ hM)).trans (hd.1 i j),
   fun i j => (card_le_card (filter_subset_filter _ hM)).trans (hd.2.1 i j),
   fun i j => (card_le_card (filter_subset_filter _ hM)).trans (hd.2.2 i j)⟩

private theorem reaches_subset {E A B C : Type*} (R : Row E A B C) (hs : R.Strict)
    {M U : Finset E} (hM : M ⊆ R.root) (hr : R.reaches M U) : U ⊆ M := by
  induction hr with
  | refl => exact Subset.rfl
  | tail _ hcut ih => exact (hs (ih.trans hM) hcut).le.trans ih

variable {T : Type*} {E A B C : T → Type*} (R : ∀ t, Row (E t) (A t) (B t) (C t))
    (hs : ∀ t, (R t).Strict)

theorem caps_diagram {d : ℕ} (hc : ∀ t, (R t).Caps d) :
    ∀ x, ((diagram R hs).p x).Caps d := by
  classical
  rintro ⟨t, M⟩
  obtain ⟨hab, hbc, hca⟩ := caps_on (R t) (hc t) M.property
  exact actual_caps hab hbc hca

/-- A run stays in its starting row and projects to a path of actual cuts there. -/
theorem run_reaches {η : ℝ} {t : T} {M : {M : Finset (E t) // M ⊆ (R t).root}}
    {y : Node R} (hr : (diagram R hs).Run η ⟨t, M⟩ y) :
    ∃ U : {U : Finset (E t) // U ⊆ (R t).root}, y = ⟨t, U⟩ ∧ (R t).reaches M U := by
  induction hr with
  | refl => exact ⟨M, rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    cases hstep.1 with
    | mk hcut => exact ⟨_, rfl, Relation.ReflTransGen.tail hV hcut⟩

private theorem exception_budget {h m n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hh : 1 / γ ≤ h)
    (hm : h * m ≤ n ^ 2) : (m : ℝ) ≤ γ * (n : ℝ) ^ 2 := by
  have hc : 1 ≤ γ * (h : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp hh
  calc
    (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
    _ ≤ (γ * (h : ℝ)) * m := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = γ * ((h : ℝ) * m) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hγ.le

/-- Spend the exception bound once, comparing the start and end of the entire run
 in the original row, regardless of the number of cuts. -/
theorem cumulative_of_exceptions {d : ℕ} (hc : ∀ t, (R t).Caps d)
    (hExcept : ∀ h : ℕ, ∃ N : ℕ, ∀ (t : T) (M U : Finset (E t)),
      M ⊆ (R t).root → N ≤ (R t).width M → (R t).reaches M U →
      h * ((R t).exceptional M U).card ≤ ((R t).width M)^2) :
    ∀ η : ℝ, (diagram R hs).Cumulative d η := by
  classical
  intro η γ hγ
  obtain ⟨h, hh⟩ := exists_nat_ge (1 / γ)
  obtain ⟨N, hN⟩ := hExcept h
  refine ⟨N, ?_⟩
  rintro ⟨t, M⟩ y hsize hrun _
  obtain ⟨U, rfl, hU⟩ := run_reaches R hs hrun
  have hsub := reaches_subset (R t) (hs t) M.property hU
  obtain ⟨hab, hbc, hca⟩ := caps_on (R t) (hc t) M.property
  exact actual_loss hsub hab hbc hca (exception_budget hγ hh (hN t M U M.property hsize hU))

end Erdos104.RunSidon
