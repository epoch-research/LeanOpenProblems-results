import Submission.ColoredLift.ChosenColors
import Submission.ColoredLift.RainbowForest

/-!
# The selected-color / short-fresh-edge split

Use the global rainbow forest search certificate. All edges of selected colors
are sent to the chosen-color cleanup. Every remaining edge is charged to one
of at most `ell - 3` possible ancestor gaps at a non-root vertex.
-/

namespace LongRainbow.RainbowForest

open SimpleGraph ColoredLift

variable {A B : Type*} [Fintype A] {H : SimpleGraph A} {c : Sym2 A → B}
    (F : RainbowForest H c)

/-- All colors appearing on non-root parent edges, globally across the forest. -/
noncomputable def selectedColors : Finset B := by
  classical
  exact F.nonroots.image (fun v => c s(v, F.parent v))

lemma card_selectedColors_le : F.selectedColors.card ≤ Fintype.card A - 1 := by
  classical
  exact Finset.card_image_le.trans F.card_nonroots_le

lemma fresh_iff_not_selected (e : Sym2 A) : F.Fresh e ↔ c e ∉ F.selectedColors := by
  classical
  constructor
  · intro hf he
    obtain ⟨v, hv, hc⟩ := Finset.mem_image.mp he
    exact hf v (F.mem_nonroots.mp hv) hc.symm
  · intro hn v hv hc
    exact hn (Finset.mem_image.mpr ⟨v, F.mem_nonroots.mpr hv, hc.symm⟩)

lemma fresh_of_mem_residual {e : Sym2 A}
    (he : e ∈ (H \ restrictColors H c F.selectedColors).edgeSet) : F.Fresh e := by
  apply (F.fresh_iff_not_selected e).mpr
  have hh : e ∈ H.edgeSet ∧ ¬ (e ∈ H.edgeSet ∧ c e ∈ F.selectedColors) := by
    simpa only [edgeSet_sdiff, Set.mem_sdiff, mem_edgeSet_restrictColors] using he
  exact fun hs => hh.2 ⟨hh.1, hs⟩

open scoped Classical in
/-- Sharp fresh-edge count, with all selected-color edges removed globally. -/
theorem residual_card_le {ell : ℕ}
    (hno : ∀ n, ell ≤ n → ¬ RainbowCycle H c n)
    (hcomp : ∀ u v, H.Adj u v → F.Fresh s(u, v) →
      F.Ancestor u v ∨ F.Ancestor v u) :
    (H \ restrictColors H c F.selectedColors).edgeFinset.card ≤
      (ell - 3) * F.nonroots.card := by
  classical
  let T : Finset (Sym2 A) :=
    (F.nonroots ×ˢ Finset.range (ell - 3)).image
      (fun (vi : A × ℕ) => s(vi.1, F.parent^[vi.2 + 2] vi.1))
  have hshort : ∀ {a v : A}, H.Adj a v → F.Fresh s(a, v) →
      F.Ancestor a v → s(a, v) ∈ T := by
    intro a v ha hf hanc
    have hg := F.fresh_ancestor_gap ha hf hanc
    have hl := F.fresh_ancestor_gap_lt hno ha hf hanc
    have he := F.iterate_depth_sub_of_ancestor hanc
    have hv : v ∈ F.nonroots := F.mem_nonroots.mpr (by omega)
    apply Finset.mem_image.mpr
    refine ⟨(v, F.depth v - F.depth a - 2), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr (by omega)⟩
    · dsimp only
      rw [show F.depth v - F.depth a - 2 + 2 = F.depth v - F.depth a by omega,
        he, Sym2.eq_swap]
  have hcover : (H \ restrictColors H c F.selectedColors).edgeFinset ⊆ T := by
    intro e he
    have he' := mem_edgeFinset.mp he
    have hf := F.fresh_of_mem_residual he'
    induction e using Sym2.ind with
    | _ a v =>
      have ha : H.Adj a v := he'.1
      rcases hcomp a v ha hf with hav | hva
      · exact hshort ha hf hav
      · have hf' : F.Fresh s(v, a) := by simpa only [Sym2.eq_swap] using hf
        simpa only [Sym2.eq_swap] using hshort ha.symm hf' hva
  calc
    (H \ restrictColors H c F.selectedColors).edgeFinset.card ≤ T.card :=
      Finset.card_le_card hcover
    _ ≤ (F.nonroots ×ˢ Finset.range (ell - 3)).card := Finset.card_image_le
    _ = (ell - 3) * F.nonroots.card := by simp [Nat.mul_comm]

end LongRainbow.RainbowForest

namespace ColoredLift

open SimpleGraph LongRainbow

variable {A B : Type*} [Fintype A]

open scoped Classical in
/-- The search split without needing to expose its forest witness. -/
theorem exists_selectedColors_residual_le (H : SimpleGraph A) (c : Sym2 A → B)
    {ell : ℕ} (hno : ∀ n, ell ≤ n → ¬ RainbowCycle H c n) :
    ∃ S : Finset B, S.card ≤ Fintype.card A - 1 ∧
      (H \ restrictColors H c S).edgeFinset.card ≤ (ell - 3) * (Fintype.card A - 1) := by
  obtain ⟨F, hF⟩ := RainbowForest.exists_search_certificate (G := H) (c := c)
  exact ⟨F.selectedColors, F.card_selectedColors_le,
    (F.residual_card_le hno hF).trans (Nat.mul_le_mul_left _ F.card_nonroots_le)⟩

end ColoredLift
