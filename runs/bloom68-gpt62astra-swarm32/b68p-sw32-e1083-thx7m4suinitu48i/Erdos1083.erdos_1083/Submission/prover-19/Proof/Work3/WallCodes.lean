import Submission.Proof.Work3.TraceCombined

/-! # Strict sign codes on wall-dependent finite samples -/

noncomputable section
open Finset MvPolynomial Set
open scoped Classical

namespace Erdos1083.TraceCells

abbrev Pnt (h : ℕ) := Fin h → ℝ
abbrev Poly (h : ℕ) := MvPolynomial (Fin h) ℝ

/-- The same convention as `HamCut.Partition.StrictSide`. -/
def StrictSide : Bool → ℝ → Prop
  | false, z => z < 0
  | true, z => 0 < z

/-- A strict sign cell, not necessarily connected. -/
def InSignCell {h t : ℕ} (F : Fin t → Poly h) (s : Fin t → Bool) (x : Pnt h) : Prop :=
  ∀ i, StrictSide (s i) (eval x (F i))

def code {h t : ℕ} (F : Fin t → Poly h) (x : Pnt h) (i : Fin t) : Bool :=
  decide (0 < eval x (F i))

theorem inSignCell_iff {h t : ℕ} (F : Fin t → Poly h) (s : Fin t → Bool) (x : Pnt h) :
    InSignCell F s x ↔ eval x (∏ i, F i) ≠ 0 ∧ s = code F x := by
  rw [map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  have hb (b : Bool) (z : ℝ) : StrictSide b z ↔ z ≠ 0 ∧ b = decide (0 < z) := by
    cases b <;> simp [StrictSide] <;> grind
  simp [InSignCell,hb,code,funext_iff,forall_and]

private lemma sign_of_same_component {h t : ℕ} (F : Fin t → Poly h) (x y : Pnt h)
    (hx : eval x (∏ j, F j) ≠ 0) (hy : eval y (∏ j, F j) ≠ 0)
    (hxy : connectedComponentIn {z | eval z (∏ j, F j) ≠ 0} x =
      connectedComponentIn {z | eval z (∏ j, F j) ≠ 0} y) : code F x = code F y := by
  let U := {z | eval z (∏ j, F j) ≠ 0}
  let V := connectedComponentIn U x
  have h₁ : x ∈ V := mem_connectedComponentIn hx
  have h₂ : y ∈ V := by
    change y ∈ connectedComponentIn {z | eval z (∏ j, F j) ≠ 0} x
    rw [hxy]; exact mem_connectedComponentIn hy
  funext i
  have hf (z) (hz : z ∈ V) : eval z (F i) ≠ 0 := by
    have hz' := connectedComponentIn_subset _ _ hz
    change eval z (∏ j, F j) ≠ 0 at hz'
    rw [map_prod, Finset.prod_ne_zero_iff] at hz'
    exact hz' i (Finset.mem_univ _)
  let a (z : Pnt h) := eval z (F i)
  have ha : Continuous a := (F i).continuous_eval
  rcases IsPreconnected.subset_or_subset (isOpen_lt continuous_const ha)
    (isOpen_lt ha continuous_const) (show Disjoint {w | 0 < a w} {w | a w < 0} by
      apply Set.disjoint_left.mpr; intro w hp hn; exact lt_asymm (show 0 < a w from hp) hn)
    (show V ⊆ _ by intro w hw; rcases (hf _ hw).lt_or_gt with hw'|hw'; exact Or.inr hw'; exact Or.inl hw')
    isPreconnected_connectedComponentIn with hp | hn
  · simp only [code, show (0 < eval x (F i)) from hp h₁, show (0 < eval y (F i)) from hp h₂]
  · simp only [code, show ¬(0 < eval x (F i)) from (hn h₁ : a x < 0).not_gt,
      show ¬(0 < eval y (F i)) from (hn h₂ : a y < 0).not_gt]

/-- The visited code count is no larger than the visited nonzero-component count. -/
theorem card_codes_le_regions {h t : ℕ} (F : Fin t → Poly h) (E : Finset (Pnt h))
    (hE : ∀ x ∈ E, eval x (∏ i, F i) ≠ 0) :
    (E.image (code F)).card ≤
      (E.image (connectedComponentIn {z | eval z (∏ i, F i) ≠ 0})).card := by
  classical
  let f := connectedComponentIn {z | eval z (∏ i, F i) ≠ 0}
  obtain ⟨T,hT,hI,hEq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := code F)
    (E : Set (Pnt h)) (E.image (code F)) (by simp [Set.SurjOn])
  rw [←hEq, Finset.card_image_of_injOn hI]
  apply Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_image_of_mem _ (hT hx))
  exact fun _ hx _ hy he => hI hx hy (sign_of_same_component _ _ _ (hE _ (hT hx)) (hE _ (hT hy)) he)

/-- Sign-pattern version of the wall-crossing theorem. -/
theorem wall_codes (h j D : ℕ) (H : ∀ l, l ≤ j → Trace.AmbientBound l) :
    ∃ C : ℕ, ∀ (t : ℕ) (F : Fin t → Poly h) (E : Finset (Pnt h)), Trace.WallDep E j D →
      (∀ x ∈ E, eval x (∏ i, F i) ≠ 0) → (E.image (code F)).card ≤ C*((∏ i, F i).totalDegree+1)^j := by
  obtain ⟨C,hC⟩ := Trace.wall_component_image h j D H
  exact ⟨C, fun _ F E hd he => (card_codes_le_regions _ _ he).trans (hC E _ hd he)⟩

end Erdos1083.TraceCells
