import Submission.Proof.LinePack125Cover

/-! # A rich line on the original fitted owners

Count `(menu,line)` pairs, retaining the actual fit predicate in every fiber.
No distinctness of the menus or of their fitting target sets is assumed.
-/

namespace Erdos970.Research.LinePack125
open Finset

abbrev MenuFamily (ι : Type*) := ι → Menu

/-- The exact set of original owners both fitting this menu and on this line. -/
def support (X : OwnerBox) (B : Bank) (g : Glyph) (M : Menu) (ρ : ℚ) (L : Line) : Finset ℕ :=
  X.H.filter fun p => Fits B g M ρ p ∧ L.On X.a p

/-- Extract one line and one menu, with the multiplicative pigeonhole bound
(no loss to integer rounding). `X.H` may be any subfamily of original owners. -/
theorem rich_line {ι : Type*} {X : OwnerBox} {B : Bank} {g : Glyph} {b : (q : ℕ) → ZMod q}
    {I : Finset ι} {M : MenuFamily ι} {S Y : ℕ} {ρ W : ℚ} (h : Packing X B S ρ Y W)
    (hw : ∀ i ∈ I, Width B (M i) S) (hc : ∀ i ∈ I, Compatible X B g b (M i))
    (fits : ∀ p ∈ X.H, ∃ i ∈ I, Fits B g (M i) ρ p) (owners : X.H.Nonempty) :
    ∃ i ∈ I, ∃ L ∈ lineCover X B g (M i) ρ,
      X.H.card ≤ (I.card * lineBudget S ρ) * (support X B g (M i) ρ L).card := by
  classical
  let C : ι → Finset Line := fun i => lineCover X B g (M i) ρ
  let A := I.sigma C
  let J := fun t : Σ _ : ι, Line => support X B g (M t.1) ρ t.2
  have cap : A.card ≤ I.card * lineBudget S ρ := calc
    _ = ∑ i ∈ I, (C i).card := card_sigma _ _
    _ ≤ ∑ _i ∈ I, lineBudget S ρ := sum_le_sum fun i hi => (lineCover_spec h (hw i hi) (hc i hi)).1
    _ = _ := by simp
  have cover : X.H ⊆ A.biUnion J := by
    intro p hp
    obtain ⟨i, hi, hf⟩ := fits p hp
    obtain ⟨L, hL, he⟩ := (lineCover_spec h (hw i hi) (hc i hi)).2 p hp hf
    exact mem_biUnion.mpr ⟨⟨i,L⟩, mem_sigma.mpr ⟨hi, hL⟩, mem_filter.mpr ⟨hp, hf, he⟩⟩
  obtain ⟨p, hp⟩ := owners
  obtain ⟨t, ht, _⟩ := mem_biUnion.mp (cover hp)
  obtain ⟨w, hw', hmax⟩ := exists_max_image A (fun t => (J t).card) ⟨t, ht⟩
  obtain ⟨hi, hL⟩ := mem_sigma.mp hw'
  refine ⟨w.1, hi, w.2, hL, ?_⟩
  calc
    _ ≤ _ := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _t ∈ A, (J w).card := sum_le_sum hmax
    _ = A.card * (J w).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cap

end Erdos970.Research.LinePack125
