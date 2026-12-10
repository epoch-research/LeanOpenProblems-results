import Submission.E713.PartialLatinSelect

/-! Completion from an unpadded all-triples density at a common positive real scale. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
open RowRounding PartialRows

/-- The padded alphabet obeys the same two size bounds as the two original alphabets. -/
theorem plAlphabet_size {C S : Type*} [Fintype C] [Fintype S] {a b : ℝ}
    (hc : sz C ∈ Set.Icc a b) (hs : sz S ∈ Set.Icc a b) :
    sz (PLAlphabet C S) ∈ Set.Icc a b := by
  simpa only [sz, PLAlphabet, Fintype.card_fin, Nat.cast_max] using
    (show max (sz C) (sz S) ∈ Set.Icc a b from
      ⟨hc.1.trans (le_max_left _ _), max_le hc.2 hs.2⟩)

/-- Explicit estimate: unpadded relative size/test error `ε ≤ δ²/160` suffices.
No lower bound on the finite sizes, beyond nonemptiness, is needed. -/
theorem partialLatinCompleteQuant {R C S : Type*} [Fintype R] [Fintype C] [Fintype S]
    [Nonempty R] [Nonempty C] (L : R → C → Option S) {d δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo 0 (1/10)) (hε : ε ∈ Set.Icc 0 (δ^2/160))
    (hd : 0 < d) (hL : PLatin L)
    (hr : sz R ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hc : sz C ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hs : sz S ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hp : (1-ε)*sz R^2*sz C ≤ (plPassCount L : ℝ)) : Nonempty (PLCompletion L δ) := by
  let X := PLAlphabet C S
  let : Nonempty X := alphabet_nonempty C S
  let t := δ/4
  have ht : 0 < t := div_pos hδ.1 (by norm_num)
  have ht' : t < 1/10 := by dsimp [t]; linarith only [hδ.2]
  have hsq : δ^2 ≤ δ := by
    nlinarith only [mul_nonneg hδ.1.le (by linarith only [hδ.2] : 0 ≤ 1-δ)]
  have h₄ : 4*ε ≤ t := by dsimp [t]; linarith only [hε.2, hsq, hδ.1]
  have h₅ : 5*ε ≤ t*t := by dsimp [t]; nlinarith only [hε.2, sq_nonneg δ]
  have he' : ε < 1/10 := by linarith only [h₄,ht']
  have hX : sz X ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) := plAlphabet_size hc hs
  have hC : sz C ≤ sz X := by
    simp only [sz, X, PLAlphabet, Fintype.card_fin, Nat.cast_le, le_max_left]
  have hdX : d ≤ 2*sz X := by
    have hh := mul_le_mul_of_nonneg_right (by linarith only [he'] : (1/2:ℝ) ≤ 1-ε) hd.le
    linarith only [hh,hX.1]
  have hscale := mul_le_mul_of_nonneg_left hdX hε.1
  have hx := (sz_pos X).le
  have h₄x := mul_le_mul_of_nonneg_right h₄ hx
  have hl : (1-t)*sz X ≤ sz R := by linarith only [hr.1, hX.2, hscale, h₄x]
  have hu : sz R ≤ (1+t)*sz X := by linarith only [hr.2, hX.1, hscale, h₄x]
  have hgap : sz X - sz C ≤ 4*ε*sz X := by linarith only [hc.1,hX.2,hscale]
  have hden : (1-t*t)*sz X ≤ (1-ε)*sz C := by
    linarith only [hgap, mul_le_mul_of_nonneg_left hC hε.1, mul_le_mul_of_nonneg_right h₅ hx]
  have hnum : (1-t*t)*(sz R^2*sz X) ≤ (plPassCount L : ℝ) := calc
    _ = sz R^2 * ((1-t*t)*sz X) := by ring
    _ ≤ sz R^2 * ((1-ε)*sz C) := mul_le_mul_of_nonneg_left hden (sq_nonneg _)
    _ = (1-ε)*sz R^2*sz C := by ring
    _ ≤ _ := hp
  have hm : av (fun r => av (bad L (sz X) r)) ≤ t*t := by
    rw [mean_bad]
    have hn := (le_div_iff₀ (mul_pos (sq_pos_of_pos (sz_pos R)) (sz_pos X))).mpr hnum
    linarith only [hn]
  have hh := complete_of_mean L hL ht ht' hl hu hm
  simpa only [show 4*t = δ by dsimp only [t]; ring] using hh

/-- For any target defect, complete a near-uniform partial Latin rectangle passing almost
all ordered triples. The tolerance is uniform over finite types and all positive scales. -/
theorem partialLatinComplete (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 (1/10)) :
    ∃ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) ∧
    ∀ (R C S : Type*) [Fintype R] [Fintype C] [Fintype S] [Nonempty R] [Nonempty C] [Nonempty S]
      (L : R → C → Option S) (d : ℝ), 0 < d → PLatin L →
      (Fintype.card R : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card C : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card S : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (1-ε)*(Fintype.card R : ℝ)^2*(Fintype.card C : ℝ) ≤ (plPassCount L : ℝ) →
      Nonempty (PLCompletion L δ) := by
  have hsq : δ^2 ≤ δ := by
    nlinarith only [mul_nonneg hδ.1.le (by linarith only [hδ.2] : 0 ≤ 1-δ)]
  have he : 0 < δ^2/160 := div_pos (sq_pos_of_pos hδ.1) (by norm_num)
  exact ⟨δ^2/160, ⟨he, by linarith only [hsq,hδ.2]⟩, fun _ _ _ _ _ _ _ _ _ L _ =>
    partialLatinCompleteQuant L hδ ⟨he.le, le_rfl⟩⟩

end
end E713.Latin
