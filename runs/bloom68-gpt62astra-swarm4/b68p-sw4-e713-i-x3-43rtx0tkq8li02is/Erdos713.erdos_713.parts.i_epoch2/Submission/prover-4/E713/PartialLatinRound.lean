import Submission.E713.PartialLatinQuant
import Submission.E713.RowRound

/-! # Order rounding for partial Latin rectangles

`partialLatinComplete` supplies the completed permutation rows. `partialLatinRound`
gives a binary window for their exact degree, and `partialLatinRoundScale` gives an
arbitrarily narrow window around the original real scale. All density hypotheses
count ordered triples before any row removal, completion, or conditioning. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
open RowRounding PartialRows

/-- Apply the saturated permutation-row inverse directly to a completion. -/
theorem PLCompletion.roundQuant {R C S : Type*} [Fintype C] [Fintype S] [Nonempty C]
    {L : R → C → Option S} {δ η : ℝ} (P : PLCompletion L δ)
    (hδ : 0 ≤ δ) (hdη : δ ≤ η) (he : 0 < η) (het : η < 1/1000) (hsmall : 76*δ ≤ η^3) :
    ∃ k : ℕ, (1-10*η)*(1-δ)*sz (PLAlphabet C S) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ (1+10*η)*(1+δ)*sz (PLAlphabet C S) := by
  let : Nonempty P.T := P.nonempty.to_subtype
  let : Nonempty (PLAlphabet C S) := alphabet_nonempty C S
  exact roundRowsQuant P.σ hδ hdη he het hsmall P.lower P.upper P.coverage P.separation P.inter

/-- Fixed binary window for the exact padded degree `max |C| |S|`. -/
theorem partialLatinRound : ∃ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) ∧
    ∀ (R C S : Type*) [Fintype R] [Fintype C] [Fintype S] [Nonempty R] [Nonempty C] [Nonempty S]
      (L : R → C → Option S) (d : ℝ), 0 < d → PLatin L →
      (Fintype.card R : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card C : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card S : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (1-ε)*(Fintype.card R : ℝ)^2*(Fintype.card C : ℝ) ≤ (plPassCount L : ℝ) →
      BinWindow (max (Fintype.card C) (Fintype.card S)) := by
  let δ : ℝ := 1/10^18
  let η : ℝ := 1/10000
  obtain ⟨ε,hε,h⟩ := partialLatinComplete δ (by constructor <;> norm_num [δ])
  refine ⟨ε,hε,?_⟩
  intro R C S _ _ _ _ _ _ L d hd hL hr hc hs hp
  obtain ⟨P⟩ := h R C S L d hd hL hr hc hs hp
  obtain ⟨k,hl,hu⟩ := P.roundQuant (η := η) (by norm_num [δ]) (by norm_num [δ,η])
    (by norm_num [η]) (by norm_num [η]) (by norm_num [δ,η])
  have hn : 0 ≤ sz (PLAlphabet C S) := Nat.cast_nonneg _
  have hgrad : sz (PLAlphabet C S) = max (Fintype.card C) (Fintype.card S) := by
    simp only [sz, PLAlphabet, Fintype.card_fin]
  unfold BinWindow
  rw [← hgrad]
  exact ⟨k, (mul_le_mul_of_nonneg_right (by norm_num [δ,η] : (9:ℝ)/10 ≤ (1-10*η)*(1-δ)) hn).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by norm_num [δ,η] : (1+10*η)*(1+δ) ≤ (11:ℝ)/10) hn)⟩

/-- Quantitative inverse relative to `d` itself. This form can be used without
choosing any asymptotic sequences of row/column/symbol identifiers. -/
theorem partialLatinRoundQuant {R C S : Type*} [Fintype R] [Fintype C] [Fintype S]
    [Nonempty R] [Nonempty C] (L : R → C → Option S) {d η δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo 0 (1/10)) (hε : ε ∈ Set.Icc 0 (δ^2/160))
    (hdη : δ ≤ η) (he : 0 < η) (het : η < 1/1000) (hsmall : 76*δ ≤ η^3)
    (hd : 0 < d) (hL : PLatin L)
    (hr : sz R ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hc : sz C ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hs : sz S ∈ Set.Icc ((1-ε)*d) ((1+ε)*d))
    (hp : (1-ε)*sz R^2*sz C ≤ (plPassCount L : ℝ)) :
    ∃ k : ℕ, (1-10*η)*(1-δ)*(1-ε)*d ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+10*η)*(1+δ)*(1+ε)*d := by
  obtain ⟨P⟩ := partialLatinCompleteQuant L hδ hε hd hL hr hc hs hp
  obtain ⟨k,hl,hu⟩ := P.roundQuant hδ.1.le hdη he het hsmall
  have hX := plAlphabet_size hc hs
  have hnn : 0 ≤ (1-10*η)*(1-δ) :=
    mul_nonneg (by linarith only [het]) (by linarith only [hδ.2])
  have hnp : 0 ≤ (1+10*η)*(1+δ) :=
    mul_nonneg (by linarith only [he]) (by linarith only [hδ.1])
  refine ⟨k,?_,?_⟩
  · rw [mul_assoc _ (1-ε) d]
    exact (mul_le_mul_of_nonneg_left hX.1 hnn).trans hl
  · rw [mul_assoc _ (1+ε) d]
    exact hu.trans (mul_le_mul_of_nonneg_left hX.2 hnp)

private theorem scale_factors {η δ ε : ℝ} (he : 0 < η) (het : η < 1/1000)
    (hd : 0 ≤ δ) (hde : δ ≤ η) (ha : 0 ≤ ε) (hae : ε ≤ η) :
    1-12*η ≤ (1-10*η)*(1-δ)*(1-ε) ∧ (1+10*η)*(1+δ)*(1+ε) ≤ 1+14*η := by
  have hl : 1-11*η ≤ (1-10*η)*(1-δ) := by nlinarith only [hde, mul_nonneg he.le hd]
  have hu : (1+10*η)*(1+δ) ≤ 1+12*η := by
    nlinarith only [hde, mul_nonneg (by linarith only [het] : 0 ≤ 1-10*η) hd]
  constructor
  · have hh := mul_le_mul_of_nonneg_right hl (by linarith only [hae,het] : 0 ≤ 1-ε)
    nlinarith only [hh,hae,mul_nonneg he.le ha]
  · have hh := mul_le_mul_of_nonneg_right hu (by linarith only [ha] : 0 ≤ 1+ε)
    nlinarith only [hh,hae,mul_nonneg (by linarith only [het] : 0 ≤ 1-12*η) ha]

/-- Full shrinking-window version of order rounding at the scale of the input.
In particular, unpadded partial Latin rectangles with relative dimension and
ordered-triple errors tending to zero must have scale arbitrarily close to a power of two. -/
theorem partialLatinRoundScale (α : ℝ) (hα : α ∈ Set.Ioo 0 (1/10)) :
    ∃ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) ∧
    ∀ (R C S : Type*) [Fintype R] [Fintype C] [Fintype S] [Nonempty R] [Nonempty C] [Nonempty S]
      (L : R → C → Option S) (d : ℝ), 0 < d → PLatin L →
      (Fintype.card R : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card C : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (Fintype.card S : ℝ) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d) →
      (1-ε)*(Fintype.card R : ℝ)^2*(Fintype.card C : ℝ) ≤ (plPassCount L : ℝ) →
      ∃ k : ℕ, (1-α)*d ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+α)*d := by
  let η := α/1000
  let δ := η^3/100
  let ε := δ^2/160
  have he : 0 < η := div_pos hα.1 (by norm_num)
  have het : η < 1/1000 := by dsimp [η]; linarith only [hα.2]
  have hd : 0 < δ := div_pos (pow_pos he 3) (by norm_num)
  have ha : 0 < ε := div_pos (sq_pos_of_pos hd) (by norm_num)
  have hsq : η^2 ≤ η := by nlinarith only [mul_nonneg he.le (by linarith only [het] : 0 ≤ 1-η)]
  have hde : δ ≤ η := by
    dsimp only [δ]; nlinarith only [mul_le_mul_of_nonneg_right hsq he.le, hsq, he]
  have had : ε ≤ δ := by
    dsimp only [ε]; nlinarith only [mul_nonneg hd.le (by linarith only [hde,het] : 0 ≤ 1-δ), hd]
  have hsmall : 76*δ ≤ η^3 := by dsimp only [δ]; linarith only [pow_pos he 3]
  have hfac := scale_factors he het hd.le hde ha.le (had.trans hde)
  refine ⟨ε,⟨ha, by linarith only [had,hde,het]⟩,?_⟩
  intro R C S _ _ _ _ _ _ L d hd' hL hr hc hs hp
  obtain ⟨k,hl,hu⟩ := partialLatinRoundQuant L ⟨hd,by linarith only [hde,het]⟩
    ⟨ha.le,le_rfl⟩ hde he het hsmall hd' hL hr hc hs hp
  have hαe : α = 1000*η := by dsimp only [η]; ring
  refine ⟨k,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hfac.1,hαe,he]) hd'.le).trans hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hfac.2,hαe,he]) hd'.le)

end
end E713.Latin
