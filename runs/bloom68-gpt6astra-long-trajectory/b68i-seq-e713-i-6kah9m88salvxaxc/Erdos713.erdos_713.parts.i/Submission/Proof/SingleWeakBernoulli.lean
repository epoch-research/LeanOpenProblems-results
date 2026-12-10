import Submission.Proof.SingleWeakDefinitions

/-! Unnormalized SINGLE-weak sampling bridge. One weak diagonal is designated;
the other keeps its original off-B physical mesocap in every outcome. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable WeakSector.samplingFintype
variable {V : Type*} [Fintype V]

noncomputable def singleSamplingCap (R : ℝ) : ℕ := max 2 (⌈2*R⌉₊+1)
lemma singleSamplingCap_two (R : ℝ) : 2 ≤ singleSamplingCap R := le_max_left _ _
lemma singleSamplingCap_gap_pos (R : ℝ) : (0 : ℝ) < (singleSamplingCap R-1 : ℕ) := by
  have h := singleSamplingCap_two R
  exact_mod_cast (by omega : 0 < singleSamplingCap R-1)
lemma singleSamplingCap_gap (R : ℝ) : 2*R ≤ (singleSamplingCap R-1 : ℕ) := by
  have h : ⌈2*R⌉₊+1 ≤ singleSamplingCap R := le_max_right _ _
  have h' : ⌈2*R⌉₊ ≤ singleSamplingCap R-1 := by omega
  exact (Nat.le_ceil (2*R)).trans (by exact_mod_cast h')

lemma one_diagonal_survival (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (R U : ℝ)
    (x y a b : V) (hs : IsSquare G (x,a) (b,y))
    (hw : pairZ G t x y ≤ R) (hxyU : (codeg G x y : ℝ) ≤ U) (habU : (codeg G a b : ℝ) ≤ U) :
    squareProduct t (squareKey (x,a) (b,y)) / 2 ≤
      (edgeLaw t h0 h1).prob (fun ω => squareKey (x,a) (b,y) ∈
        physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) U) := by
  have hsq : squareKey (x,a) (b,y) ∈ squares G :=
    mem_image.2 ⟨((x,a),(b,y)),by simpa [orientations] using hs,rfl⟩
  rcases hs with ⟨_,_,hxy,hab,_,_,hxa,hby,hxb,hay⟩
  let μ := edgeLaw t h0 h1
  let C := singleSamplingCap R
  let E := diagonalEdges x y a b
  let P := survives E
  let A := ∏ e ∈ E, t e
  let bad (ω : Sym2 V → Bool) := C < codeg (sampledGraph G ω) x y
  have hA : 0 ≤ A := prod_nonneg (fun e _ => h0 e)
  have htail : ((C-1 : ℕ) : ℝ) * μ.prob (fun ω => P ω ∧ bad ω) ≤ A*R :=
    (sampled_diagonal_tail G t h0 h1 x y a b hxy hab hxa hxb hay.symm hby.symm
      C (singleSamplingCap_two R)).trans (mul_le_mul_of_nonneg_left hw hA)
  have hbad : μ.prob (fun ω => P ω ∧ bad ω) ≤ A/2 := by
    have hgap := mul_le_mul_of_nonneg_left (singleSamplingCap_gap R) hA
    have hp := singleSamplingCap_gap_pos R
    apply (mul_le_mul_iff_right₀ hp).1
    change ((C-1 : ℕ) : ℝ) * μ.prob (fun ω => P ω ∧ bad ω) ≤ ((C-1 : ℕ) : ℝ) * (A/2)
    nlinarith
  have hsub : μ.prob (fun ω => P ω ∧ ¬ bad ω) ≤ μ.prob (fun ω => squareKey (x,a) (b,y) ∈
      physicalSquares (sampledGraph G ω) (sampledGraph G ω) C U) := by
    apply μ.prob_mono
    intro ω hω
    refine mem_filter.2 ⟨(sampled_square_iff G ω hsq).2 ?_,?_⟩
    · simpa only [← diagonalEdges_square] using hω.1
    · rw [physicalKey_mk]
      refine ⟨Or.inl (le_of_not_gt hω.2),?_,?_⟩
      · exact (show (codeg (sampledGraph G ω) x y : ℝ) ≤ codeg G x y by
          exact_mod_cast codeg_mono G (sampledGraph G ω) (sampledGraph_le G ω) x y).trans hxyU
      · exact (show (codeg (sampledGraph G ω) a b : ℝ) ≤ codeg G a b by
          exact_mod_cast codeg_mono G (sampledGraph G ω) (sampledGraph_le G ω) a b).trans habU
  have hP : μ.prob P = A := survives_probability t h0 h1 E
  rw [μ.prob_complement_inside,hP] at hsub
  have hprod : squareProduct t (squareKey (x,a) (b,y)) = A := by
    simp only [squareProduct,← diagonalEdges_square]; rfl
  rw [hprod]
  exact (show A/2 ≤ A-μ.prob (fun ω => P ω ∧ bad ω) by linarith).trans hsub

/-- Zero products are included, and the original full-root Z is unchanged. -/
theorem single_weak_survival (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (R U : ℝ) (B : Set (Sym2 V))
    (hcap : OffBMesocap G B U) {q : SquareKey V} (hq : q ∈ singleSquares G t B R) :
    squareProduct t q / 2 ≤ (edgeLaw t h0 h1).prob (fun ω =>
      q ∈ physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) U) := by
  obtain ⟨hq,hallow,hw⟩ := mem_filter.1 hq
  obtain ⟨⟨⟨x,a⟩,⟨b,y⟩⟩,hrs,rfl⟩ := mem_image.1 hq
  have hs : IsSquare G (x,a) (b,y) := by simpa [orientations] using hrs
  change s(x,y) ∉ B ∧ s(a,b) ∉ B at hallow
  have hxyU : (codeg G x y : ℝ) ≤ U := hcap x y hs.2.2.1 hallow.1
  have habU : (codeg G a b : ℝ) ≤ U := hcap a b hs.2.2.2.1 hallow.2
  change pairZ G t x y ≤ R ∨ pairZ G t a b ≤ R at hw
  rcases hw with hw | hw
  · exact one_diagonal_survival G t h0 h1 R U x y a b hs hw hxyU habU
  · have h := one_diagonal_survival G t h0 h1 R U a b x y hs.swap hw habU hxyU
    have he : squareKey (a,x) (y,b) = squareKey (x,a) (b,y) := squareKey_swap (x,a) (b,y)
    simpa only [he] using h

/-- Finite expectation comparison; no forcing theorem is a premise. -/
theorem single_products_le_two_expected (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (B : Set (Sym2 V)) (R U : ℝ)
    (hcap : OffBMesocap G B U) :
    (∑ q ∈ singleSquares G t B R, squareProduct t q) ≤
      2 * (edgeLaw t h0 h1).expect (fun ω =>
        ((physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) U).card : ℝ)) := by
  let μ := edgeLaw t h0 h1
  let F (ω : Sym2 V → Bool) := physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) U
  have hF (ω : Sym2 V → Bool) : F ω ⊆ squares G :=
    (filter_subset _ _).trans (sampled_squares_subset G ω)
  have hS : singleSquares G t B R ⊆ squares G := filter_subset _ _
  have hlower : ∑ q ∈ singleSquares G t B R, squareProduct t q / 2 ≤
      ∑ q ∈ singleSquares G t B R, μ.prob (fun ω => q ∈ F ω) :=
    sum_le_sum (fun _ hq => single_weak_survival G t h0 h1 R U B hcap hq)
  have hupper : (∑ q ∈ singleSquares G t B R, μ.prob (fun ω => q ∈ F ω)) ≤
      μ.expect (fun ω => ((F ω).card : ℝ)) := by
    rw [expect_card_family μ (squares G) F hF]
    exact sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => μ.prob_nonneg _)
  have h := hlower.trans hupper
  rw [← sum_div] at h
  linarith

theorem singleMass_le_two_mul_expected (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (B : Set (Sym2 V)) (R U b : ℝ)
    (hcap : OffBMesocap G B U) (hb : 0 ≤ b) :
    singleMass G t B R b ≤ 2*b * (edgeLaw t h0 h1).expect (fun ω =>
      ((physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) U).card : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (single_products_le_two_expected G t h0 h1 B R U hcap) hb
  unfold singleMass
  rw [← mul_sum]
  convert h using 1 <;> first | rfl | ring

end SingleWeak
