import Submission.Proof.WeakSampling

/-! The finite Bernoulli bridge. Only diagonal codegrees in the sampled
spanning graph are capped. There is NO small-Z-to-original-codegree inference,
and no independence assumption between the two diagonal counts. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable samplingFintype
variable {V : Type*} [Fintype V]

noncomputable def samplingCap (R : ℝ) : ℕ := max 2 (⌈4*R⌉₊ + 1)

lemma samplingCap_two (R : ℝ) : 2 ≤ samplingCap R := le_max_left _ _

lemma samplingCap_gap_pos (R : ℝ) : (0 : ℝ) < (samplingCap R - 1 : ℕ) := by
  have h := samplingCap_two R
  exact_mod_cast (by omega : 0 < samplingCap R - 1)

lemma samplingCap_gap (R : ℝ) : 4*R ≤ (samplingCap R - 1 : ℕ) := by
  have h : ⌈4*R⌉₊ + 1 ≤ samplingCap R := le_max_right _ _
  have h' : ⌈4*R⌉₊ ≤ samplingCap R - 1 := by omega
  exact (Nat.le_ceil (4*R)).trans (by exact_mod_cast h')

/-- Restricted Markov pays the TWO already-forced roots. The RHS uses all
original common roots, including every unused root. No conditioning division. -/
theorem sampled_diagonal_tail (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (x y a b : V)
    (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b)
    (C : ℕ) (hC : 2 ≤ C) :
    ((C-1 : ℕ) : ℝ) * (edgeLaw t h0 h1).prob (fun ω =>
      survives (diagonalEdges x y a b) ω ∧ C < codeg (sampledGraph G ω) x y) ≤
      (∏ e ∈ diagonalEdges x y a b, t e) * pairZ G t x y := by
  let μ := edgeLaw t h0 h1
  let P := survives (diagonalEdges x y a b)
  let Y (ω : Sym2 V → Bool) : ℝ := (extraRoots (sampledGraph G ω) x y a b).card
  have hm := μ.restricted_markov P Y (fun _ => Nat.cast_nonneg _) ((C-1 : ℕ) : ℝ)
  have hsub : μ.prob (fun ω => P ω ∧ C < codeg (sampledGraph G ω) x y) ≤
      μ.prob (fun ω => P ω ∧ ((C-1 : ℕ) : ℝ) ≤ Y ω) := by
    apply μ.prob_mono
    intro ω hω
    refine ⟨hω.1,?_⟩
    have he := sampled_codeg_two_add G ω x y a b hab hxa hxb hya hyb hω.1
    have hy : C-1 ≤ (extraRoots (sampledGraph G ω) x y a b).card := by omega
    change ((C-1 : ℕ) : ℝ) ≤ ((extraRoots (sampledGraph G ω) x y a b).card : ℝ)
    exact_mod_cast hy
  exact (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)).trans
    (hm.trans (extraRoots_expectation_le G t h0 h1 x y a b hxy))

/-- An actual double-weak square is sampled with BOTH physical diagonals
thin with probability at least half its coherent edge product. Zero products
are included, and the two bad diagonal events are handled only by a union bound. -/
theorem double_weak_survival (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (R : ℝ)
    {q : SquareKey V} (hq : q ∈ squares G) (hw : weakKey G t R q) :
    squareProduct t q / 2 ≤ (edgeLaw t h0 h1).prob (fun ω =>
      q ∈ thinSquares (sampledGraph G ω) (sampledGraph G ω) (samplingCap R)) := by
  obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.1 hq
  have hs : IsSquare G r s := by simpa [orientations] using hrs
  have hsq : squareKey r s ∈ squares G := mem_image.2 ⟨(r,s),hrs,rfl⟩
  rcases r with ⟨x,a⟩
  rcases s with ⟨b,y⟩
  rcases hs with ⟨_,_,hxy,hab,_,_,hxa,hby,hxb,hay⟩
  change pairZ G t x y ≤ R ∧ pairZ G t a b ≤ R at hw
  let μ := edgeLaw t h0 h1
  let C := samplingCap R
  let E := diagonalEdges x y a b
  let P := survives E
  let A := ∏ e ∈ E, t e
  let bad₁ (ω : Sym2 V → Bool) := C < codeg (sampledGraph G ω) x y
  let bad₂ (ω : Sym2 V → Bool) := C < codeg (sampledGraph G ω) a b
  have hA : 0 ≤ A := prod_nonneg (fun e _ => h0 e)
  have htail₁ : ((C-1 : ℕ) : ℝ) * μ.prob (fun ω => P ω ∧ bad₁ ω) ≤ A*R :=
    (sampled_diagonal_tail G t h0 h1 x y a b hxy hab hxa hxb hay.symm hby.symm
      C (samplingCap_two R)).trans (mul_le_mul_of_nonneg_left hw.1 hA)
  have htail₂ : ((C-1 : ℕ) : ℝ) * μ.prob (fun ω => P ω ∧ bad₂ ω) ≤ A*R := by
    have ht := sampled_diagonal_tail G t h0 h1 a b x y hab hxy hxa.symm hay hxb.symm hby
      C (samplingCap_two R)
    rw [← diagonalEdges_comm x y a b] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hw.2 hA)
  have hbad : μ.prob (fun ω => P ω ∧ (bad₁ ω ∨ bad₂ ω)) ≤ A/2 := by
    have hu : μ.prob (fun ω => P ω ∧ (bad₁ ω ∨ bad₂ ω)) ≤
        μ.prob (fun ω => P ω ∧ bad₁ ω) + μ.prob (fun ω => P ω ∧ bad₂ ω) := by
      exact (μ.prob_mono (fun _ h => by tauto)).trans
        (μ.prob_or_le (fun ω => P ω ∧ bad₁ ω) (fun ω => P ω ∧ bad₂ ω))
    have hmult := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (C-1) : (0 : ℝ) ≤ (C-1 : ℕ))
    have hgap := mul_le_mul_of_nonneg_left (samplingCap_gap R) hA
    apply (mul_le_mul_iff_right₀ (samplingCap_gap_pos R)).1
    change ((C-1 : ℕ) : ℝ) * μ.prob (fun ω => P ω ∧ (bad₁ ω ∨ bad₂ ω)) ≤
      ((C-1 : ℕ) : ℝ) * (A/2)
    nlinarith
  have hgood : (fun ω => squareKey (x,a) (b,y) ∈
      thinSquares (sampledGraph G ω) (sampledGraph G ω) C) =
      (fun ω => P ω ∧ ¬ (bad₁ ω ∨ bad₂ ω)) := by
    funext ω
    apply propext
    rw [thinSquares,mem_filter,sampled_square_iff G ω hsq,thinKey_mk]
    rw [← diagonalEdges_square]
    simp only [P,bad₁,bad₂,E,not_or,not_lt]
  simp only [squareProduct,← diagonalEdges_square]
  change A/2 ≤ μ.prob _
  rw [hgood,μ.prob_complement_inside]
  have hP : μ.prob P = A := survives_probability t h0 h1 E
  rw [hP]
  linarith

lemma sampled_squares_subset (G : SimpleGraph V) (ω : Sym2 V → Bool) :
    squares (sampledGraph G ω) ⊆ squares G := by
  intro q hq
  apply square_restrict (sampledGraph G ω) G hq
  intro e he
  exact ((sampled_edge_mem G ω e).1 (square_edges_subset (sampledGraph G ω) hq he)).1

/-- Finite inequality (3.2), before any asymptotics or F160-freeness. The
frozen B is arbitrary; sampling does not recompute B or the original Z. -/
theorem weak_products_le_two_expected_thin (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (B : Set (Sym2 V)) (R : ℝ) :
    (∑ q ∈ weakSquares G t B R, squareProduct t q) ≤
      2 * (edgeLaw t h0 h1).expect (fun ω =>
        ((thinSquares (sampledGraph G ω) (sampledGraph G ω) (samplingCap R)).card : ℝ)) := by
  let μ := edgeLaw t h0 h1
  let F (ω : Sym2 V → Bool) := thinSquares (sampledGraph G ω) (sampledGraph G ω) (samplingCap R)
  have hF (ω : Sym2 V → Bool) : F ω ⊆ squares G :=
    (filter_subset _ _).trans (sampled_squares_subset G ω)
  have hS : weakSquares G t B R ⊆ squares G := filter_subset _ _
  have hlower : ∑ q ∈ weakSquares G t B R, squareProduct t q / 2 ≤
      ∑ q ∈ weakSquares G t B R, μ.prob (fun ω => q ∈ F ω) := by
    apply sum_le_sum
    intro q hq
    exact double_weak_survival G t h0 h1 R (hS hq) (mem_filter.1 hq).2.2
  have hupper : (∑ q ∈ weakSquares G t B R, μ.prob (fun ω => q ∈ F ω)) ≤
      μ.expect (fun ω => ((F ω).card : ℝ)) := by
    rw [expect_card_family μ (squares G) F hF]
    exact sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => μ.prob_nonneg _)
  have h := hlower.trans hupper
  rw [← sum_div] at h
  linarith

theorem weakMass_le_two_mul_expected_thin (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (B : Set (Sym2 V)) (R b : ℝ) (hb : 0 ≤ b) :
    weakMass G t B R b ≤ 2*b * (edgeLaw t h0 h1).expect (fun ω =>
      ((thinSquares (sampledGraph G ω) (sampledGraph G ω) (samplingCap R)).card : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (weak_products_le_two_expected_thin G t h0 h1 B R) hb
  unfold weakMass
  rw [← mul_sum]
  convert h using 1 <;> first | rfl | ring

theorem weakMass_div_le_expected_thin (G : SimpleGraph V) (t : Sym2 V → ℝ)
    (h0 : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) (B : Set (Sym2 V)) (R b : ℝ) (hb : 0 < b) :
    weakMass G t B R b / (2*b) ≤ (edgeLaw t h0 h1).expect (fun ω =>
      ((thinSquares (sampledGraph G ω) (sampledGraph G ω) (samplingCap R)).card : ℝ)) := by
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
  simpa only [mul_comm] using weakMass_le_two_mul_expected_thin G t h0 h1 B R b hb.le

end WeakSector
