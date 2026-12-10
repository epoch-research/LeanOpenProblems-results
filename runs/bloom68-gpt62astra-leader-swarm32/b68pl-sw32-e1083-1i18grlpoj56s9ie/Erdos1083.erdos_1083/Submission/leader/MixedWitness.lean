import Submission.TangentClassification

/-! # Actual light and mixed independent coordinates on an exceptional component -/

noncomputable section
namespace Erdos1083.TangentClassification

open Set Submodule Module Matrix DifferentialRank TangentSlices TangentJacobian
open scoped Matrix

section Linear

variable {F : Type*} [Field F] {d j r : ℕ}

private theorem pick_rows (A : Matrix (Fin d) (Fin j) F) (hr : A.rank = r) :
    ∃ f : Fin r ↪ Fin d, LinearIndependent F (A.row ∘ f) ∧ span F (range (A.row ∘ f)) = span F (range A.row) := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension (v := A.row)
    (linearIndepOn_empty F _) (empty_subset (univ : Set (Fin d)))
  have hr' : span F (A.row '' s) = span F (range A.row) := by
    rw [image_univ] at hs
    exact le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr hs)
  have he : Fintype.card s = r := by
    have hh := linearIndependent_iff_card_eq_finrank_span.mp hi
    rwa [← hr, rank_eq_finrank_span_row, ← hr', Set.image_eq_range] 
  let e := (Fintype.equivFinOfCardEq he).symm
  let f : Fin r ↪ Fin d := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,hi.comp e e.injective, ?_⟩
  have hrange : range (A.row ∘ f) = A.row '' s := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,(e i).property,rfl⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨e.symm ⟨i,hi⟩,congrArg A.row ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  rwa [hrange]

private theorem joint_visible {A B U : Matrix (Fin d) (Fin d) F}
    (h : LinearIndependent F (fromRows A B).col) :
    LinearIndependent F (fromRows (B - U * A) A).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro v w he
  apply Matrix.mulVec_injective_iff.mpr h
  rw [fromRows_mulVec, fromRows_mulVec, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at he
  have ha : A *ᵥ v = A *ᵥ w := funext fun i => congrFun he (.inr i)
  have hb : B *ᵥ v - U *ᵥ (A *ᵥ v) = B *ᵥ w - U *ᵥ (A *ᵥ w) := funext fun i => congrFun he (.inl i)
  rw [ha, sub_left_inj] at hb
  rw [fromRows_mulVec, fromRows_mulVec, ha, hb]

private theorem exists_mixed_rows (A B : Matrix (Fin d) (Fin d) F)
    (hj : LinearIndependent F (fromRows A B).col) (hr : A.rank = r) (hd : r < d) :
    ∃ (f : Fin r ↪ Fin d) (i : Fin d),
      LinearIndependent F (Fin.cons (B.row i) (A.row ∘ f) : Fin (r+1) → Fin d → F) := by
  obtain ⟨f, hli, hspan⟩ := pick_rows A hr
  by_cases hg : ∃ i, B.row i ∉ span F (range A.row)
  · obtain ⟨i,hi⟩ := hg
    exact ⟨f,i,hli.finCons (hspan ▸ hi)⟩
  push Not at hg
  have hle : span F (range (fromRows A B).row) ≤ span F (range A.row) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact subset_span (mem_range_self i)
    · exact hg i
  have hdim := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hr] at hdim
  have hr' : (fromRows A B).rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols]; exact (linearIndependent_iff_card_eq_finrank_span.mp hj).symm.trans (Fintype.card_fin d)
  omega

end Linear

variable {k W E L : Type*} [Field k] [Field W] [Field E] [Field L]
  [Algebra k W] [Algebra k E] [Algebra W L] [Algebra E L] [Algebra k L]
  [IsScalarTower k W L] [IsScalarTower k E L] [CharZero k] [CharZero E]

/-- If an intrinsic `d`-component satisfies a nonzero visible wall,
`d−1` actual light coordinates and one actual hidden coordinate form a
transcendence basis of the mixed component over the frame. Thus the mixed
Kummer slice can use weights `(D,1,1,...,1)` without any normalization. -/
theorem exists_independent_mixed {d : ℕ} (hd : 0 < d)
    {z : Fin d → W} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z))
    (U : Matrix (Fin d) (Fin d) E) (hU : CollisionTest W (U.map (algebraMap E L)))
    (x y : Fin d → W) [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W]
    (hl : ¬ AlgebraicIndependent E (visible (L:=L) U x y)) :
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      IsTranscendenceBasis E (Fin.cons (algebraMap W L (x i)) ((visible U x y) ∘ e) : Fin (d-1+1) → L) := by
  let M := jac hz x
  let N := jac hz y
  let μ := algebraMap W L
  let U' := U.map (algebraMap E L)
  let V := visible (L:=L) U x y
  have hJ : LinearIndependent L (fromRows (M.map μ) (N.map μ)).col := joint_cols hz hm x y
  have hV : jac hm V = (N.map μ - U' * M.map μ) := jac_visible hz hm _ _ _
  have hlt : (jac hm V).rank ≠ d := by
    intro h; apply hl; exact (algebraicIndependent_iff_rank hm V).mpr (by simpa using h)
  have hu := (jac hm V).rank_le_height
  have hlo : d-1 ≤ (jac hm V).rank := by rw [hV]; exact pred_le hd (Nat.sub_le d 1) hU hJ
  have hr : (jac hm V).rank = d-1 := by omega
  have hcols : LinearIndependent L (fromRows (jac hm V) (M.map μ)).col := by rw [hV]; exact joint_visible hJ
  obtain ⟨f, i, hli⟩ := exists_mixed_rows (jac hm V) (M.map μ) hcols hr (by omega)
  refine ⟨f,i,?_⟩
  let g := (Fin.cons (μ (x i)) (V ∘ f) : Fin (d-1+1) → L)
  have he : (jac hm g).row = Fin.cons ((M.map μ).row i) ((jac hm V).row ∘ f) := by
    funext s j
    refine Fin.cases ?_ (fun a => ?_) s
    · exact coordDer_mix hz hm j (x i)
    · simp [g,jac,Matrix.row_apply]
  have hA : AlgebraicIndependent E g := (algebraicIndependent_iff_rows hm _).mpr (he ▸ hli)
  apply hA.isTranscendenceBasis_of_lift_trdeg_le_of_finite
  rw [← hm.lift_cardinalMk_eq_trdeg, show d-1+1=d by omega]

/-- Direct wall-to-exceptional witness theorem with no unspecified projected
field or projection rank. The mixed basis also certifies the selected visible
coordinates alone are algebraically independent. -/
theorem exception_of_wall [IsAlgClosed k] {j d : ℕ} (hd : 2 ≤ d) (hjd : d ≤ j)
    {z : Fin j → W} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z))
    (U : Matrix (Fin d) (Fin d) E) (hU : CollisionTest W (U.map (algebraMap E L)))
    (x y : Fin d → W) [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W]
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0) (hw : MvPolynomial.aeval (visible (L:=L) U x y) G = 0) :
    j = d ∧ (∃ P : WittPivot.Plane k (Fin d), P.Rel x y ∧ IsTranscendenceBasis k (P.p x y)) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E ((visible (L:=L) U x y) ∘ e) ∧
      IsTranscendenceBasis E (Fin.cons (algebraMap W L (x i)) ((visible U x y) ∘ e) : Fin (d-1+1) → L) := by
  have hdep : ¬ AlgebraicIndependent E (visible (L:=L) U x y) := fun h => hG (algebraicIndependent_iff.mp h G hw)
  let V := visible (L:=L) U x y
  let M := jac hz x
  let N := jac hz y
  have hJ : LinearIndependent L (fromRows (M.map (algebraMap W L)) (N.map (algebraMap W L))).col := joint_cols hz hm x y
  have he : jac hm V = projection (U.map (algebraMap E L)) M N := jac_visible hz hm _ _ _
  have hne : (jac hm V).rank ≠ d := fun h => hdep ((algebraicIndependent_iff_rank hm _).mpr (by simpa using h))
  have hlt := lt_of_le_of_ne (jac hm V).rank_le_height hne
  rw [he] at hlt
  have : CharZero W := Algebra.charZero_of_charZero k W
  have hgram := gram_of_defect hd hjd hU hJ hlt
  have hEq := (le_of_gram hJ hgram).antisymm hjd
  have hnull (D D' : Derivation k W W) : ∑ i, D (x i) * D' (x i) = ∑ i, D (y i) * D' (y i) := by
    change (D ∘ x) ⬝ᵥ (D' ∘ x) = (D ∘ y) ⬝ᵥ (D' ∘ y)
    rw [← jac_mulVec D hz, ← jac_mulVec D' hz, ← jac_mulVec D hz y, ← jac_mulVec D' hz y]
    change (M *ᵥ _) ⬝ᵥ (M *ᵥ _) = (N *ᵥ _) ⬝ᵥ (N *ᵥ _)
    rw [← dotProduct_transpose_mulVec M, ← dotProduct_transpose_mulVec N, mulVec_mulVec, mulVec_mulVec, hgram]
  subst j
  refine ⟨rfl,WittPivot.exists_plane hz hnull,?_⟩
  obtain ⟨e,i,hB⟩ := exists_independent_mixed (by omega) hz hm U hU x y hdep
  refine ⟨e,i,?_,hB⟩
  simpa only [Fin.cons_comp_succ] using hB.1.comp Fin.succ (Fin.succ_injective _)

end Erdos1083.TangentClassification
