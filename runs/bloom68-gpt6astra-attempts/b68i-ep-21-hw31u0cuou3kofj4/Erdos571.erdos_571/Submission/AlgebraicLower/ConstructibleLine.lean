import Submission.AlgebraicLower.ConstructibleProjection

/-!
# Uniform one-variable constructible fibers

All bounds are computed from a fixed finite list over the original ring `R`,
not from its specialized coefficients.  Over any field a line fiber is either
bounded finite or bounded cofinite.  Over infinite fields, its infinitude is
exactly a finite coefficient-vanishing/nonvanishing condition.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum Polynomial

variable {R K : Type*} [CommRing R] [Field K]

/-- The points of a basic constructible formula on the affine line. -/
def BasicLinePoints (B : BasicConstructibleSetData R[X]) (φ : R →+* K) : Set K :=
  {t | BasicHolds B (Polynomial.eval₂RingHom φ t)}

/-- The points of a finite constructible formula on the affine line. -/
def LinePoints (D : ConstructibleSetData R[X]) (φ : R →+* K) : Set K :=
  {t | Holds D (Polynomial.eval₂RingHom φ t)}

/-- A basic piece is cofinite if every equation specializes to the zero
polynomial and its open polynomial does not. -/
def InfiniteBranch (B : BasicConstructibleSetData R[X]) (φ : R →+* K) : Prop :=
  (∀ i, (B.g i).map φ = 0) ∧ B.f.map φ ≠ 0

/-- The explicit finite disjunction describing infinite line fibers. -/
def InfiniteLineCondition (D : ConstructibleSetData R[X]) (φ : R →+* K) : Prop :=
  ∃ B ∈ D, InfiniteBranch B φ

/-- A deliberately generous uniform bound, valid after every specialization. -/
def basicLineBound (B : BasicConstructibleSetData R[X]) : ℕ :=
  B.f.natDegree + ∑ i, (B.g i).natDegree

/-- A fixed bound for both the finite and the cofinite alternatives. -/
def lineBound (D : ConstructibleSetData R[X]) : ℕ :=
  ∑ B ∈ D, basicLineBound B

lemma specialized_roots_card_le [DecidableEq K] (p : R[X]) (φ : R →+* K) :
    (p.map φ).roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree p)

lemma eval₂_zero_iff_mem_roots [DecidableEq K] (p : R[X]) (φ : R →+* K) (hp : p.map φ ≠ 0) (t : K) :
    Polynomial.eval₂RingHom φ t p = 0 ↔ t ∈ (p.map φ).roots.toFinset := by
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot,
    Polynomial.eval_map]
  rfl

/-- If a basic piece does not satisfy the coefficient test, its points form a
finite set of uniformly bounded size. -/
theorem basicLine_finite_of_not_infiniteBranch
    (B : BasicConstructibleSetData R[X]) (φ : R →+* K) (h : ¬ InfiniteBranch B φ) :
    (BasicLinePoints B φ).Finite ∧ (BasicLinePoints B φ).ncard ≤ basicLineBound B := by
  classical
  by_cases hf : B.f.map φ = 0
  · have he : BasicLinePoints B φ = ∅ := by
      ext t
      simp only [BasicLinePoints, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht
      apply ht.2
      change Polynomial.eval₂ φ t B.f = 0
      rw [← Polynomial.eval_map, hf, Polynomial.eval_zero]
    simp [he]
  · obtain ⟨i, hi⟩ : ∃ i, (B.g i).map φ ≠ 0 := by
      by_contra! h'
      exact h ⟨h', hf⟩
    have hs : BasicLinePoints B φ ⊆ ((B.g i).map φ).roots.toFinset := by
      intro t ht
      exact (eval₂_zero_iff_mem_roots _ φ hi t).mp (ht.1 i)
    refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
    calc
      (BasicLinePoints B φ).ncard ≤ (((B.g i).map φ).roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard hs (Finset.finite_toSet _)
      _ = ((B.g i).map φ).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ (B.g i).natDegree := specialized_roots_card_le _ φ
      _ ≤ ∑ j, (B.g j).natDegree := Finset.single_le_sum (f := fun j : Fin B.n ↦ (B.g j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ basicLineBound B := Nat.le_add_left _ _

/-- A successful coefficient test gives a cofinite piece with at most the
original degree of its open polynomial many excluded points. -/
theorem basicLine_cofinite_of_infiniteBranch
    (B : BasicConstructibleSetData R[X]) (φ : R →+* K) (h : InfiniteBranch B φ) :
    (BasicLinePoints B φ)ᶜ.Finite ∧ (BasicLinePoints B φ)ᶜ.ncard ≤ B.f.natDegree := by
  classical
  have hs : (BasicLinePoints B φ)ᶜ ⊆ (B.f.map φ).roots.toFinset := by
    intro t ht
    apply (eval₂_zero_iff_mem_roots _ φ h.2 t).mp
    by_contra hf
    apply ht
    refine ⟨fun i ↦ ?_, hf⟩
    change Polynomial.eval₂ φ t (B.g i) = 0
    rw [← Polynomial.eval_map, h.1 i, Polynomial.eval_zero]
  exact ⟨(Finset.finite_toSet _).subset hs,
    (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).trans_le (specialized_roots_card_le _ φ))⟩

@[simp] lemma linePoints_empty (φ : R →+* K) : LinePoints ∅ φ = ∅ := by
  ext t
  simp [LinePoints, Holds]

@[simp] lemma linePoints_insert (B : BasicConstructibleSetData R[X])
    (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    LinePoints (insert B D) φ = BasicLinePoints B φ ∪ LinePoints D φ := by
  ext t
  simp [LinePoints, BasicLinePoints, Holds]

lemma basicLinePoints_subset (D : ConstructibleSetData R[X])
    {B : BasicConstructibleSetData R[X]} (hB : B ∈ D) (φ : R →+* K) :
    BasicLinePoints B φ ⊆ LinePoints D φ := fun _ ht ↦ ⟨B, hB, ht⟩

/-- The finite alternative, uniform over arbitrary fields and ring maps. -/
theorem line_finite_of_not_infiniteCondition
    (D : ConstructibleSetData R[X]) (φ : R →+* K) (h : ¬ InfiniteLineCondition D φ) :
    (LinePoints D φ).Finite ∧ (LinePoints D φ).ncard ≤ lineBound D := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [lineBound]
  | @insert B D hBD ih =>
    have hB : ¬ InfiniteBranch B φ := fun hB ↦ h ⟨B, Finset.mem_insert_self _ _, hB⟩
    have hD : ¬ InfiniteLineCondition D φ := by
      rintro ⟨A, hAD, hA⟩
      exact h ⟨A, Finset.mem_insert_of_mem hAD, hA⟩
    obtain ⟨hfB, hcB⟩ := basicLine_finite_of_not_infiniteBranch B φ hB
    obtain ⟨hfD, hcD⟩ := ih hD
    rw [linePoints_insert]
    refine ⟨hfB.union hfD, ?_⟩
    calc
      _ ≤ (BasicLinePoints B φ).ncard + (LinePoints D φ).ncard := Set.ncard_union_le _ _
      _ ≤ basicLineBound B + lineBound D := Nat.add_le_add hcB hcD
      _ = lineBound (insert B D) := by simp [lineBound, hBD]

/-- The cofinite alternative, with the same fixed bound as the finite one. -/
theorem line_cofinite_of_infiniteCondition
    (D : ConstructibleSetData R[X]) (φ : R →+* K) (h : InfiniteLineCondition D φ) :
    (LinePoints D φ)ᶜ.Finite ∧ (LinePoints D φ)ᶜ.ncard ≤ lineBound D := by
  obtain ⟨B, hBD, hB⟩ := h
  obtain ⟨hf, hc⟩ := basicLine_cofinite_of_infiniteBranch B φ hB
  have hs := Set.compl_subset_compl.mpr (basicLinePoints_subset D hBD φ)
  refine ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans (hc.trans ?_)⟩
  calc
    B.f.natDegree ≤ basicLineBound B := Nat.le_add_right _ _
    _ ≤ lineBound D := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hBD

/-- **Uniform finite/cofinite dichotomy.** No algebraic closure hypothesis is
needed for this quantifier-free one-variable statement. -/
theorem line_finite_or_cofinite (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    ((LinePoints D φ).Finite ∧ (LinePoints D φ).ncard ≤ lineBound D) ∨
    ((LinePoints D φ)ᶜ.Finite ∧ (LinePoints D φ)ᶜ.ncard ≤ lineBound D) := by
  classical
  by_cases h : InfiniteLineCondition D φ
  · exact Or.inr (line_cofinite_of_infiniteCondition D φ h)
  · exact Or.inl (line_finite_of_not_infiniteCondition D φ h)

/-- On an infinite field (in particular an algebraically closed field), the
coefficient test is exactly geometric infinitude. -/
theorem line_infinite_iff [Infinite K] (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    (LinePoints D φ).Infinite ↔ InfiniteLineCondition D φ := by
  constructor
  · intro hi
    by_contra h
    exact hi (line_finite_of_not_infiniteCondition D φ h).1
  · intro h
    exact Set.infinite_of_finite_compl (line_cofinite_of_infiniteCondition D φ h).1

/-- Every finite geometric line fiber satisfies the bound chosen over `R`. -/
theorem finite_line_bound [Infinite K] (D : ConstructibleSetData R[X]) (φ : R →+* K)
    (h : (LinePoints D φ).Finite) : (LinePoints D φ).ncard ≤ lineBound D := by
  apply (line_finite_of_not_infiniteCondition D φ _).2
  exact fun hi ↦ (line_infinite_iff D φ).mpr hi h


/-! ## An actual constructible formula for the infinite-fiber locus -/

/-- Polynomial vanishing after specialization is a *finite* list of
coefficient equations over the original ring. -/
theorem polynomial_map_eq_zero_iff_coeff (p : R[X]) (φ : R →+* K) :
    p.map φ = 0 ↔ ∀ j : Fin (p.natDegree + 1), φ (p.coeff j) = 0 := by
  constructor
  · intro h j
    have he := congrArg (fun q : K[X] ↦ q.coeff j) h
    simpa using he
  · intro h
    ext j
    by_cases hj : j < p.natDegree + 1
    · simpa using h ⟨j, hj⟩
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]

/-- The finite index set of all coefficients of all equation polynomials. -/
abbrev EquationCoeffIndex (B : BasicConstructibleSetData R[X]) :=
  Σ i : Fin B.n, Fin ((B.g i).natDegree + 1)

/-- One branch of the infinite-fiber condition: all equation coefficients
vanish, and a specified coefficient of the open polynomial does not vanish. -/
def coefficientPiece (B : BasicConstructibleSetData R[X])
    (j : Fin (B.f.natDegree + 1)) : BasicConstructibleSetData R where
  f := B.f.coeff j
  n := Fintype.card (EquationCoeffIndex B)
  g := fun k ↦ let a := (Fintype.equivFin (EquationCoeffIndex B)).symm k
    (B.g a.1).coeff a.2

/-- Explicit constructible data for the infinite-fiber test of a single piece. -/
def infiniteBranchData (B : BasicConstructibleSetData R[X]) : ConstructibleSetData R :=
  Finset.univ.image (coefficientPiece B)

/-- Explicit constructible data for the infinite-fiber locus of a finite
one-variable formula.  No elimination theorem is needed at this stage. -/
def infiniteLineData (D : ConstructibleSetData R[X]) : ConstructibleSetData R :=
  D.biUnion infiniteBranchData

lemma coefficientPiece_spec (B : BasicConstructibleSetData R[X])
    (j : Fin (B.f.natDegree + 1)) (φ : R →+* K) :
    BasicHolds (coefficientPiece B j) φ ↔
      (∀ i, (B.g i).map φ = 0) ∧ φ (B.f.coeff j) ≠ 0 := by
  constructor
  · rintro ⟨hg, hf⟩
    refine ⟨fun i ↦ (polynomial_map_eq_zero_iff_coeff _ φ).mpr (fun l ↦ ?_), hf⟩
    have h := hg ((Fintype.equivFin (EquationCoeffIndex B)) ⟨i, l⟩)
    dsimp only [coefficientPiece] at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  · rintro ⟨hg, hf⟩
    refine ⟨fun k ↦ ?_, hf⟩
    let a := (Fintype.equivFin (EquationCoeffIndex B)).symm k
    exact (polynomial_map_eq_zero_iff_coeff _ φ).mp (hg a.1) a.2

@[simp] theorem infiniteBranchData_spec (B : BasicConstructibleSetData R[X]) (φ : R →+* K) :
    Holds (infiniteBranchData B) φ ↔ InfiniteBranch B φ := by
  classical
  simp only [Holds, infiniteBranchData, Finset.mem_image, Finset.mem_univ, true_and,
    exists_exists_eq_and, coefficientPiece_spec, InfiniteBranch]
  rw [exists_and_left, ← not_forall, ← polynomial_map_eq_zero_iff_coeff]

@[simp] theorem infiniteLineData_spec (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    Holds (infiniteLineData D) φ ↔ InfiniteLineCondition D φ := by
  classical
  simp only [Holds, infiniteLineData, Finset.mem_biUnion, InfiniteLineCondition]
  constructor
  · rintro ⟨A, ⟨B, hBD, hAB⟩, hA⟩
    exact ⟨B, hBD, (infiniteBranchData_spec B φ).mp ⟨A, hAB, hA⟩⟩
  · rintro ⟨B, hBD, hB⟩
    obtain ⟨A, hAB, hA⟩ := (infiniteBranchData_spec B φ).mpr hB
    exact ⟨A, ⟨B, hBD, hAB⟩, hA⟩

/-- The infinite geometric line-fiber locus is represented by fixed,
explicit constructible data over `R`. -/
theorem infiniteLineData_iff_infinite [Infinite K]
    (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    Holds (infiniteLineData D) φ ↔ (LinePoints D φ).Infinite := by
  rw [infiniteLineData_spec, line_infinite_iff]

end Erdos571Lower
