import Submission.LowerDefs

namespace E571

open Function Set

/-- An uncountable family of distinct finite tuples has an uncountable projection. -/
private theorem exists_uncountable_coordinate {D K : Type} [Finite D] (p : ℝ → D → K)
    (hp : Injective p) : ∃ d, ¬ (range fun i => p i d).Countable := by
  classical
  by_contra! h
  have (d : D) : Countable (range fun i => p i d) := h d
  let q (i : ℝ) (d : D) : range (fun j => p j d) := ⟨p i d, i, rfl⟩
  apply not_countable (α := ℝ)
  apply Injective.countable (f := q)
  intro i j hij
  exact hp (funext fun d => congrArg Subtype.val (congrFun hij d))

private theorem countable_adjoin_range {F K I : Type} [Field F] [Field K] [Algebra F K]
    [Countable F] [Countable I] (x : I → K) : Countable (IntermediateField.adjoin F (range x)) :=
  Cardinal.mk_le_aleph0_iff.mp <| (IntermediateField.cardinalMk_adjoin_le F (range x)).trans <|
    sup_le (sup_le Cardinal.mk_le_aleph0 (countable_range x).le_aleph0) le_rfl

/-- From an uncountable range, select any prescribed finite number of values that are
algebraically independent over a countable base field. -/
private theorem independent_sample {F K : Type} [Field F] [Field K] [Algebra F K]
    [Countable F] (t : ℝ → K) (ht : ¬ (range t).Countable) (n : ℕ) :
    ∃ r : Fin n → ℝ, AlgebraicIndependent F (t ∘ r) := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr (algebraMap F K).injective⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    let L := IntermediateField.adjoin F (range (t ∘ r))
    have : Countable L := countable_adjoin_range (t ∘ r)
    have hex : ∃ j, Transcendental L (t j) := by
      by_contra! h
      apply ht
      exact (Algebraic.countable L K).mono (by rintro _ ⟨j, rfl⟩; exact not_not.mp (h j))
    obtain ⟨j, hj⟩ := hex
    have hopt := (hr.option_iff_transcendental (t j)).mpr
      (IntermediateField.transcendental_adjoin_iff.mp hj)
    refine ⟨Fin.cons j r, ?_⟩
    apply (algebraicIndependent_equiv' (finSuccEquiv n) (f := fun o => o.elim (t j) (t ∘ r)) ?_).mpr hopt
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

/-- The closure of a generator set in the algebraic-independence matroid contains its
field span and has rank at most the number of generators. -/
private theorem card_le_of_mem_adjoin {F K I J : Type} [Field F] [Field K] [Algebra F K]
    [Fintype I] [Fintype J] {x : I → K} (hx : AlgebraicIndependent F x) (g : J → K)
    (hm : ∀ i, x i ∈ IntermediateField.adjoin F (range g)) : Fintype.card I ≤ Fintype.card J := by
  let M := AlgebraicIndependent.matroid F K
  have hi : M.Indep (range x) := AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have hs : range x ⊆ M.closure (range g) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    change IsAlgebraic (Algebra.adjoin F (range g)) (x i)
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    exact isAlgebraic_algebraMap (A := K) (⟨x i, hm i⟩ : IntermediateField.adjoin F (range g))
  have hle := hi.cardinalMk_le_cRk_of_subset hs
  rw [M.cRk_closure] at hle
  have hcard := hle.trans ((M.cRk_le_cardinalMk _).trans (Cardinal.mk_range_le (f := g)))
  simpa only [Cardinal.mk_range_eq x hx.injective, Cardinal.mk_fintype, Nat.cast_le] using hcard

/-- Compression rules out a real-indexed family of disjoint copies for generic coefficients. -/
theorem generic_of_compress (P : Template) (hu : 0 < P.nu) (h : P.Compress) : P.GenericFree := by
  classical
  intro K _ _ c hc hpl
  obtain ⟨f, hf⟩ := hpl
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hu
  let p (i : ℝ) := f (.inr (i, u))
  have hp : Injective p := by
    intro i j hij
    simpa using f.injective (show f (.inr (i, u)) = f (.inr (j, u)) from hij)
  obtain ⟨d, hd⟩ := exists_uncountable_coordinate p hp
  let t (i : ℝ) := p i d
  let C := IntermediateField.adjoin ℚ (range c)
  have : Countable C := countable_adjoin_range c
  obtain ⟨r, hr⟩ := independent_sample (F := C) t hd P.samp
  have hind : AlgebraicIndependent ℚ (Sum.elim (t ∘ r) c) :=
    hc.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp hr)
  let b : Fin P.samp ↪ ℝ := ⟨r, fun _ _ e => hr.injective (congrArg t e)⟩
  let inc : (P.R ⊕ (Fin P.samp × P.U)) ↪ (P.R ⊕ (ℝ × P.U)) :=
    (Embedding.refl _).sumMap (b.prodMap (Embedding.refl _))
  have hinc (i : Fin P.samp) (v : P.R ⊕ P.U) : inc (P.atCopy i v) = P.atCopy (r i) v := by
    cases v <;> rfl
  obtain ⟨g, hcg, hfg⟩ := h K c (inc.trans f) (by
    intro i e
    change (PolyGraph c).Adj (f (inc (P.atCopy i (P.src e)))) (f (inc (P.atCopy i (P.dst e))))
    rw [hinc, hinc]
    exact hf _ _)
  have hm (i : Fin P.samp ⊕ P.Indices) : Sum.elim (t ∘ r) c i ∈ IntermediateField.adjoin ℚ (range g) := by
    cases i with
    | inl j => exact hfg (.inr (j, u)) d
    | inr j => exact hcg j
  have hle := card_le_of_mem_adjoin hind g hm
  simp only [Fintype.card_sum, Fintype.card_fin, Template.samp] at hle
  omega

end E571
