import FormalConjecturesUtil

/-! # Interpolation bound for generic polynomial incidences

A large rooted blow-up over a countable base field cannot have uncountably
many disjoint branches in a graph defined by suitably generic polynomial
coefficients. We use a redundant but convenient basis of bounded-degree
monomials, indexed by words (a letter chooses a variable or the constant `1`).
-/

namespace Erdos571.Lower

open Set Finset Function

/-- Words of length `h` in the constant and `d` variables. -/
abbrev Feature (d h : ℕ) := Fin h → Option (Fin d)

/-- Evaluate a generic polynomial at `x`. -/
def eval {K : Type*} [Field K] {d h : ℕ} (c : Feature d h → K) (x : Fin d → K) : K :=
  ∑ m, (∏ i, (m i).elim 1 x) * c m

private def row {S : Type*} [Field S] {d h : ℕ} (x : Fin d → S) (m : Feature d h) : S :=
  ∏ i, (m i).elim 1 x

/-- Point interpolation for the word basis, by products of linear polynomials. -/
private lemma interpolate {S : Type*} [Field S] {d h : ℕ} (x : Fin h → Fin d → S)
    (hx : Injective x) (j : Fin h) : ∃ c : Feature d h → S,
    ∀ i : Fin h, ∑ m, row (x i) m * c m = if i = j then 1 else 0 := by
  classical
  have line (i : Fin h) : ∃ L : Option (Fin d) → S,
      (∑ p, (p.elim 1 (x j)) * L p) = 1 ∧
        (i ≠ j → (∑ p, (p.elim 1 (x i)) * L p) = 0) := by
    by_cases hij : i = j
    · refine ⟨fun p ↦ p.elim 1 (fun _ ↦ 0), ?_, fun h ↦ False.elim (h hij)⟩
      simp [Fintype.sum_option]
    · have : x i ≠ x j := fun e ↦ hij (hx e)
      obtain ⟨l, hl⟩ := Function.ne_iff.mp this
      have hn : x j l - x i l ≠ 0 := sub_ne_zero.mpr hl.symm
      let L : Option (Fin d) → S := fun p ↦ p.elim (-(x i l) / (x j l - x i l))
        (fun l' ↦ if l' = l then (x j l - x i l)⁻¹ else 0)
      refine ⟨L, ?_, fun _ ↦ ?_⟩
      all_goals
        simp [L, Fintype.sum_option, mul_ite]
        field_simp [hn]; ring
  choose L hL using line
  refine ⟨fun m ↦ ∏ l, L l (m l), fun i ↦ ?_⟩
  change (∑ m : Feature d h, (∏ l, (m l).elim 1 (x i)) * ∏ l, L l (m l)) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l (p : Option (Fin d)) ↦ p.elim 1 (x i) * L l p)]
  by_cases hi : i = j
  · subst i; simp [fun l ↦ (hL l).1]
  · rw [if_neg hi]; exact prod_eq_zero (mem_univ i) ((hL i).2 hi)

/-- Distinct points have linearly independent evaluation functionals. -/
private lemma row_independent {S : Type*} [Field S] {d h : ℕ} (x : Fin h → Fin d → S)
    (hx : Injective x) : LinearIndependent S (fun i ↦ @row S _ d h (x i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  obtain ⟨c, hc⟩ := interpolate x hx j
  have hw' (m : Feature d h) : (∑ i, w i * row (x i) m) = 0 := by
    simpa [Finset.sum_apply] using congrFun hw m
  calc
    w j = ∑ i : Fin h, w i * (if i = j then 1 else 0) := by simp [mul_ite]
    _ = ∑ i : Fin h, w i * ∑ m, row (x i) m * c m := by simp_rw [hc]
    _ = ∑ m, (∑ i : Fin h, w i * row (x i) m) * c m := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hw']


/-- Evaluations at `h` distinct points with coordinates and values in `S` save at
least `h` generators in the span of the polynomial coefficients together with `1`. -/
private lemma coefficients_span {S K : Type*} [Field S] [Field K] [Algebra S K] {d h : ℕ}
    (x : Fin h → Fin d → S) (hx : Injective x) (c : Feature d h → K) (y : Fin h → S)
    (hy : ∀ i, eval c (algebraMap S K ∘ x i) = algebraMap S K (y i)) :
    ∃ e : ℕ, e + h ≤ Fintype.card (Feature d h) + 1 ∧ ∃ u : Fin e → K,
        ∀ m, c m ∈ Submodule.span S (Set.range u) := by
  classical
  let C : Option (Feature d h) → K := fun o ↦ o.elim 1 c
  let L := Fintype.linearCombination S C
  have hrow (i : Fin h) (m : Feature d h) :
      algebraMap S K (row (x i) m) = row (algebraMap S K ∘ x i) m := by
    simp only [row, map_prod]
    congr 1; ext l
    cases m l <;> simp
  let v : Fin h → Option (Feature d h) → S := fun i o ↦ o.elim (-y i) (row (x i))
  have hv (i : Fin h) : v i ∈ L.ker := by
    change Fintype.linearCombination S C (v i) = 0
    simp only [Fintype.linearCombination_apply, Fintype.sum_option, v, C, Option.elim_none,
      Option.elim_some, Algebra.smul_def, map_neg, mul_one, hrow]
    change -(algebraMap S K (y i)) + eval c (algebraMap S K ∘ x i) = 0
    rw [hy, neg_add_cancel]
  let w (i : Fin h) : L.ker := ⟨v i, hv i⟩
  have hw : LinearIndependent S w := LinearIndependent.of_comp L.ker.subtype <|
    LinearIndependent.of_comp (LinearMap.funLeft S S some) (row_independent x hx)
  have hn := L.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_option] at hn
  have hh : h ≤ Module.finrank S L.ker := by simpa using hw.fintype_card_le_finrank
  let b := Module.finBasis S L.range
  refine ⟨_, by omega, fun i ↦ b i, fun m ↦ ?_⟩
  have hmem : c m ∈ L.range := by
    use Pi.single (some m) 1
    simp [L, C, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  let z : L.range := ⟨c m, hmem⟩
  apply (Submodule.mem_span_range_iff_exists_fun S).mpr
  exact ⟨fun i ↦ b.repr z i, by simpa only [map_sum, map_smul, Submodule.subtype_apply, z] using congrArg L.range.subtype (b.sum_repr z)⟩


/-- Algebraic independence implies the usual parameter-counting inequality. -/
private lemma card_le_generators {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι τ : Type*} [Fintype ι] [Fintype τ] {p : ι → K} (hp : AlgebraicIndependent F p)
    (v : τ → K) (hv : ∀ i, p i ∈ IntermediateField.adjoin F (Set.range v)) :
    Fintype.card ι ≤ Fintype.card τ := by
  classical
  let M := AlgebraicIndependent.matroid F K
  have hI : M.Indep (Set.range p) := hp.to_subtype_range
  have hsub : Set.range p ⊆ M.closure (Set.range v) := by
    rintro _ ⟨i, rfl⟩
    dsimp only [M]
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
      ← IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_algebraMap (A := K) (⟨p i, hv i⟩ : IntermediateField.adjoin F (Set.range v))
  have h := calc
    ENat.card ι ≤ (Set.range p).encard := hp.injective.encard_range
    _ ≤ M.eRk (M.closure (Set.range v)) := hI.encard_le_eRk_of_subset hsub
    _ = M.eRk (Set.range v) := M.eRk_closure_eq _
    _ ≤ (Set.range v).encard := M.eRk_le_encard _
    _ ≤ ENat.card τ := by simpa using Set.encard_image_le v Set.univ
  simpa [ENat.card_eq_coe_fintype_card] using h

/-- Parameter-counting obstruction. The `a` polynomials have independent coefficients,
as well as `l` independent extra coordinates. The allowed vertex-coordinate field has
at most `card ν` generators, so the equations at the `h` distinct points force
`l + a * h ≤ card ν + a`. -/
theorem incidence_bound {F K : Type*} [Field F] [Field K] [Algebra F K]
    {a d h l : ℕ} {ν : Type*} [Fintype ν] (c : Fin a × Feature d h → K)
    (z : Fin l → K) (hz : AlgebraicIndependent F (Sum.elim z c)) (v : ν → K)
    (hzmem : ∀ j, z j ∈ IntermediateField.adjoin F (Set.range v)) (x : Fin h → Fin d → K)
    (hx : Injective x) (hxmem : ∀ i j, x i j ∈ IntermediateField.adjoin F (Set.range v))
    (hy : ∀ i j, eval (fun m ↦ c (j, m)) (x i) ∈ IntermediateField.adjoin F (Set.range v)) :
    l + a * h ≤ Fintype.card ν + a := by
  classical
  let S := IntermediateField.adjoin F (Set.range v)
  let x' : Fin h → Fin d → S := fun i j ↦ ⟨x i j, hxmem i j⟩
  have hx' : Injective x' := fun _ _ eq ↦ hx (funext fun j ↦ congrArg Subtype.val (congrFun eq j))
  have save (j : Fin a) := coefficients_span x' hx' (fun m ↦ c (j,m))
    (fun i ↦ (⟨_, hy i j⟩ : S)) (fun _ ↦ rfl)
  choose e he u hu using save
  let V := ν ⊕ ((j : Fin a) × Fin (e j))
  let v' : V → K := Sum.elim v (fun p ↦ u p.1 p.2)
  let S' := IntermediateField.adjoin F (Set.range v')
  have hs : S ≤ S' := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F (Set.range v') ⟨Sum.inl i, rfl⟩)
  have hcard := card_le_generators hz v' (by
    intro p
    rcases p with j | ⟨j,m⟩
    · exact hs (hzmem j)
    · obtain ⟨coeff,hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp (hu j m)
      change c (j, m) ∈ S'
      rw [← hcoeff]
      refine S'.sum_mem fun i _ ↦ S'.mul_mem (hs (coeff i).2) ?_
      exact IntermediateField.subset_adjoin F (Set.range v') ⟨Sum.inr ⟨j,i⟩, rfl⟩)
  simp only [V, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_sigma] at hcard
  have hsum := Finset.sum_le_sum (s := univ) (fun j _ ↦ he j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_one] at hsum
  simp only [Nat.cast_id] at hsum
  omega


/-- From uncountably many distinct finite tuples, we can choose any prescribed number
of tuples, selecting a coordinate from each such that the selected coordinates are
algebraically independent together with the original parameters. -/
theorem pick_coordinates {F K : Type*} [Field F] [Field K] [Algebra F K] [Countable F]
    {I : Type*} [Uncountable I] {P J : Type*} [Fintype P] [Fintype J]
    {c : P → K} (hc : AlgebraicIndependent F c) (w : I → J → K) (hw : Injective w)
    (k : ℕ) : ∃ (σ : Fin k → I) (j : Fin k → J), Injective σ ∧
        AlgebraicIndependent F (Sum.elim (fun i ↦ w (σ i) (j i)) c) := by
  classical
  induction k with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, isEmptyElim, ?_⟩
    convert! hc.comp (Equiv.emptySum (Fin 0) P) (Equiv.emptySum ..).injective using 1
    ext (i | j)
    · exact Fin.elim0 i
    · rfl
  | succ k ih =>
    obtain ⟨σ,j,hσ,hj⟩ := ih
    let old := Sum.elim (fun i ↦ w (σ i) (j i)) c
    let S := Algebra.adjoin F (Set.range old)
    have : Countable S := by
      dsimp only [S]
      rw [Algebra.adjoin_range_eq_range_aeval]
      let : Countable (MvPolynomial (Fin k ⊕ P) F) :=
        Function.Injective.countable (f := AddMonoidAlgebra.coeff) (fun _ _ he ↦ congrArg AddMonoidAlgebra.ofCoeff he)
      exact AlgHom.rangeRestrict_surjective _ |>.countable
    let bad : Set K := {z | IsAlgebraic S z} ∪ Set.range (fun t : Fin k × J ↦ w (σ t.1) t.2)
    have hbad : bad.Countable := (Algebraic.countable S K).union (Set.countable_range _)
    have hex : ∃ i l, w i l ∉ bad := by
      by_contra! hh
      let := hbad.to_subtype
      let f (i : I) (l : J) : bad := ⟨w i l, hh i l⟩
      have hf : Injective f := by
        intro i j he; exact hw (funext fun l ↦ congrArg Subtype.val (congrFun he l))
      exact Uncountable.not_countable (α := I) hf.countable
    obtain ⟨i,l,h⟩ := hex
    have hfresh : i ∉ Set.range σ := by
      rintro ⟨t,rfl⟩; exact h (Or.inr ⟨(t,l),rfl⟩)
    have htr : Transcendental S (w i l) := fun hAlg ↦ h (Or.inl hAlg)
    let O : Fin (k+1) ⊕ P → Option (Fin k ⊕ P) := Sum.elim
      (Fin.cons none (fun t ↦ some (Sum.inl t))) (fun p ↦ some (Sum.inr p))
    have hO : Injective O := by
      rintro (s|p) (t|q) eq
      · cases s using Fin.cases <;> cases t using Fin.cases <;> simp_all [O]
      · cases s using Fin.cases <;> simp_all [O]
      · cases t using Fin.cases <;> simp_all [O]
      · simpa [O] using eq
    refine ⟨Fin.cons i σ, Fin.cons l j, Fin.cons_injective_iff.mpr ⟨hfresh,hσ⟩, ?_⟩
    convert! (((hj.option_iff_transcendental _).mpr htr).comp O hO) using 1
    ext (s | p)
    · cases s using Fin.cases <;> rfl
    · rfl


/-- The vertex of a branch indexed by `i`, from either the shared tuple or its own tuple. -/
abbrev placed {R A I β : Type*} (z : R → β) (w : I → A → β) (i : I) : R ⊕ A → β :=
  Sum.elim z (w i)

/-- On the left side, the first `a` coordinates are determined by the other coordinates
and by all the coordinates of the right vertex. -/
abbrev edgeInput {K : Type*} {a s : ℕ} (x y : Fin (a+s) → K) : Fin (s+(a+s)) → K :=
  Fin.append (x ∘ Fin.natAdd a) y

/-- Uncountably many disjoint rooted branches cannot occur for generic coefficients.
Unused or duplicated shared coordinates are harmless. -/
theorem not_uncountable_placement {F K : Type*} [Field F] [Field K] [Algebra F K] [Countable F]
    {I : Type*} [Uncountable I] {r a s : ℕ} (l t : Fin (a+s) → Fin r ⊕ Fin a)
    (c : Fin a × Feature (s+(a+s)) (((a+s)*r + a + 1)*(a+s)) → K)
    (hc : AlgebraicIndependent F c) (z : Fin r → Fin (a+s) → K)
    (w : I → Fin a → Fin (a+s) → K) (hw : Injective w)
    (hp : Injective fun p : I × Fin (a+s) ↦ (placed z w p.1 (l p.2), placed z w p.1 (t p.2)))
    (he : ∀ i e j, eval (fun m ↦ c (j,m))
        (edgeInput (a := a) (placed z w i (l e)) (placed z w i (t e))) = placed z w i (l e) (Fin.castAdd s j)) :
    False := by
  classical
  let k := (a+s)*r + a + 1
  let ww (i : I) (p : Fin a × Fin (a+s)) := w i p.1 p.2
  have hww : Injective ww := by
    intro i i' eq; exact hw (funext fun j ↦ funext fun v ↦ congrFun eq (j,v))
  obtain ⟨σ,jp,hσ,hAI⟩ := pick_coordinates hc ww hww k
  let v : (Fin r ⊕ Fin k × Fin a) × Fin (a+s) → K := fun (v,j) ↦
    v.elim (fun m ↦ z m j) (fun p ↦ w (σ p.1) p.2 j)
  let S := IntermediateField.adjoin F (Set.range v)
  have hm (i : Fin k) (p : Fin r ⊕ Fin a) (j : Fin (a+s)) : placed z w (σ i) p j ∈ S := by
    rcases p with q|u
    · exact IntermediateField.subset_adjoin F (Set.range v) ⟨(Sum.inl q,j),rfl⟩
    · exact IntermediateField.subset_adjoin F (Set.range v) ⟨(Sum.inr (i,u),j),rfl⟩
  let input (p : Fin k × Fin (a+s)) :=
    edgeInput (a := a) (placed z w (σ p.1) (l p.2)) (placed z w (σ p.1) (t p.2))
  have hx : Injective input := by
    rintro ⟨i,e⟩ ⟨i',e'⟩ eq
    have h1 : (σ i, e) = (σ i', e') := hp (Prod.ext (funext fun n ↦ ?_) (funext fun j ↦ ?_))
    · exact Prod.ext (hσ (congrArg Prod.fst h1)) (congrArg (fun p : I × Fin (a+s) ↦ p.2) h1)
    · refine Fin.addCases ?_ ?_ n
      · intro j
        exact (he (σ i) e j).symm.trans ((congrArg (eval fun m ↦ c (j,m)) eq).trans (he (σ i') e' j))
      · intro j
        exact (Fin.append_left _ _ j).symm.trans ((congrFun eq _).trans (Fin.append_left _ _ j))
    · exact (Fin.append_right _ _ j).symm.trans ((congrFun eq _).trans (Fin.append_right _ _ j))
  let ϵ : Fin (k*(a+s)) ≃ (Fin k × Fin (a+s)) := finProdFinEquiv.symm
  have hi := incidence_bound c (fun i ↦ ww (σ i) (jp i)) hAI v (fun i ↦ hm i (Sum.inr (jp i).1) (jp i).2)
    (input ∘ ϵ) (hx.comp ϵ.injective) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hi
    dsimp only [k] at hi
    nlinarith
  · refine Fin.addCases (fun n ↦ ?_) (fun n ↦ ?_) j
    · simpa only [Function.comp_apply, input, edgeInput, Fin.append_left] using hm (ϵ i).1 (l (ϵ i).2) (Fin.natAdd a n)
    · simpa only [Function.comp_apply, input, edgeInput, Fin.append_right] using hm (ϵ i).1 (t (ϵ i).2) n
  · exact (he (σ (ϵ i).1) (ϵ i).2 j) ▸ hm (ϵ i).1 (l (ϵ i).2) (Fin.castAdd s j)

end Erdos571.Lower
