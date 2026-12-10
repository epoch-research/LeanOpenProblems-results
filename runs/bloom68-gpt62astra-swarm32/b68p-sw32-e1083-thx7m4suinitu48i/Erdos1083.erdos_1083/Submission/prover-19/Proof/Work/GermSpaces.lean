import FormalConjecturesUtil

/-!
# Germs of vanishing linear tests

For `L : X → Module.Dual ℝ W`, `germSpace S L x` consists of the tests whose
values vanish on a neighborhood of `x` within `S`. No regularity of `L` is
assumed, and `S` need not be open or closed.

Finite-dimensionality gives local inclusion of germ spaces, hence local constancy on
rank strata. `countable_image_germSpace` uses second countability only in passing from
local constancy to countability.

For `W = ι → ℝ` with `ι` finite, `projectionCode` is an injective matrix label.
`projectionCodeFormula` turns a first-order ring formula for membership, with any
free parameters, into a formula recognizing the label with the same parameters.
It does not assume the topology or the evaluation family is first-order definable.
-/

namespace Erdos1083.GermSpaces

open Filter Set
open scoped Topology

section Germs

variable {X W : Type*} [TopologicalSpace X] [AddCommGroup W] [Module ℝ W]

/-- The tests vanishing near `x` within `S`. This is defined even for `x ∉ S`. -/
def germSpace (S : Set X) (L : X → Module.Dual ℝ W) (x : X) : Submodule ℝ W where
  carrier := {f | ∀ᶠ y in 𝓝[S] x, L y f = 0}
  zero_mem' := by
    change ∀ᶠ y in 𝓝[S] x, L y 0 = 0
    exact .of_forall fun y ↦ map_zero (L y)
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [hf, hg] with y hy hz
    simp [hy, hz]
  smul_mem' a f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [hf] with y hy
    simp [hy]

/-- Membership is eventual vanishing for the neighborhood-within filter. -/
@[simp] theorem mem_germSpace {S : Set X} {L : X → Module.Dual ℝ W} {x : X} {f : W} :
    f ∈ germSpace S L x ↔ ∀ᶠ y in 𝓝[S] x, L y f = 0 := Iff.rfl

/-- At a point of `S`, every test in the germ space vanishes at the point itself. -/
theorem eval_eq_zero_of_mem_germSpace {S : Set X} {L : X → Module.Dual ℝ W}
    {x : X} {f : W} (hx : x ∈ S) (hf : f ∈ germSpace S L x) : L x f = 0 :=
  (mem_germSpace.mp hf).self_of_nhdsWithin hx

variable [FiniteDimensional ℝ W] (S : Set X) (L : X → Module.Dual ℝ W)

/-- A single ambient neighborhood works simultaneously for the whole germ space:
intersect the neighborhoods for the members of a finite basis. -/
theorem eventually_germSpace_le_nhds (x : X) :
    ∀ᶠ y in 𝓝 x, germSpace S L x ≤ germSpace S L y := by
  let b := Module.finBasis ℝ (germSpace S L x)
  have hb (i) : ∀ᶠ y in 𝓝 x, (b i : W) ∈ germSpace S L y :=
    eventually_nhds_nhdsWithin.mpr (b i).property
  have hspan := (Submodule.span_range_subtype_eq_top_iff _ (fun i ↦ (b i).property)).mp b.span_eq
  filter_upwards [Filter.eventually_all.mpr hb] with y hy
  exact hspan.ge.trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr hy))

/-- In particular the same inclusion holds eventually within `S`. -/
theorem eventually_germSpace_le (x : X) :
    ∀ᶠ y in 𝓝[S] x, germSpace S L x ≤ germSpace S L y :=
  (eventually_germSpace_le_nhds S L x).filter_mono nhdsWithin_le_nhds

/-- In the same ambient neighborhood, equal dimension forces equality of the subspaces. -/
theorem eventually_germSpace_eq_of_finrank_eq (x : X) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℝ (germSpace S L y) = Module.finrank ℝ (germSpace S L x) →
      germSpace S L y = germSpace S L x :=
  (eventually_germSpace_le_nhds S L x).mono fun _ hle hdim ↦
    (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

/-- The points of `S` at which the space of vanishing germs has dimension `n`. -/
def rankStratum (n : ℕ) : Set X := {x | x ∈ S ∧ Module.finrank ℝ (germSpace S L x) = n}

/-- Local constancy is in the *subspace topology* on the stratum. -/
theorem isLocallyConstant_rankStratum (n : ℕ) :
    IsLocallyConstant (fun x : rankStratum S L n ↦ germSpace S L x.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    (eventually_germSpace_eq_of_finrank_eq S L x.val)] with y hy
  exact hy (y.property.2.trans x.property.2.symm)

/-- Every nonempty fiber of a locally constant map meets any dense set. In particular,
its range is countable on a separable domain, with no topology needed on the codomain. -/
theorem countable_range_of_isLocallyConstant {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace.SeparableSpace Y] {f : Y → Z} (hf : IsLocallyConstant f) :
    (Set.range f).Countable := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  refine (hDc.image f).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hyD, hy⟩ := hDd.exists_mem_open (hf.isOpen_fiber (f x)) ⟨x, rfl⟩
  exact ⟨y, hyD, hy⟩

/-- There are at most countably many different spaces of vanishing germs on `S`.
Second countability makes each rank stratum separable, even if it is not open. -/
theorem countable_image_germSpace [SecondCountableTopology X] : (germSpace S L '' S).Countable := by
  have hc (n : ℕ) : (Set.range (fun x : rankStratum S L n ↦ germSpace S L x.val)).Countable :=
    countable_range_of_isLocallyConstant (isLocallyConstant_rankStratum S L n)
  refine (Set.countable_iUnion hc).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_iUnion.mpr ⟨Module.finrank ℝ (germSpace S L x), ⟨⟨x, hx, rfl⟩, rfl⟩⟩

end Germs

section MatrixCode

open WithLp (toLp)

variable {ι : Type*} [Fintype ι]

/-- Use the Euclidean, not the sup, norm on coordinate tuples for the projection. -/
private def euclideanCopy (U : Submodule ℝ (ι → ℝ)) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  U.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The standard-coordinate matrix of the Euclidean orthogonal projection onto `U`. -/
noncomputable def projectionCode (U : Submodule ℝ (ι → ℝ)) : Matrix ι ι ℝ := by
  classical
  exact Matrix.toEuclideanLin.symm (euclideanCopy U).starProjection.toLinearMap

private theorem toLp_projectionCode_mulVec (U : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    toLp 2 ((projectionCode U).mulVec v) = (euclideanCopy U).starProjection (toLp 2 v) := by
  classical
  exact LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
    (euclideanCopy U).starProjection.toLinearMap) (toLp 2 v)

/-- A subspace can be decoded from its matrix by the fixed point equations. -/
theorem projectionCode_mulVec_eq_self_iff (U : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    (projectionCode U).mulVec v = v ↔ v ∈ U := by
  rw [← (WithLp.toLp_injective 2).eq_iff, toLp_projectionCode_mulVec]
  exact Submodule.starProjection_eq_self_iff

/-- Distinct subspaces have distinct matrix labels. -/
theorem projectionCode_injective : Function.Injective (projectionCode (ι := ι)) := by
  intro U V h
  ext v
  rw [← projectionCode_mulVec_eq_self_iff U, ← projectionCode_mulVec_eq_self_iff V, h]

/-- A coordinate description relative to a membership predicate `P`. Each column must
belong to the subspace and have the same dot product with every member `f` as the
corresponding coordinate vector does. The only new polynomial terms are sums of
monomials with coefficient one. -/
def IsProjectionCode (P : (ι → ℝ) → Prop) (A : Matrix ι ι ℝ) : Prop :=
  ∀ j, P (A.col j) ∧ ∀ f, P f → (∑ i, f i * A i j) = f j

private theorem inner_sub_column_eq_zero_iff [DecidableEq ι] (j : ι) (c f : ι → ℝ) :
    inner ℝ (toLp 2 (Pi.single j (1 : ℝ)) - toLp 2 c) (toLp 2 f) = 0 ↔
      (∑ i, f i * c i) = f j := by
  simp only [inner_sub_left, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_single_one,
    sub_eq_zero]
  exact eq_comm

private theorem eq_projectionCode_col_iff (U : Submodule ℝ (ι → ℝ)) (j : ι) (c : ι → ℝ) :
    c = (projectionCode U).col j ↔ c ∈ U ∧ ∀ f ∈ U, (∑ i, f i * c i) = f j := by
  classical
  let E := euclideanCopy U
  have hcol : toLp 2 ((projectionCode U).col j) = E.starProjection (toLp 2 (Pi.single j 1)) := by
    rw [← Matrix.mulVec_single_one, toLp_projectionCode_mulVec]
  constructor
  · rintro rfl
    constructor
    · change toLp 2 ((projectionCode U).col j) ∈ E
      rw [hcol]
      exact E.starProjection_apply_mem _
    · intro f hf
      apply (inner_sub_column_eq_zero_iff j _ f).mp
      rw [hcol]
      exact Submodule.starProjection_inner_eq_zero _ _ (show toLp 2 f ∈ E from hf)
  · rintro ⟨hc, hdot⟩
    apply WithLp.toLp_injective 2
    rw [hcol]
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show toLp 2 c ∈ E from hc)
    intro w hw
    exact (inner_sub_column_eq_zero_iff j c w.ofLp).mpr (hdot _ hw)

/-- The column conditions recognize exactly the chosen projection matrix. -/
theorem isProjectionCode_iff (U : Submodule ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    IsProjectionCode (· ∈ U) A ↔ A = projectionCode U := by
  constructor
  · intro h
    ext i j
    exact congrFun ((eq_projectionCode_col_iff U j (A.col j)).mpr (h j)) i
  · rintro rfl j
    exact (eq_projectionCode_col_iff U j _).mp rfl

/-- Every subspace has exactly one matrix satisfying the coordinate description. -/
theorem existsUnique_projectionCode (U : Submodule ℝ (ι → ℝ)) :
    ∃! A : Matrix ι ι ℝ, IsProjectionCode (· ∈ U) A :=
  ⟨projectionCode U, (isProjectionCode_iff U _).mpr rfl, fun A ↦ (isProjectionCode_iff U A).mp⟩

/-- The matrix labels of all the germ spaces on `S` form a countable set. -/
theorem countable_image_germCode {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (S : Set X) (L : X → Module.Dual ℝ (ι → ℝ)) :
    ((fun x ↦ projectionCode (germSpace S L x)) '' S).Countable := by
  simpa only [Set.image_image] using (countable_image_germSpace S L).image projectionCode

end MatrixCode

section Formula

open FirstOrder Language

variable {α ι : Type*} [Fintype ι]

/-- Syntactic finite sum: addition of terms is not definitionally commutative, so order
it by `toList`. Its realization is the usual order-independent sum. -/
private noncomputable def ringSumTerm (t : ι → Language.ring.Term α) : Language.ring.Term α :=
  (Finset.univ.toList.map t).sum

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem realize_ringSumTerm (t : ι → Language.ring.Term α) (z : α → ℝ) :
    (ringSumTerm t).realize z = ∑ i, (t i).realize z := by
  have go (l : List ι) : (l.map t).sum.realize z = (l.map fun i ↦ (t i).realize z).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  exact (go _).trans (Finset.sum_map_toList _ _)

/-- First-order ring syntax for `IsProjectionCode`, given a formula `φ(p,f)` for
membership. The free variables are the old parameters `p : α → ℝ` and the entries of
one candidate matrix. The finite conjunction is over columns `j`; `iAlls ι` binds
only the real coordinates of `f`. Apart from `φ`, the equations use just variables,
`0`, `+` and `*` (implicit coefficients `1`). -/
noncomputable def projectionCodeFormula (φ : Language.ring.Formula (α ⊕ ι)) :
    Language.ring.Formula (α ⊕ (ι × ι)) :=
  Formula.iInf fun j : ι ↦
    φ.relabel (Sum.map id fun i ↦ (i, j)) ⊓
    Formula.iAlls ι ((φ.relabel (Sum.map Sum.inl id)).imp
      ((ringSumTerm fun i : ι ↦ Term.var (.inr i) * Term.var (.inl (.inr (i, j)))).equal
        (Term.var (.inr j))))

/-- Semantics of the formula, even when the input predicate need not define a subspace. -/
theorem realize_projectionCodeFormula (φ : Language.ring.Formula (α ⊕ ι)) (p : α → ℝ)
    (A : Matrix ι ι ℝ) :
    (projectionCodeFormula φ).Realize (Sum.elim p (Function.uncurry A)) ↔
      IsProjectionCode (fun f ↦ φ.Realize (Sum.elim p f)) A := by
  simp only [projectionCodeFormula, Formula.realize_iInf, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel, Sum.elim_comp_map,
    Function.comp_id, Sum.elim_comp_inl, Formula.realize_equal, realize_ringSumTerm,
    FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr, IsProjectionCode]
  rfl

/-- If `φ(p,·)` defines `U` (for instance `germSpace S L x`), the formula with the
same parameters defines the singleton consisting of the code of `U`. -/
theorem realize_projectionCodeFormula_iff_eq {φ : Language.ring.Formula (α ⊕ ι)} {p : α → ℝ}
    {U : Submodule ℝ (ι → ℝ)} (hφ : ∀ f, φ.Realize (Sum.elim p f) ↔ f ∈ U) (A : Matrix ι ι ℝ) :
    (projectionCodeFormula φ).Realize (Sum.elim p (Function.uncurry A)) ↔ A = projectionCode U := by
  rw [realize_projectionCodeFormula, ← isProjectionCode_iff U A]
  simp only [IsProjectionCode, hφ]

end Formula

end Erdos1083.GermSpaces
