import Submission.DistanceEstimateImports

/-! # Simultaneous Normalization and its supporting estimates -/

section File_DifferentialRigidity
/-  # Rigidity of null graphs in a split quadratic space -/
namespace Erdos1083.DifferentialRigidity
theorem zero_of_symm_skew {ι F : Type*} [Field F] [CharZero F]
    (A : ι → ι → ι → F)
    (hs : ∀ i j k, A i j k = A j i k)
    (ha : ∀ i j k, A i j k + A i k j = 0)
    (i j k : ι) : A i j k = 0 := by
  have hh : (2 : F) * A i j k = 0 := by
    linear_combination hs i j k + ha j i k - hs j k i - ha k j i + hs k i j + ha i k j
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
section Field
variable {k F ι : Type*} [CommRing k] [Field F] [CharZero F] [Algebra k F]
variable (D : ι → Derivation k F F)
theorem skewJacobian_second {Y : ι → F}
    (hcomm : ∀ i j a, D i (D j (Y a)) = D j (D i (Y a)))
    (hskew : ∀ i j, D i (Y j) + D j (Y i) = 0)
    (i j a : ι) : D i (D j (Y a)) = 0 := by
  apply zero_of_symm_skew (fun u v w => D u (D v (Y w))) hcomm _ i j a
  intro u v w
  simpa only [map_add, map_zero] using congrArg (D u) (hskew v w)
omit [CharZero F] in
theorem affine_of_second_zero [Fintype ι] [DecidableEq ι] {x Y : ι → F}
    (hx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hsecond : ∀ i j a, D i (D j (Y a)) = 0) :
    ∃ (U : Matrix ι ι F) (b : ι → F),
      (∀ i j a, D i (U j a) = 0) ∧ (∀ i a, D i (b a) = 0) ∧
      (∀ j a, U j a = D j (Y a)) ∧ ∀ a, Y a = b a + ∑ j, x j * U j a := by
  refine ⟨(fun j a => D j (Y a)), (fun a => Y a - ∑ j, x j * D j (Y a)), hsecond, ?_,
    fun _ _ => rfl, fun _ => (sub_add_cancel _ _).symm⟩
  intro i a
  simp [map_sum, hx, hsecond, smul_eq_mul, mul_ite]
theorem skewJacobian_affine [Fintype ι] [DecidableEq ι] {x Y : ι → F}
    (hx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j a, D i (D j (Y a)) = D j (D i (Y a)))
    (hskew : ∀ i j, D i (Y j) + D j (Y i) = 0) :
    ∃ (U : Matrix ι ι F) (b : ι → F),
      (∀ i j a, D i (U j a) = 0) ∧ (∀ i a, D i (b a) = 0) ∧
      (∀ i j, U i j + U j i = 0) ∧ ∀ a, Y a = b a + ∑ j, x j * U j a := by
  obtain ⟨U, b, hU, hb, hUY, ha⟩ := affine_of_second_zero D hx (skewJacobian_second D hcomm hskew)
  exact ⟨U, b, hU, hb, fun i j => by simpa only [hUY] using hskew i j, ha⟩
end Field
end Erdos1083.DifferentialRigidity
end File_DifferentialRigidity

section File_CoordinateDerivations
/-  # Coordinate derivations for function fields in characteristic zero -/
namespace Erdos1083.CoordinateDerivations
open Module MvPolynomial
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
theorem exists_basis {x : ι → F} (h : IsTranscendenceBasis k x) :
    ∃ b : Basis ι F Ω[F⁄k], ∀ i, b i = KaehlerDifferential.D k F (x i) := by
  let A := MvPolynomial ι k
  let B := IntermediateField.adjoin k (Set.range x)
  let e := h.1.aevalEquivField
  let : Algebra A B := (e.toRingHom.comp (algebraMap A (FractionRing A))).toAlgebra
  let eA : FractionRing A ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl
  let : IsFractionRing A B := IsFractionRing.of_algEquiv eA
  let : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  have heval (a : A) : algebraMap A F a = aeval x a := h.1.aevalEquivField_algebraMap_apply_coe a
  let : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun t => (heval (.C t)).trans (aeval_C x t) |>.symm
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let : Algebra.IsAlgebraic B F := h.isAlgebraic_field
  let : Algebra.FormallyEtale B F := Algebra.FormallyEtale.of_isSeparable B F
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.comp A B F
  refine ⟨IsBaseChange.basis (KaehlerDifferential.mvPolynomialBasis k ι)
    (KaehlerDifferential.isBaseChange_of_formallyEtale k A F), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
    heval, aeval_X]
noncomputable def basis {x : ι → F} (h : IsTranscendenceBasis k x) : Basis ι F Ω[F⁄k] :=
  (exists_basis h).choose
@[simp] theorem basis_apply {x : ι → F} (h : IsTranscendenceBasis k x) (i : ι) :
    basis h i = KaehlerDifferential.D k F (x i) := (exists_basis h).choose_spec i
noncomputable def coordDer {x : ι → F} (h : IsTranscendenceBasis k x) (i : ι) :
    Derivation k F F := ((basis h).coord i).compDer (KaehlerDifferential.D k F)
@[simp] theorem coordDer_apply_coord [DecidableEq ι] {x : ι → F}
    (h : IsTranscendenceBasis k x) (i j : ι) :
    coordDer h i (x j) = if i = j then 1 else 0 := by
  change (basis h).repr (KaehlerDifferential.D k F (x j)) i = _
  rw [← basis_apply h, Basis.repr_self_apply]
  by_cases he : i = j <;> simp [he, eq_comm]
theorem ext {x : ι → F} (h : IsTranscendenceBasis k x) {M : Type*}
    [AddCommGroup M] [Module F M] [Module k M] [IsScalarTower k F M]
    (D₁ D₂ : Derivation k F M) (hh : ∀ i, D₁ (x i) = D₂ (x i)) : D₁ = D₂ := by
  have he : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    apply (basis h).ext
    intro i
    simpa using hh i
  rw [← D₁.liftKaehlerDifferential_comp, he, D₂.liftKaehlerDifferential_comp]
theorem coordDer_comm {x : ι → F} (h : IsTranscendenceBasis k x) (i j : ι) (a : F) :
    coordDer h i (coordDer h j a) = coordDer h j (coordDer h i a) := by
  classical
  have he : ⁅coordDer h i, coordDer h j⁆ = 0 := by
    apply ext h
    intro v
    simp only [Derivation.commutator_apply, coordDer_apply_coord, Derivation.zero_apply]
    split <;> split <;> simp
  simpa [Derivation.commutator_apply, sub_eq_zero] using congrArg (fun D : Derivation k F F => D a) he
theorem isAlgebraic_of_D_eq_zero {a : F} (hzero : KaehlerDifferential.D k F a = 0) :
    IsAlgebraic k a := by
  by_contra ht
  have h : AlgebraicIndepOn k id ({a} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨a, Set.mem_singleton a⟩ : ({a} : Set F))).2 ht
  obtain ⟨t, hat, htb⟩ := exists_isTranscendenceBasis_superset h
  let i : t := ⟨a, hat (Set.mem_singleton a)⟩
  exact (basis htb).ne_zero i ((basis_apply htb i).trans hzero)
theorem constants_iff [IsAlgClosed k] {x : ι → F} (h : IsTranscendenceBasis k x) (a : F) :
    (∀ i, coordDer h i a = 0) ↔ ∃ t : k, algebraMap k F t = a := by
  constructor
  · intro hz
    have hzero : KaehlerDifferential.D k F a = 0 := by
      apply (basis h).ext_elem
      intro i
      rw [map_zero, Finsupp.zero_apply]
      exact hz i
    have hm : a ∈ algebraicClosure k F := mem_algebraicClosure_iff.mpr (isAlgebraic_of_D_eq_zero hzero)
    rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F), IntermediateField.mem_bot] at hm
  · rintro ⟨t, rfl⟩ i
    exact (coordDer h i).map_algebraMap t
theorem existsUnique_derivation {x : ι → F} (h : IsTranscendenceBasis k x) (v : ι → F) :
    ∃! D : Derivation k F F, ∀ i, D (x i) = v i := by
  let D := ((basis h).constr F v).compDer (KaehlerDifferential.D k F)
  have hD (i : ι) : D (x i) = v i := by
    change (basis h).constr F v (KaehlerDifferential.D k F (x i)) = v i
    rw [← basis_apply h, Basis.constr_basis]
  exact ⟨D, hD, fun E hE => ext h E D fun i => (hE i).trans (hD i).symm⟩
theorem affine_skew_over_base [IsAlgClosed k] [Fintype ι] {x Y : ι → F}
    (h : IsTranscendenceBasis k x) (hskew : ∀ i j, coordDer h i (Y j) + coordDer h j (Y i) = 0) :
    ∃ (U : Matrix ι ι k) (b : ι → k), (∀ i j, U i j + U j i = 0) ∧
      ∀ j, Y j = algebraMap k F (b j) + ∑ i, x i * algebraMap k F (U i j) := by
  classical
  have : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨V, c, hV, hc, hvv, he⟩ := DifferentialRigidity.skewJacobian_affine (coordDer h)
    (coordDer_apply_coord h) (fun _ _ a => coordDer_comm h _ _ (Y a)) hskew
  choose U hU using (fun i j => (constants_iff h (V i j)).mp fun l => hV l i j)
  choose b hb using (fun j => (constants_iff h (c j)).mp fun l => hc l j)
  refine ⟨U, b, ?_, ?_⟩
  · intro i j
    apply (algebraMap k F).injective
    simpa only [map_add, hU, map_zero] using hvv i j
  · intro j
    simpa only [hb, hU] using he j
end Erdos1083.CoordinateDerivations
end File_CoordinateDerivations

section File_DifferentialRank
/-  # Algebraic independence and differential rank -/
namespace Erdos1083.DifferentialRank
open Module Set
open Erdos1083.CoordinateDerivations
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
theorem linearIndependent_D_of_algebraicIndependent {y : ι → F} (hy : AlgebraicIndependent k y) :
    LinearIndependent F (fun i => KaehlerDifferential.D k F (y i)) := by
  obtain ⟨t, hsub, hb⟩ := exists_isTranscendenceBasis_superset (s := range y) hy.to_subtype_range
  let f : ι → t := fun i => ⟨y i, hsub (mem_range_self i)⟩
  have hfi : Function.Injective f := fun i j he => hy.injective (congrArg Subtype.val he)
  simpa only [Function.comp_def, basis_apply] using (basis hb).linearIndependent.comp f hfi
open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem algebraicIndependent_of_linearIndependentD_finite [Finite ι] {y : ι → F}
    (hdy : LinearIndependent F (fun i => KaehlerDifferential.D k F (y i))) :
    AlgebraicIndependent k y := by
  classical
  let _ := Fintype.ofFinite ι
  let E := IntermediateField.adjoin k (range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have topE : IntermediateField.adjoin k (range v) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have algE : Algebra.IsAlgebraic (IntermediateField.adjoin k (range v)) E := by
    rw [topE]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range v)) E := IntermediateField.isAlgebraic_adjoin_iff_top.mp algE
  obtain ⟨s, hsv, hsb⟩ := exists_isTranscendenceBasis_subset (R := k) (range v)
  have : Finite s := (Set.finite_range v).subset hsv
  let _ := Fintype.ofFinite s
  have hli : LinearIndependent E (fun i => KaehlerDifferential.D k E (v i)) := by
    apply LinearIndependent.of_comp (KaehlerDifferential.map k k E F)
    simp only [Function.comp_def, KaehlerDifferential.map_D]
    apply LinearIndependent.restrict_scalars' E (K := F)
    exact hdy
  have : FiniteDimensional E Ω[E⁄k] := Module.Finite.of_basis (basis hsb)
  have hle : Fintype.card ι ≤ Fintype.card s := by
    rw [← Module.finrank_eq_card_basis (basis hsb)]
    exact hli.fintype_card_le_finrank
  choose f hf using fun i : s => hsv i.property
  have hf_inj : Function.Injective f := fun i j hij => Subtype.ext <| (hf i).symm.trans (hij ▸ hf j)
  have hf_surj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, (Fintype.card_le_of_injective f hf_inj).antisymm hle⟩).2
  let g := Function.surjInv hf_surj
  have hr := Function.rightInverse_surjInv hf_surj
  have hai := (hsb.1.comp g hr.injective).map' E.val.injective
  have hfun : E.val ∘ Subtype.val ∘ g = y := by
    funext i
    change ((g i : s) : F) = y i
    have hie : f (g i) = i := hr i
    have hi' : v i = ((g i : s) : E) := (congrArg v hie.symm).trans (hf (g i))
    exact congrArg Subtype.val hi'.symm
  simpa only [hfun] using hai
theorem algebraicIndependent_iff_linearIndependent_D (y : ι → F) :
    AlgebraicIndependent k y ↔ LinearIndependent F (fun i => KaehlerDifferential.D k F (y i)) := by
  refine ⟨linearIndependent_D_of_algebraicIndependent, fun h => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Finite t := ht
  exact algebraicIndependent_of_linearIndependentD_finite (h.comp _ Subtype.val_injective)
noncomputable def jac {τ : Type*} {x : ι → F} (h : IsTranscendenceBasis k x) (y : τ → F) :
    Matrix τ ι F := fun j i => coordDer h i (y j)
theorem algebraicIndependent_iff_rows [Finite ι] {τ : Type*} {x : ι → F}
    (h : IsTranscendenceBasis k x) (y : τ → F) :
    AlgebraicIndependent k y ↔ LinearIndependent F (jac h y).row := by
  rw [algebraicIndependent_iff_linearIndependent_D]
  have he := (basis h).equivFun.toLinearMap.linearIndependent_iff
    (v := fun j => KaehlerDifferential.D k F (y j)) (basis h).equivFun.ker
  have hfun : (jac h y).row = (fun j k => (basis h).repr (KaehlerDifferential.D _ F (y j)) k) := by
    funext j i
    rfl
  rw [hfun]
  simpa only [Function.comp_def, LinearEquiv.coe_coe, Basis.equivFun_apply] using he.symm
theorem algebraicIndependent_iff_rank [Fintype ι] {τ : Type*} [Fintype τ] {x : ι → F}
    (h : IsTranscendenceBasis k x) (y : τ → F) :
    AlgebraicIndependent k y ↔ (jac h y).rank = Fintype.card τ := by
  rw [algebraicIndependent_iff_rows h, linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_row]
  exact eq_comm
end Erdos1083.DifferentialRank
end File_DifferentialRank

section File_WittPivot
/-  # Maximal-null affine subvarieties in a split quadratic space -/
namespace Erdos1083.WittPivot
open Module Submodule Set
section Linear
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
theorem exists_pick (a b : ι → V) (hgen : span K (range a ∪ range b) = ⊤)
    (hnull : ∀ l : V →ₗ[K] K, ∑ i, (l (a i) • b i + l (b i) • a i) = 0) :
    ∃ s : Finset ι, span K (range (s.piecewise a b)) = ⊤ := by
  classical
  obtain ⟨S, _, _, hs, hli⟩ := exists_linearIndepOn_extension (v := a) (linearIndepOn_empty K _) (empty_subset (univ : Set ι))
  let s := S.toFinset
  have hIs : LinearIndepOn K a (↑s : Set ι) := by simpa only [s, Set.coe_toFinset] using hli
  have has : range a ⊆ span K (a '' (↑s : Set ι)) := by simpa only [Set.image_univ, s, Set.coe_toFinset] using hs
  let W := span K (range (s.piecewise a b))
  refine ⟨s, (Submodule.dualAnnihilator_eq_bot_iff (W := W)).mp (eq_bot_iff.mpr ?_)⟩
  intro l hl
  have hl0 : ∀ v ∈ W, l v = 0 := (Submodule.mem_dualAnnihilator l).mp hl
  have hla : ∀ i, l (a i) = 0 := by
    have hw : span K (a '' (↑s : Set ι)) ≤ W := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, Finset.piecewise_eq_of_mem _ _ _ hi⟩
    exact fun i => hl0 _ (hw (has (mem_range_self i)))
  have hlb0 : ∀ i ∉ s, l (b i) = 0 := by
    intro i hi
    exact hl0 _ (subset_span ⟨i, Finset.piecewise_eq_of_notMem _ _ _ hi⟩)
  have hsum : ∑ i ∈ s, l (b i) • a i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (f := fun i => l (b i) • a i) (fun i _ hi => by rw [hlb0 i hi, zero_smul])]
    simpa only [hla, zero_smul, zero_add] using hnull l
  have hlb : ∀ i, l (b i) = 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact linearIndepOn_finset_iff.mp hIs _ hsum i hi
    · exact hlb0 i hi
  have hh : span K (range a ∪ range b) ≤ LinearMap.ker l := by
    rw [span_le, Set.union_subset_iff]
    exact ⟨fun _ ⟨i, hi⟩ => hi ▸ hla i, fun _ ⟨i, hi⟩ => hi ▸ hlb i⟩
  rw [hgen, top_le_iff, LinearMap.ker_eq_top] at hh
  exact (Submodule.mem_bot K).mpr hh
end Linear
open Erdos1083.CoordinateDerivations Erdos1083.DifferentialRank
section Field
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
theorem span_D_generators (S : Set F) [Algebra.IsAlgebraic (Algebra.adjoin k S) F] :
    span F (KaehlerDifferential.D k F '' S) = ⊤ := by
  obtain ⟨s, hs, h⟩ := exists_isTranscendenceBasis_subset (R := k) S
  apply top_unique
  rw [← (basis h).span_eq]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hs i.property, (basis_apply h i).symm⟩
def NullTangent [Fintype ι] (x y : ι → F) : Prop :=
  ∀ D E : Derivation k F F, ∑ i, (D (x i) * E (y i) + D (y i) * E (x i)) = 0
variable [Fintype ι] [DecidableEq ι]
omit [CharZero k] in
theorem NullTangent.pick {x y : ι → F} (hn : NullTangent (k := k) x y) (s : Finset ι) :
    NullTangent (k := k) (s.piecewise x y) (s.piecewise y x) := by
  intro D E
  rw [← hn D E]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, add_comm]
theorem affine_maximal_null [IsAlgClosed k] {z x y : ι → F} (hz : IsTranscendenceBasis k z)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) F]
    (hn : NullTangent (k := k) x y) :
    ∃ (s : Finset ι) (U : Matrix ι ι k) (b : ι → k), IsTranscendenceBasis k (s.piecewise x y) ∧
      (∀ i j, U i j + U j i = 0) ∧ ∀ j, (s.piecewise y x) j = algebraMap k F (b j) +
          ∑ i, (s.piecewise x y) i * algebraMap k F (U i j) := by
  classical
  let d := KaehlerDifferential.D k F
  have hgen : span F (range (d ∘ x) ∪ range (d ∘ y)) = ⊤ := by
    rw [Set.range_comp, Set.range_comp, ← Set.image_union]
    exact span_D_generators _
  have hnull (l : Ω[F⁄k] →ₗ[F] F) : ∑ i, (l (d (x i)) • d (y i) + l (d (y i)) • d (x i)) = 0 := by
    apply (forall_dual_apply_eq_zero_iff F _).mp
    intro m
    simp only [map_sum, map_add, LinearMap.map_smul, smul_eq_mul]
    exact hn (l.compDer d) (m.compDer d)
  obtain ⟨s, hs⟩ := exists_pick (d ∘ x) (d ∘ y) hgen hnull
  let p := s.piecewise x y
  let q := s.piecewise y x
  have heq : s.piecewise (d ∘ x) (d ∘ y) = d ∘ p := by
    funext i
    by_cases hi : i ∈ s <;> simp [p, Finset.piecewise, hi]
  have hpi : AlgebraicIndependent k p := by
    apply (algebraicIndependent_iff_linearIndependent_D _).mpr
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [heq] at hs
      exact hs.ge
    · exact (Module.finrank_eq_card_basis (basis hz)).symm
  have hp := hpi.isTranscendenceBasis_of_lift_trdeg_le_of_finite hz.lift_cardinalMk_eq_trdeg.ge
  have hnp : NullTangent (k := k) p q := hn.pick s
  have hskew (i j : ι) : coordDer hp i (q j) + coordDer hp j (q i) = 0 := by
    have he := hnp (coordDer hp i) (coordDer hp j)
    simpa [ite_mul, mul_ite, Finset.sum_add_distrib, add_comm] using he
  obtain ⟨U, b, hu, hy⟩ := affine_skew_over_base (Y := q) hp hskew
  exact ⟨s, U, b, hp, hu, hy⟩
structure Plane (k ι : Type*) [Field k] where
  s : Finset ι
  U : Matrix ι ι k
  b : ι → k
  skew : ∀ i j, U i j + U j i = 0
namespace Plane
def p (W : Plane k ι) (x y : ι → F) : ι → F := W.s.piecewise (x + y) (x - y)
def q (W : Plane k ι) (x y : ι → F) : ι → F := W.s.piecewise (x - y) (x + y)
def Rel (W : Plane k ι) (x y : ι → F) : Prop :=
  ∀ j, W.q x y j = algebraMap k F (W.b j) + ∑ i, W.p x y i * algebraMap k F (W.U i j)
omit [DecidableEq ι] in
theorem skew_self (W : Plane k ι) (a : ι → F) :
    ∑ j, a j * (∑ i, a i * algebraMap k F (W.U i j)) = 0 := by
  have hs (i j : ι) : algebraMap k F (W.U i j) + algebraMap k F (W.U j i) = 0 := by
    rw [← map_add, W.skew, map_zero]
  simp_rw [Finset.mul_sum]
  have he : (∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) =
      -(∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show algebraMap k F (W.U j i) = - algebraMap k F (W.U i j) from eq_neg_of_add_eq_zero_left (hs j i)]
    ring
  have : CharZero F := Algebra.charZero_of_charZero k F
  suffices (2 : F) * (∑ j, ∑ i, a j * (a i * algebraMap k F (W.U i j))) = 0 from
    (mul_eq_zero.mp this).resolve_left (by norm_num)
  linear_combination he
theorem eq_sum_sq (W : Plane k ι) {x y x' y' : ι → F}
    (hz : W.Rel x y) (hz' : W.Rel x' y') :
    ∑ j, (x j - x' j) ^ 2 = ∑ j, (y j - y' j) ^ 2 := by
  have hq (j : ι) : W.q x y j - W.q x' y' j =
      ∑ i, (W.p x y i - W.p x' y' i) * algebraMap k F (W.U i j) := by
    rw [hz j, hz' j, add_sub_add_left_eq_sub]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hl (j : ι) : (x j - x' j) ^ 2 - (y j - y' j) ^ 2 =
      (W.p x y j - W.p x' y' j) * (W.q x y j - W.q x' y' j) := by
    by_cases hi : j ∈ W.s <;> simp [p, q, Pi.add_apply, Pi.sub_apply, Finset.piecewise, hi] <;> ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hl, hq]
  exact W.skew_self (fun i => W.p x y i - W.p x' y' i)
end Plane
omit [Fintype ι] [DecidableEq ι] in
theorem adjoin_sum_diff (x y : ι → F) :
    Algebra.adjoin k (range (x + y) ∪ range (x - y)) = Algebra.adjoin k (range x ∪ range y) := by
  let S := Algebra.adjoin k (range (x + y) ∪ range (x - y))
  let T := Algebra.adjoin k (range x ∪ range y)
  have hx (i : ι) : x i ∈ T := Algebra.subset_adjoin (Or.inl (mem_range_self i))
  have hy (i : ι) : y i ∈ T := Algebra.subset_adjoin (Or.inr (mem_range_self i))
  have ha (i : ι) : x i + y i ∈ S := Algebra.subset_adjoin (Or.inl (mem_range_self (f := x + y) i))
  have hb (i : ι) : x i - y i ∈ S := Algebra.subset_adjoin (Or.inr (mem_range_self (f := x - y) i))
  apply le_antisymm <;> apply Algebra.adjoin_le <;> intro z h
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact T.add_mem (hx i) (hy i)
    · exact T.sub_mem (hx i) (hy i)
  · have : CharZero F := Algebra.charZero_of_charZero k F
    rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have he : (2 : k)⁻¹ • ((x i + y i) + (x i - y i)) = x i := by
        rw [Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring
      exact he ▸ S.smul_mem (S.add_mem (ha i) (hb i)) ((2 : k)⁻¹)
    · have he : (2 : k)⁻¹ • ((x i + y i) - (x i - y i)) = y i := by
        rw [Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring
      exact he ▸ S.smul_mem (S.sub_mem (ha i) (hb i)) ((2 : k)⁻¹)
theorem exists_plane [IsAlgClosed k] {z x y : ι → F} (hz : IsTranscendenceBasis k z)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) F]
    (hn : ∀ D E : Derivation k F F, ∑ i, D (x i) * E (x i) = ∑ i, D (y i) * E (y i)) :
    ∃ W : Plane k ι, W.Rel x y ∧ IsTranscendenceBasis k (W.p x y) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (range (x + y) ∪ range (x - y))) F := by
    rw [adjoin_sum_diff]
    infer_instance
  have hN : NullTangent (k := k) (x + y) (x - y) := by
    intro D E
    calc
      _ = ∑ i, (2 * (D (x i) * E (x i) - D (y i) * E (y i))) := by
            apply Finset.sum_congr rfl
            intro i _
            simp [Pi.add_apply, Pi.sub_apply]
            ring
      _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hn, sub_self, mul_zero]
  obtain ⟨s, U, b, hS, hu, hq⟩ := affine_maximal_null hz hN
  exact ⟨⟨s, U, b, hu⟩, hq, hS⟩
end Field
end Erdos1083.WittPivot
end File_WittPivot

section File_NullOrthogonality
/-  # Orthogonality of complete equal-distance rectangles -/
namespace Erdos1083.NullPairs
open scoped Pointwise EuclideanGeometry
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def EqualDist (x y : V × W) : Prop := dist x.1 y.1 = dist x.2 y.2
noncomputable def splitForm (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] : LinearMap.BilinForm ℝ (V × W) :=
  LinearMap.BilinForm.comp (innerₗ V) (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) -
  LinearMap.BilinForm.comp (innerₗ W) (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)
@[simp] theorem splitForm_apply (x y : V × W) :
    splitForm V W x y = inner ℝ x.1 y.1 - inner ℝ x.2 y.2 := rfl
theorem splitForm_sub_sub_of_four {x x' y y' : V × W}
    (h₁ : EqualDist x y) (h₂ : EqualDist x y')
    (h₃ : EqualDist x' y) (h₄ : EqualDist x' y') :
    splitForm V W (x - x') (y - y') = 0 := by
  have step {p q : V × W} (h : EqualDist p q) :
      ‖p.1‖ ^ 2 - 2 * inner ℝ p.1 q.1 + ‖q.1‖ ^ 2 =
        ‖p.2‖ ^ 2 - 2 * inner ℝ p.2 q.2 + ‖q.2‖ ^ 2 := by
    rw [← norm_sub_sq_real, ← norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, h]
  simp only [splitForm_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right]
  linarith only [step h₁, step h₂, step h₃, step h₄]
theorem vectorSpan_le_orthogonal {A B : Set (V × W)}
    (h : ∀ x ∈ A, ∀ y ∈ B, EqualDist x y) :
    vectorSpan ℝ B ≤ (splitForm V W).orthogonal (vectorSpan ℝ A) := by
  rw [vectorSpan_def, Submodule.span_le]
  intro v hv
  obtain ⟨y, hy, y', hy', rfl⟩ := Set.mem_vsub.mp hv
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro u hu
  let f := (splitForm V W).flip (y - y')
  have hf : vectorSpan ℝ A ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_vsub.mp hz
    exact splitForm_sub_sub_of_four (h _ hx _ hy) (h _ hx _ hy') (h _ hx' _ hy) (h _ hx' _ hy')
  exact hf hu
end Erdos1083.NullPairs
end File_NullOrthogonality

section File_PlaneSpecialize
/-  # Specialization of a generic complex null plane to an actual Euclidean motion -/
namespace Erdos1083.WittPivot.Plane
open MvPolynomial
section Specialize
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
private noncomputable def xVars : ι → MvPolynomial (ι ⊕ ι) k := fun i => X (.inl i)
private noncomputable def yVars : ι → MvPolynomial (ι ⊕ ι) k := fun i => X (.inr i)
noncomputable def equation (W : Plane k ι) (j : ι) : MvPolynomial (ι ⊕ ι) k :=
  let x := xVars (k := k) (ι := ι)
  let y := yVars (k := k) (ι := ι)
  W.s.piecewise (x - y) (x + y) j - (C (W.b j) + ∑ i, W.s.piecewise (x + y) (x - y) i * C (W.U i j))
theorem eqn_aeval {F : Type*} [Field F] [Algebra k F] (W : Plane k ι) (x y : ι → F) (j : ι) :
    aeval (Sum.elim x y) (W.equation j) =
    W.q x y j - (algebraMap k F (W.b j) + ∑ i, W.p x y i * algebraMap k F (W.U i j)) := by
  classical
  have h₁ (i : ι) : aeval (Sum.elim x y) (W.s.piecewise (xVars + yVars) (xVars - yVars) i : MvPolynomial _ k) = W.p x y i := by
    by_cases hi : i ∈ W.s <;> simp [Finset.piecewise, hi, p, xVars, yVars]
  have h₂ (i : ι) : aeval (Sum.elim x y) (W.s.piecewise (xVars - yVars) (xVars + yVars) i : MvPolynomial _ k) = W.q x y i := by
    by_cases hi : i ∈ W.s <;> simp [Finset.piecewise, hi, q, xVars, yVars]
  simp only [equation, map_sum, map_add, map_mul, map_sub, aeval_C, h₁, h₂]
theorem rel_iff_common_zero {F : Type*} [Field F] [Algebra k F] (W : Plane k ι) (x y : ι → F) :
    W.Rel x y ↔ ∀ j, aeval (Sum.elim x y) (W.equation j) = 0 := by
  simp only [Rel, eqn_aeval, sub_eq_zero]
theorem specialize {F E : Type*} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (W : Plane k ι) {x y : ι → F} {v w : ι → E} (h : W.Rel x y)
    (hs : RingHom.ker (aeval (R := k) (Sum.elim x y)).toRingHom ≤
      RingHom.ker (aeval (R := k) (Sum.elim v w)).toRingHom) : W.Rel v w :=
  (W.rel_iff_common_zero _ _).mpr fun j => hs ((W.rel_iff_common_zero _ _).mp h j)
end Specialize
end Erdos1083.WittPivot.Plane
namespace Erdos1083.NullPairs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
theorem exists_motion {A : Set (V × V)} (h : ∀ x ∈ A, ∀ y ∈ A, EqualDist x y) :
    ∃ g : V ≃ᵃⁱ[ℝ] V, ∀ p ∈ A, g p.1 = p.2 := by
  classical
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let S := vectorSpan ℝ A
    have hS := vectorSpan_le_orthogonal h
    have hnorm (z : S) : ‖z.val.1‖ = ‖z.val.2‖ := by
      have hz := LinearMap.BilinForm.mem_orthogonal_iff.mp (hS z.property) z.val z.property
      simpa only [splitForm_apply, real_inner_self_eq_norm_sq, sub_eq_zero,
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hz
    let f := (LinearMap.fst ℝ V V).domRestrict S
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      change z.val.1 = 0 at hz
      apply Subtype.ext
      apply Prod.ext
      · exact hz
      · apply norm_eq_zero.mp
        simp [← hnorm, hz]
    let e := LinearEquiv.ofInjective f hf
    let L : f.range →ₗ[ℝ] V := ((LinearMap.snd ℝ V V).domRestrict S).comp e.symm.toLinearMap
    let T : f.range →ₗᵢ[ℝ] V := { L with
      norm_map' := by
        intro u
        change ‖(e.symm u).val.2‖ = ‖u.val‖
        rw [← hnorm]
        exact congrArg norm (LinearEquiv.ofInjective_symm_apply f u) }
    let Q := T.extend.toLinearIsometryEquiv rfl
    have hQ (z : S) : Q z.val.1 = z.val.2 := by
      change T.extend (e z).val = z.val.2
      rw [LinearIsometry.extend_apply]
      change (e.symm (e z)).val.2 = z.val.2
      rw [e.symm_apply_apply]
    refine ⟨(AffineIsometryEquiv.constVAdd ℝ V (-a.1)).trans
      (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V a.2)), ?_⟩
    intro p hp
    change a.2 + Q (-a.1 + p.1) = p.2
    rw [neg_add_eq_sub]
    have he := hQ ⟨p - a, vsub_mem_vectorSpan ℝ hp ha⟩
    change Q (p.1-a.1) = p.2 - a.2 at he
    rw [he]; abel
  · exact ⟨AffineIsometryEquiv.refl ℝ V, fun p hp => (hn ⟨p,hp⟩).elim⟩
end Erdos1083.NullPairs
namespace Erdos1083.WittPivot.Plane
open NullPairs
variable {k ι : Type*} [Field k] [CharZero k] [Algebra k ℂ] [Fintype ι] [DecidableEq ι]
noncomputable def realTuple (v : EuclideanSpace ℝ ι) : ι → ℂ := fun i => v i
end Erdos1083.WittPivot.Plane
end File_PlaneSpecialize

section File_NormField
/-  # A rational function field attached to linearly normalized coordinates -/
namespace Erdos1083.NormField
open Function Set MvPolynomial IntermediateField
universe u v
variable (K : Type*) {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ι : Type u} {σ : Type*} (y : ι → L)
abbrev base := IntermediateField.adjoin K (Set.range y)
noncomputable def polyHom : MvPolynomial ι K →ₐ[K] base K y :=
  aeval fun i => (⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : base K y)
noncomputable scoped instance polyAlgebra : Algebra (MvPolynomial ι K) (base K y) :=
  (polyHom K y).toRingHom.toAlgebra
scoped instance polyTower : IsScalarTower K (MvPolynomial ι K) (base K y) :=
  .of_algebraMap_eq fun c => ((polyHom K y).commutes c).symm
theorem coe_polyMap (p : MvPolynomial ι K) :
    ((algebraMap (MvPolynomial ι K) (base K y) p : base K y) : L) = aeval y p := by
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval _ ((base K y).val)) p
theorem fractionBase (hy : AlgebraicIndependent K y) :
    IsFractionRing (MvPolynomial ι K) (base K y) := by
  refine IsFractionRing.of_algEquiv (K := FractionRing (MvPolynomial ι K)) ?_
  exact { hy.aevalEquivField.toRingEquiv with
    commutes' := fun p => Subtype.ext <|
      (hy.aevalEquivField_algebraMap_apply_coe p).trans (coe_polyMap K y p).symm }
theorem finiteDimensional_of_generators [Finite σ] (x : σ → L)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (B : IntermediateField K L)
    (hi : ∀ i, IsIntegral B (x i)) : FiniteDimensional B L := by
  classical
  let S := Set.range x
  have : FiniteDimensional B (IntermediateField.adjoin B S) := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hi i
  have ht : IntermediateField.adjoin B S = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    simp [IntermediateField.restrictScalars_adjoin_eq_sup, S, hx]
  have : FiniteDimensional B (⊤ : IntermediateField B L) := ht ▸ this
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap
    IntermediateField.topEquiv.surjective
open scoped IntermediateField.algebraAdjoinAdjoin
theorem algebraicOverPolynomialBase [FiniteDimensional (base K y) L] :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) L :=
  Algebra.IsAlgebraic.trans _ (base K y) _
theorem transcendenceBasis (hy : AlgebraicIndependent K y) [FiniteDimensional (base K y) L] :
    IsTranscendenceBasis K y :=
  hy.isTranscendenceBasis_iff_isAlgebraic.mpr (algebraicOverPolynomialBase K y)
theorem transcendenceBasis_of_card_le [Finite ι] [FiniteDimensional (base K y) L]
    (hl : Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Algebra.trdeg K L)) :
    IsTranscendenceBasis K y := by
  have := algebraicOverPolynomialBase K y
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K y hl
section CoordinateRing
variable {A : Type*} [CommRing A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L] [IsFractionRing A L]
theorem coord_frac_gen (x : σ → A) (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    IntermediateField.adjoin K (Set.range (algebraMap A L ∘ x)) = ⊤ := by
  let φ := IsScalarTower.toAlgHom K A L
  have H (a : A) : φ a ∈ IntermediateField.adjoin K (Set.range (φ ∘ x)) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Set.range_comp, ← φ.map_adjoin, hx]
    exact ⟨a, trivial, rfl⟩
  apply top_le_iff.mp
  intro t _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A t
  exact div_mem (H a) (H b)
end CoordinateRing
theorem quot_coord_gen (I : Ideal (MvPolynomial σ K)) :
    Algebra.adjoin K (Set.range (Ideal.Quotient.mkₐ K I ∘ (MvPolynomial.X (R := K)))) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X]
  apply top_le_iff.mp
  intro a _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  exact ⟨p, trivial, rfl⟩
section Rational
abbrev rational (ι K : Type*) [Field K] := FractionRing (MvPolynomial ι K)
noncomputable def ratHom (hy : AlgebraicIndependent K y) : rational ι K →ₐ[K] L :=
  ((base K y).val).comp hy.aevalEquivField.toAlgHom
noncomputable abbrev ratAlgebra (hy : AlgebraicIndependent K y) : Algebra (rational ι K) L :=
  (ratHom K y hy).toRingHom.toAlgebra
theorem ratHom_polynomial (hy : AlgebraicIndependent K y) (p : MvPolynomial ι K) :
    ratHom K y hy (algebraMap (MvPolynomial ι K) (rational ι K) p) = aeval y p :=
  hy.aevalEquivField_algebraMap_apply_coe p
theorem ratTower (hy : AlgebraicIndependent K y) :
    letI := ratAlgebra K y hy
    IsScalarTower K (rational ι K) L :=
  let := ratAlgebra K y hy
  .of_algebraMap_eq fun c => ((ratHom K y hy).commutes c).symm
theorem ratFinite (hy : AlgebraicIndependent K y) [FiniteDimensional (base K y) L] :
    letI := ratAlgebra K y hy
    FiniteDimensional (rational ι K) L ∧
      Module.finrank (rational ι K) L = Module.finrank (base K y) L := by
  let := ratAlgebra K y hy
  let F := rational ι K
  let B := base K y
  let : Algebra F B := hy.aevalEquivField.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower F B L := .of_algebraMap_eq fun _ => rfl
  let e : F ≃ₗ[F] B := LinearEquiv.ofBijective (Algebra.linearMap F B) hy.aevalEquivField.bijective
  have : FiniteDimensional F B := Module.Finite.of_surjective e.toLinearMap e.surjective
  refine ⟨Module.Finite.trans B L, ?_⟩
  have h : Module.finrank F B = 1 := by rw [← e.finrank_eq, Module.finrank_self]
  rw [← Module.finrank_mul_finrank F B L, h, one_mul]
end Rational
section Simultaneous
variable {J : Type*} [Finite J] {A : J → Type*} [∀ j, CommRing (A j)]
    [∀ j, Algebra K (A j)]
theorem exists_independent_factor (v : ι → ∀ j, A j) (hv : AlgebraicIndependent K v) :
    ∃ j, AlgebraicIndependent K (fun i => v i j) := by
  classical
  let := Fintype.ofFinite J
  by_contra! h
  have hrel (j : J) : ∃ p : MvPolynomial ι K, aeval (fun i => v i j) p = 0 ∧ p ≠ 0 := by
    simpa [algebraicIndependent_iff, not_forall, Classical.not_imp] using h j
  choose p hp hp' using hrel
  have H : aeval v (∏ j, p j) = 0 := by
    funext j
    change (Pi.evalAlgHom K A j).comp (aeval v) (∏ l, p l) = 0
    rw [MvPolynomial.comp_aeval, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hp j)
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hp' j) (hv.eq_zero_of_aeval_eq_zero _ H)
variable {T : J → Type v} [∀ j, Field (T j)] [∀ j, Algebra K (T j)]
theorem simultaneous_basis [Finite ι] (v : ι → ∀ j, T j) (hv : AlgebraicIndependent K v)
    [∀ j, FiniteDimensional (base K (fun i => v i j)) (T j)]
    (hdim : ∀ i j, Algebra.trdeg K (T i) = Algebra.trdeg K (T j)) (j : J) :
    IsTranscendenceBasis K (fun i => v i j) := by
  obtain ⟨l, hl⟩ := exists_independent_factor K v hv
  apply transcendenceBasis_of_card_le
  rw [← hdim l j]
  exact hl.lift_cardinalMk_le_trdeg
end Simultaneous
section Sheets
variable {Ω : Type*} [Field Ω] [Algebra K Ω]
theorem injective_sheets (x : σ → L) (hx : base K x = ⊤) :
    Injective (fun (φ : L →ₐ[K] Ω) i => φ (x i)) := by
  intro f g h
  have H : f.comp IntermediateField.topEquiv.toAlgHom =
      g.comp IntermediateField.topEquiv.toAlgHom := by
    apply IntermediateField.algHom_ext_of_eq_adjoin K hx.symm
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  ext a
  exact DFunLike.congr_fun H (⟨a, trivial⟩ : (⊤ : IntermediateField K L))
theorem card_embeddings (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Nat.card (L →ₐ[K] Ω) = Module.finrank K L := by
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable]
  exact (Field.finSepDegree_eq_of_adjoin_splits K L Ω (IntermediateField.adjoin_univ ..)
    (fun a _ => ⟨Algebra.IsIntegral.isIntegral a, IsAlgClosed.splits _⟩)).symm
variable (I : Ideal (MvPolynomial σ K))
noncomputable abbrev quotCoord (i : σ) : MvPolynomial σ K ⧸ I :=
  Ideal.Quotient.mkₐ K I (X i)
variable [I.IsPrime]
abbrev funcField := FractionRing (MvPolynomial σ K ⧸ I)
noncomputable abbrev fracCoord : σ → funcField K I :=
  algebraMap _ _ ∘ quotCoord K I
theorem fracCoord_gen : base K (fracCoord K I) = ⊤ :=
  coord_frac_gen K (quotCoord K I) (quot_coord_gen K I)
omit [I.IsPrime] in
theorem fracCoord_eval (p : MvPolynomial σ K) :
    aeval (fracCoord K I) p = algebraMap (MvPolynomial σ K ⧸ I) (funcField K I)
      (Ideal.Quotient.mkₐ K I p) := by
  let φ := IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ I) (funcField K I)
  have H : aeval (fracCoord K I) = φ.comp (Ideal.Quotient.mkₐ K I) := by
    ext i
    simp [fracCoord, quotCoord, φ]
  exact DFunLike.congr_fun H p
omit [I.IsPrime] in
theorem fracCoord_eval_eq_zero (p : MvPolynomial σ K) :
    aeval (fracCoord K I) p = 0 ↔ p ∈ I := by
  rw [fracCoord_eval, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact Ideal.Quotient.eq_zero_iff_mem
theorem sheetKernel (φ : funcField K I →ₐ[K] Ω) :
    RingHom.ker (aeval (φ ∘ fracCoord K I) : MvPolynomial σ K →ₐ[K] Ω).toRingHom = I := by
  ext p
  rw [RingHom.mem_ker]
  change aeval (φ ∘ fracCoord K I) p = 0 ↔ _
  have H : φ (aeval (fracCoord K I) p) = aeval (φ ∘ fracCoord K I) p :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fracCoord K I) φ) p
  rw [← H, (map_eq_zero_iff φ φ.injective), fracCoord_eval_eq_zero]
theorem injective_union_sheets {J : Type*} (I : J → Ideal (MvPolynomial σ K))
    [∀ j, (I j).IsPrime] (hdist : Injective I) :
    Injective (fun (s : Σ j, funcField K (I j) →ₐ[K] Ω) => s.2 ∘ fracCoord K (I s.1)) := by
  rintro ⟨j, f⟩ ⟨l, g⟩ h
  have H : I j = I l := by
    rw [← sheetKernel K (I j) f, ← sheetKernel K (I l) g]
    rw [show (f ∘ fracCoord K (I j)) = (g ∘ fracCoord K (I l)) from h]
  obtain rfl := hdist H
  obtain rfl := injective_sheets K (fracCoord K (I j)) (fracCoord_gen K (I j)) h
  rfl
end Sheets
end Erdos1083.NormField
end File_NormField

section File_LinearNormalization
/-  # Linear Noether normalization, uniformly in the homogenizing coordinate -/
namespace Erdos1083.LinearNormalization
open scoped BigOperators
open Polynomial
private theorem coeff_prod_top {S ι : Type*} [CommRing S] (s : Finset ι)
    (P : ι → Polynomial S) (d : ι → ℕ) (h : ∀ i ∈ s, (P i).natDegree ≤ d i) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).natDegree ≤ d i := fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_add_eq_of_natDegree_le (h _ (Finset.mem_insert_self _ _))
      ((natDegree_prod_le s P).trans (Finset.sum_le_sum hs)), ih hs]
section Homogenization
variable {K σ S : Type*} [CommRing K] [Fintype σ] [CommRing S]
  (ι : K →+* S) (f : MvPolynomial σ K) (v : σ → K) (b : σ → S) (u : S)
noncomputable def onLine : Polynomial S :=
  ∑ m ∈ f.support, Polynomial.C (ι (f.coeff m) * u ^ (f.totalDegree - m.degree)) *
    ∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i
private lemma nd_linear (a b : S) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans <| max_le (by simp)
    ((natDegree_C_mul_le ..).trans (natDegree_X_le))
private theorem prod_linear_natDegree (m : σ →₀ ℕ) :
    (∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i).natDegree ≤
      m.degree := by
  rw [Finsupp.degree_eq_sum]
  exact (natDegree_prod_le ..).trans <| Finset.sum_le_sum fun i _ ↦
    (natDegree_pow_le).trans (by simpa only [mul_one] using (Nat.mul_le_mul_left (m i) (nd_linear (b i) (ι (v i)))))
private theorem prod_linear_coeff (m : σ →₀ ℕ) :
    (∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i).coeff m.degree =
      ∏ i, ι (v i) ^ m i := by
  rw [Finsupp.degree_eq_sum, coeff_prod_top _ _ m]
  · apply Finset.prod_congr rfl; intro i _
    have h := coeff_pow_of_natDegree_le (m := m i) (nd_linear (b i) (ι (v i)))
    simpa [coeff_C_mul_X] using h
  · intro i _
    exact (natDegree_pow_le).trans (by simpa only [mul_one] using (Nat.mul_le_mul_left (m i) (nd_linear (b i) (ι (v i)))))
theorem onLine_natDegree : (onLine ι f v b u).natDegree ≤ f.totalDegree := by
  apply natDegree_sum_le_of_forall_le; intro m hm
  exact (natDegree_C_mul_le ..).trans <|
    (prod_linear_natDegree ι v b m).trans (MvPolynomial.le_totalDegree hm)
theorem onLine_coeff : (onLine ι f v b u).coeff f.totalDegree =
    ι (MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f)) := by
  classical
  simp only [onLine, finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro m hm
  by_cases hd : m.degree = f.totalDegree
  · rw [if_pos hd, ← hd, coeff_C_mul, Nat.sub_self, pow_zero, mul_one,
      prod_linear_coeff, MvPolynomial.eval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp only [map_pow]
  · rw [if_neg hd, map_zero, map_zero, coeff_eq_zero_of_natDegree_lt]
    exact ((natDegree_C_mul_le ..).trans (prod_linear_natDegree ι v b m)).trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree hm) hd)
theorem eval₂_onLine {B : Type*} [CommRing B] (j : S →+* B) (p : B) (x : σ → B)
    (h : ∀ i, j (b i) + j (ι (v i)) * p = j u * x i) :
    (onLine ι f v b u).eval₂ j p =
      (j u) ^ f.totalDegree * f.eval₂ (j.comp ι) x := by
  classical
  rw [onLine, eval₂_finsetSum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  simp only [eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow, eval₂_add, eval₂_X, h,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    map_mul, map_pow, RingHom.comp_apply]
  have hd : m.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
  rw [show j (ι (f.coeff m)) * j u ^ (f.totalDegree - m.degree) *
        (j u ^ m.degree * ∏ i, x i ^ m i) =
      (j u ^ (f.totalDegree - m.degree) * j u ^ m.degree) *
        (j (ι (f.coeff m)) * ∏ i, x i ^ m i) by ring, ← pow_add,
    Nat.sub_add_cancel hd]
end Homogenization
section Elimination
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
private theorem exists_direction [Infinite K] {n : ℕ} {f : MvPolynomial (Fin (n+1)) K} (hf : f ≠ 0) :
    ∃ v : Fin (n+1) → K, v 0 ≠ 0 ∧
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0 := by
  classical
  let H := MvPolynomial.homogeneousComponent f.totalDegree f
  have ht : H ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.mpr hf) (fun m ↦ m.degree)
    have hd : f.totalDegree = m.degree := hdeg
    intro he
    have := congrArg (MvPolynomial.coeff m) he
    simp only [H, MvPolynomial.coeff_homogeneousComponent, hd, if_true, MvPolynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this
  have hprod : MvPolynomial.X (0 : Fin (n+1)) * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) ht
  by_contra! h
  apply hprod
  apply MvPolynomial.funext; intro v
  simp only [map_zero, map_mul, MvPolynomial.eval_X, mul_eq_zero]
  exact or_iff_not_imp_left.mpr (h v)
private theorem monic_onLine {σ S : Type*} [Fintype σ] [CommRing S]
    (ι : K →+* S) (f : MvPolynomial σ K) (v : σ → K) (b : σ → S) (u : S)
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0) :
    (Polynomial.C (ι (MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f))⁻¹) *
      onLine ι f v b u).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one f.totalDegree
  · exact (natDegree_C_mul_le ..).trans (onLine_natDegree ..)
  · rw [coeff_C_mul, onLine_coeff, ← map_mul, inv_mul_cancel₀ hv, map_one]
private def shear {n : ℕ} (v : Fin (n+1) → K) (x : Fin (n+1) → A) (j : Fin n) : A :=
  x j.succ - (v j.succ / v 0) • x 0
private theorem integral_of_shear {n : ℕ} {f : MvPolynomial (Fin (n+1)) K}
    {x : Fin (n+1) → A} (hf : MvPolynomial.aeval x f = 0)
    {v : Fin (n+1) → K} (h0 : v 0 ≠ 0)
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0)
    {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B)
    (S : Subalgebra K B) (hu : u ∈ S)
    (hs : ∀ j, IsIntegral S (u * φ (shear v x j))) :
    ∀ i, IsIntegral S (u * φ (x i)) := by
  let T := integralClosure S B
  let ι : K →+* T := (algebraMap S T).comp (algebraMap K S)
  have hι : ∀ c, algebraMap T B (ι c) = algebraMap K B c := fun c ↦ by
    dsimp only [ι, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let U : T := ⟨u, isIntegral_algebraMap (x := (⟨u, hu⟩ : S))⟩
  let z := algebraMap K B (v 0)⁻¹ * (u * φ (x 0))
  let b : Fin (n+1) → T := Fin.cases 0 (fun j ↦ ⟨u * φ (shear v x j), hs j⟩)
  have hb (i : Fin (n+1)) : algebraMap T B (b i) + algebraMap K B (v i) * z = u * φ (x i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [b, z, Fin.cases_zero, map_zero, zero_add, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
    | succ i =>
      change u * φ (x i.succ - (v i.succ / v 0) • x 0) +
        algebraMap K B (v i.succ) * (algebraMap K B (v 0)⁻¹ * (u * φ (x 0))) = _
      simp only [map_sub, Algebra.smul_def, div_eq_mul_inv, map_mul, φ.commutes]
      ring
  have hzT : IsIntegral T z := by
    refine ⟨_, monic_onLine ι f v b U hv, ?_⟩
    rw [eval₂_mul, eval₂_onLine ι f v b U (algebraMap T B) z (fun i ↦ φ (x i))
      (fun i ↦ by rw [hι]; exact hb i)]
    have hcomp : (algebraMap T B).comp ι = φ.toRingHom.comp (algebraMap K A) := by
      ext c; exact (hι c).trans (φ.commutes c).symm
    have he : f.eval₂ (φ.toRingHom.comp (algebraMap K A)) (fun i ↦ φ (x i)) =
        φ (MvPolynomial.aeval x f) := (MvPolynomial.hom_eval₂ f _ φ.toRingHom x).symm
    rw [hcomp, he, hf, map_zero, mul_zero, mul_zero]
  have hz : IsIntegral S z := isIntegral_trans z hzT
  intro i
  rw [← hb i, ← Algebra.smul_def]
  exact (b i).property.add (hz.smul (v i))
end Elimination
section Main
universe w
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]
theorem exists_scaled_parameters {d : ℕ} (x : Fin d → A) :
    ∃ k ≤ d, ∃ y : Fin k → A,
      (∀ j, y j ∈ Submodule.span K (Set.range x)) ∧
      AlgebraicIndependent K y ∧
      ∀ {B : Type w} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B)
        (S : Subalgebra K B), u ∈ S →
        (∀ j, IsIntegral S (u * φ (y j))) → ∀ i, IsIntegral S (u * φ (x i)) := by
  classical
  induction d with
  | zero =>
    exact ⟨0, le_rfl, x, fun i ↦ Submodule.subset_span ⟨i, rfl⟩,
      algebraicIndependent_empty_type_iff.mpr (algebraMap K A).injective,
      fun _ _ _ _ h ↦ h⟩
  | succ d ih =>
    by_cases hx : AlgebraicIndependent K x
    · exact ⟨d+1, le_rfl, x, fun i ↦ Submodule.subset_span ⟨i, rfl⟩, hx, fun _ _ _ _ h ↦ h⟩
    rw [algebraicIndependent_iff] at hx
    push Not at hx
    obtain ⟨f, hf, fne⟩ := hx
    obtain ⟨v, h0, hv⟩ := exists_direction fne
    obtain ⟨k, hk, y, hy, halg, hc⟩ := ih (shear v x)
    have hspan : Submodule.span K (Set.range (shear v x)) ≤ Submodule.span K (Set.range x) := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    refine ⟨k, hk.trans (Nat.le_succ _), y, fun i ↦ hspan (hy i), halg, ?_⟩
    intro B _ _ φ u S hu hparam
    exact integral_of_shear hf h0 hv φ u S hu (hc φ u S hu hparam)
abbrev scaledAdjoin {K B ι : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (u : B) (y : ι → B) : Subalgebra K B :=
  Algebra.adjoin K (insert u (Set.range fun j ↦ u * y j))
theorem exists_scaled_normalization {d : ℕ} (x : Fin d → A) :
    ∃ k ≤ d, ∃ c : Fin k → Fin d → K,
      AlgebraicIndependent K (fun j ↦ ∑ i, c j i • x i) ∧
      ∀ {B : Type w} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B) (i : Fin d),
        IsIntegral (scaledAdjoin (K := K) u (fun j ↦ ∑ l, c j l • φ (x l))) (u * φ (x i)) := by
  classical
  obtain ⟨k, hk, y, hy, halg, hc⟩ := exists_scaled_parameters x (K := K)
  choose c he using fun j ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hy j)
  refine ⟨k, hk, c, ?_, ?_⟩
  · simpa only [he] using halg
  · intro B _ _ φ u
    let S := scaledAdjoin (K := K) u (fun j ↦ ∑ l, c j l • φ (x l))
    apply hc φ u S (Algebra.subset_adjoin (Set.mem_insert u _))
    intro j
    have hu : u * φ (y j) ∈ S := by
      apply Algebra.subset_adjoin
      exact Set.mem_insert_of_mem u ⟨j, by rw [← he j, map_sum]; simp only [map_smul]⟩
    exact isIntegral_algebraMap (x := (⟨_, hu⟩ : S))
end Main
end Erdos1083.LinearNormalization
end File_LinearNormalization

section File_SimultaneousNormalization
/-  # A common finite linear normalization and generic sheets of finitely many components -/
namespace Erdos1083.NormField
open MvPolynomial IntermediateField Function Set LinearNormalization
variable {K J : Type*} [Field K] {T : J → Type*} [∀ j, Field (T j)]
variable [∀ j, Algebra K (T j)] {d r : ℕ}
noncomputable abbrev linParam {A : Type*} [AddCommMonoid A] [Module K A]
    (c : Fin r → Fin d → K) (x : Fin d → A) (j : Fin r) : A := ∑ i, c j i • x i
structure FiniteProjection {L : Type*} [Field L] [Algebra K L] (c : Fin r → Fin d → K)
    (x : Fin d → L) : Prop where
  basis : IsTranscendenceBasis K (linParam c x)
  finite : FiniteDimensional (base K (linParam c x)) L
  scaled : ∀ (u : L) i, IsIntegral (scaledAdjoin (K := K) u (linParam c x)) (u * x i)
theorem exists_simultaneous [Infinite K] [Finite J] [Nonempty J]
    (x : ∀ j, Fin d → T j) (hg : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j l, Algebra.trdeg K (T j) = Algebra.trdeg K (T l)) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → K, ∀ j, FiniteProjection c (x j) := by
  classical
  have : Nontrivial (∀ j, T j) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h (Classical.arbitrary J))⟩⟩
  let v : Fin d → ∀ j, T j := fun i j => x j i
  obtain ⟨r, hr, c, hprod, hρ⟩ := exists_scaled_normalization (K := K) v
  let y (j) : Fin r → T j := linParam c (x j)
  have hscale (j : J) (u : T j) (i : Fin d) :
      IsIntegral (scaledAdjoin (K := K) u (y j)) (u * x j i) :=
    hρ (Pi.evalAlgHom K T j) u i
  have hfin (j : J) : FiniteDimensional (base K (y j)) (T j) := by
    apply finiteDimensional_of_generators K (x j) (hg j)
    let S := scaledAdjoin (K := K) (1 : T j) (y j)
    let B := base K (y j)
    have hSB : S ≤ B.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro a (rfl | ⟨i, rfl⟩)
      · exact one_mem _
      · change 1 * y j i ∈ base K (y j)
        rw [one_mul]
        exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    let f := Subalgebra.inclusion hSB
    intro i
    have hSi : IsIntegral S (x j i) := by simpa only [one_mul] using hscale j 1 i
    exact hSi.map_of_comp_eq (T := B) f (RingHom.id _) rfl
  have hprod' : AlgebraicIndependent K (fun i j => y j i) := by
    convert hprod using 2 with i
    funext j
    simp [v, y, linParam]
  exact ⟨r, hr, c, fun j => ⟨simultaneous_basis K (fun i j => y j i) hprod' hdim j,
    hfin j, hscale j⟩⟩
theorem exists_simultaneous_primes [Infinite K] [Finite J] [Nonempty J]
    (I : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (I j).IsPrime]
    (hdim : ∀ j l, Algebra.trdeg K (funcField K (I j)) = Algebra.trdeg K (funcField K (I l))) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → K, ∀ j, FiniteProjection c (fracCoord K (I j)) :=
  exists_simultaneous _ (fun j => fracCoord_gen K (I j)) hdim
section DistinctGenericFiber
variable {σ : Type*} (K) (I : J → Ideal (MvPolynomial σ K)) [∀ j, (I j).IsPrime]
variable (F Ω : Type*) [Field F] [Field Ω] [Algebra K F] [Algebra K Ω] [Algebra F Ω]
variable [IsScalarTower K F Ω] [IsAlgClosed Ω]
variable [∀ j, Algebra F (funcField K (I j))] [∀ j, IsScalarTower K F (funcField K (I j))]
variable [∀ j, FiniteDimensional F (funcField K (I j))] [∀ j, Algebra.IsSeparable F (funcField K (I j))]
end DistinctGenericFiber
theorem sheet_params {L Ω : Type*} [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Algebra (rational (Fin r) K) Ω] [IsScalarTower K (rational (Fin r) K) Ω]
    {c : Fin r → Fin d → K} {x : Fin d → L} (hp : FiniteProjection c x) :
    letI := ratAlgebra K (linParam c x) hp.basis.1
    ∀ (φ : L →ₐ[rational (Fin r) K] Ω) j,
      linParam c (φ ∘ x) j = algebraMap (rational (Fin r) K) Ω
        (algebraMap (MvPolynomial (Fin r) K) (rational (Fin r) K) (X j)) := by
  let := ratAlgebra K (linParam c x) hp.basis.1
  have := ratTower K (linParam c x) hp.basis.1
  intro φ j
  have H : algebraMap (rational (Fin r) K) L
      (algebraMap (MvPolynomial (Fin r) K) (rational (Fin r) K) (X j)) = linParam c x j := by
    change ratHom K (linParam c x) hp.basis.1 _ = _
    simpa only [aeval_X] using ratHom_polynomial K (linParam c x) hp.basis.1 (X j)
  rw [← φ.commutes, H]
  change ∑ i, c j i • (φ.restrictScalars K) (x i) = (φ.restrictScalars K) (∑ i, c j i • x i)
  rw [map_sum]
  simp only [map_smul]
end Erdos1083.NormField
end File_SimultaneousNormalization

