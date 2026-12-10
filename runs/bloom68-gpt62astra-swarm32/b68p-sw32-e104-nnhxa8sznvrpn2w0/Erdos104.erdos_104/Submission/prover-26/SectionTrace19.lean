import Submission.IndepDeriv

/-! # Excluding an additive differential law on the small generic circle sections

Each point of the generic circle section is indexed by its first split coordinate; these
are roots of the section polynomial over the center field. A pulled-back unary differential
has the form `a(x) dx`. No choice of a Galois-equivariant ordering of the roots is needed.
-/

namespace Erdos104.SectionTrace19

open Polynomial

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k L]

/-- Pull back a derivation along a field automorphism. Both the coefficient and the
coordinate of a differential are transported. -/
noncomputable def pullDer (σ : L ≃ₐ[k] L) (D : Derivation k L L) : Derivation k L L :=
  Derivation.mk' (σ.symm.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp
    σ.toLinearEquiv.toLinearMap)) (by
    intro x y
    change σ.symm (D (σ (x*y))) = x • σ.symm (D (σ y)) + y • σ.symm (D (σ x))
    simp [D.leibniz, smul_eq_mul])

@[simp] theorem pullDer_apply (σ : L ≃ₐ[k] L) (D : Derivation k L L) (x : L) :
    pullDer σ D x = σ.symm (D (σ x)) := rfl

/-- Evaluate the sum of unary differentials on a finite section. -/
noncomputable def dsum (A : L → L) (s : Finset L) (D : Derivation k L L) : L :=
  ∑ x ∈ s, A x * D x

variable [Algebra k K] [Algebra K L] [IsScalarTower k K L]

/-- Coefficients descend as unary functions on the section; no ordering involved. -/
def Covariant (K : Type*) [Field K] [Algebra K L] (A : L → L) : Prop :=
  ∀ σ : L ≃ₐ[K] L, ∀ x, σ (A x) = A (σ x)

/-- Rational functions in the section coordinate, with coefficients in the center field,
are covariant. The formula is total even at poles. -/
theorem covariant_ratio (p q : K[X]) : Covariant K (fun x : L => aeval x p / aeval x q) := by
  intro σ x
  simp only [map_div₀,aeval_algHom_apply]

theorem dsum_image (σ : L ≃ₐ[K] L) (A : L → L) (hA : Covariant K A) (s : Finset L)
    (D : Derivation k L L) [DecidableEq L] :
    dsum A (s.image σ) D = σ (dsum A s (pullDer (σ.restrictScalars k) D)) := by
  simp only [dsum, Finset.sum_image σ.injective.injOn, map_sum, map_mul, pullDer_apply]
  exact Finset.sum_congr rfl (fun x _ => by simp [hA σ])

/-- The finite set of geometric roots is stable under field automorphisms. -/
noncomputable def fiber (p : K[X]) (L : Type*) [Field L] [Algebra K L] : Finset L := by
  classical exact (p.aroots L).toFinset

@[simp] theorem mem_fiber {p : K[X]} {x : L} : x ∈ fiber p L ↔ p ≠ 0 ∧ aeval x p = 0 := by
  classical simp [fiber]

theorem image_fiber (p : K[X]) (σ : L ≃ₐ[K] L) [DecidableEq L] :
    (fiber p L).image σ = fiber p L := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp,hx⟩ := mem_fiber.mp hx
    refine mem_fiber.mpr ⟨hp, ?_⟩
    simpa only [aeval_algHom_apply, map_zero] using congrArg σ hx
  · intro hy
    refine Finset.mem_image.mpr ⟨σ.symm y,?_,σ.apply_symm_apply y⟩
    obtain ⟨hp,hy⟩ := mem_fiber.mp hy
    refine mem_fiber.mpr ⟨hp,?_⟩
    simpa only [aeval_algHom_apply, map_zero] using congrArg σ.symm hy

/-- Transitivity on **single roots** is enough, never on ordered pairs of roots. -/
theorem fiber_trans [Normal K L] {p : K[X]} (hp : Irreducible p) {x y : L}
    (hx : x ∈ fiber p L) (hy : y ∈ fiber p L) : ∃ σ : L ≃ₐ[K] L, σ x = y := by
  obtain ⟨h, hx⟩ := mem_fiber.mp hx
  obtain ⟨_, hy⟩ := mem_fiber.mp hy
  have hya : IsAlgebraic K y := ⟨p,h,hy⟩
  apply minpoly.exists_algEquiv_of_root hya
  rw [← minpoly.eq_of_irreducible hp hy, map_mul,hx,zero_mul]

/-- For independent coordinates the pullbacks of nonzero forms cannot be equal. -/
theorem differentials_separate [CharZero L] {x y u v : L}
    (hxy : AlgebraicIndependent k ![x,y]) (hu : u ≠ 0)
    (h : ∀ D : Derivation k L L, u * D x = v * D y) : False := by
  obtain ⟨D,hD⟩ := hxy.exists_derivation ![(1:L),0]
  have hx : D x = 1 := hD 0
  have hy : D y = 0 := hD 1
  exact hu (by simpa [hx,hy] using h D)

/-- If a section's roots except one satisfy a differential relation, then every omitted
root gives the same differential, impossible for any independent pair of distinct roots.
In the degree-four case the sum in `hrel` is precisely the three designated sections. -/
theorem omit_one [Normal K L] [CharZero L] [DecidableEq L] {p : K[X]} (hp : Irreducible p)
    {x y : L} (hx : x ∈ fiber p L) (hy : y ∈ fiber p L) (hind : AlgebraicIndependent k ![x,y])
    {A : L → L} (hA : Covariant K A) (hAx : A x ≠ 0)
    (hrel : ∀ D : Derivation k L L, dsum A ((fiber p L).erase x) D = 0) : False := by
  obtain ⟨σ, he⟩ := fiber_trans hp hx hy
  have hyrel : ∀ D : Derivation k L L, dsum A ((fiber p L).erase y) D = 0 := by
    intro D
    have hmap := dsum_image σ A hA ((fiber p L).erase x) D
    rw [Finset.image_erase σ.injective, image_fiber, he, hrel, map_zero] at hmap
    exact hmap
  apply differentials_separate hind hAx
  intro D
  have hxsum := Finset.sum_erase_add (fiber p L) (fun s => A s * D s) hx
  have hysum := Finset.sum_erase_add (fiber p L) (fun s => A s * D s) hy
  change dsum A _ D + A x * D x = _ at hxsum
  change dsum A _ D + A y * D y = _ at hysum
  rw [hrel, zero_add] at hxsum
  rw [hyrel, zero_add] at hysum
  exact hxsum.trans hysum.symm

/-- A full section gives an invariant differential sum. Therefore it cannot cancel one
chosen root of another section when two roots of that section are independent. For the
repeated-singleton role the full section has two roots; the other section need not. -/
theorem full_plus_one [Normal K L] [CharZero L] [DecidableEq L] {p r : K[X]} (hr : Irreducible r)
    {x y : L} (hx : x ∈ fiber r L) (hy : y ∈ fiber r L) (hind : AlgebraicIndependent k ![x,y])
    {A B : L → L} (hA : Covariant K A) (hB : Covariant K B) (hBx : B x ≠ 0)
    (hrel : ∀ D : Derivation k L L, dsum A (fiber p L) D + B x * D x = 0) : False := by
  obtain ⟨σ, he⟩ := fiber_trans hr hx hy
  apply differentials_separate hind hBx
  intro D
  have hp := dsum_image σ A hA (fiber p L) D
  have hh := congrArg σ (hrel (pullDer (σ.restrictScalars k) D))
  rw [map_add,← hp,image_fiber, map_mul,hB, he] at hh
  change _ + B y * σ (σ.symm (D (σ x))) = σ 0 at hh
  rw [σ.apply_symm_apply, he, map_zero] at hh
  exact add_left_cancel ((hrel D).trans hh.symm)


section Pairs

/-- Algebraic dimension cannot increase when two independent elements are algebraic
in two others. A relative version, with no hypothesis on the total transcendence degree. -/
theorem independent_pair_of_algebraic {x y u v : L} (hxy : x ≠ y)
    (hind : AlgebraicIndependent k ![u,v])
    (hu : IsAlgebraic (IntermediateField.adjoin k {x,y}) u)
    (hv : IsAlgebraic (IntermediateField.adjoin k {x,y}) v) : AlgebraicIndependent k ![x,y] := by
  let M := AlgebraicIndependent.matroid k L
  have hsource : M.Indep {u,v} := by
    apply AlgebraicIndependent.matroid_indep_iff.mpr
    rw [← Matrix.range_cons_cons_empty u v ![]]; exact hind.to_subtype_range
  have hcl : ({u,v} : Set L) ⊆ M.closure {x,y} := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff,SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure]
    exact ⟨IntermediateField.isAlgebraic_adjoin_iff.mp hu,IntermediateField.isAlgebraic_adjoin_iff.mp hv⟩
  have huv : u ≠ v := hind.injective.ne (a₁ := (0:Fin 2)) (a₂ := 1) (by decide)
  have hr := M.eRk_mono hcl
  rw [hsource.eRk_eq_encard, Set.encard_pair huv,M.eRk_closure_eq] at hr
  have ht : M.Indep {x,y} := Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _) |>.mpr
    ((M.eRk_le_encard _).antisymm <| (Set.encard_pair hxy).le.trans hr)
  apply AlgebraicIndependent.of_subtype_range (fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all)
  rw [Matrix.range_cons_cons_empty]; exact AlgebraicIndependent.matroid_indep_iff.mp ht

/-- Any two distinct split roots on a generic section have independent first coordinates,
provided their other coordinates are algebraic over them. -/
theorem independent_section_pair {u v x y x' y' : L} (hind : AlgebraicIndependent k ![u,v])
    (hne : x ≠ x') (hy : IsAlgebraic (IntermediateField.adjoin k {x}) y)
    (hy' : IsAlgebraic (IntermediateField.adjoin k {x'}) y')
    (hq : (u-x)*(v-y) = 1) (hq' : (u-x')*(v-y') = 1) : AlgebraicIndependent k ![x,x'] := by
  let P := IntermediateField.adjoin k ({x,x'} : Set L)
  let T := algebraicClosure P L
  have hxP : x ∈ P := IntermediateField.subset_adjoin k _ (by simp)
  have hxP' : x' ∈ P := IntermediateField.subset_adjoin k _ (by simp)
  have hxt : x ∈ T := IntermediateField.algebraMap_mem T ⟨x,hxP⟩
  have hxt' : x' ∈ T := IntermediateField.algebraMap_mem T ⟨x',hxP'⟩
  have extend' (s z : L) (hs : s ∈ ({x,x'} : Set L)) (hz : IsAlgebraic (IntermediateField.adjoin k {s}) z) : z ∈ T := by
    apply mem_algebraicClosure_iff.mpr
    apply IntermediateField.isAlgebraic_adjoin_iff.mpr
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic (s := {s}) _ (IntermediateField.isAlgebraic_adjoin_iff.mp hz)
    intro q h
    exact (h.2 ((Set.mem_singleton_iff.mp h.1) ▸ hs)).elim
  have hyt := extend' x y (by simp) hy
  have hyt' := extend' x' y' (by simp) hy'
  let a : T := ⟨x,hxt⟩
  let b : T := ⟨x',hxt'⟩
  let c : T := ⟨y-y',sub_mem hyt hyt'⟩
  let p : T[X] := C c * (X-C a) * (X-C b) - C (b-a)
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hpa : p.eval a ≠ 0 := by simpa [p] using sub_ne_zero.mpr hab
  have hn : p ≠ 0 := by rintro hh; simp [hh] at hpa
  have huT : IsAlgebraic T u := by
    refine ⟨p,hn,?_⟩
    simp only [p,map_sub,map_mul,aeval_C,aeval_X]
    change (y-y')*(u-x)*(u-x')-(x'-x)=0
    linear_combination (u-x)*hq'-(u-x')*hq
  have hUT : u ∈ T := mem_algebraicClosure_iff.mpr (huT.restrictScalars P)
  have hux : u-x ≠ 0 := by rintro he; simp [he] at hq
  have hvEq : v = y + (u-x)⁻¹ := by field_simp; linear_combination hq
  have hVT : v ∈ T := hvEq ▸ add_mem hyt (inv_mem (sub_mem hUT hxt))
  exact independent_pair_of_algebraic hne hind (mem_algebraicClosure_iff.mp hUT) (mem_algebraicClosure_iff.mp hVT)

end Pairs


/-- An irreducible bivariate support of positive ordinate degree supplies algebraicity of
that ordinate, even when the specified abscissa is not known transcendental in advance. -/
theorem ordinate_algebraic {p : k[X][X]} (hir : Irreducible p) (hd : p.natDegree ≠ 0)
    {x y : L} (h : p.eval₂ (aeval x).toRingHom y = 0) : IsAlgebraic (IntermediateField.adjoin k {x}) y := by
  let S := IntermediateField.adjoin k ({x} : Set L)
  let a : S := ⟨x,IntermediateField.mem_adjoin_simple_self _ _⟩
  let φ : k[X] →+* S := (aeval a).toRingHom
  have hn : p.map φ ≠ 0 := by
    apply Polynomial.IsPrimitive.ne_zero
    apply Polynomial.isPrimitive_of_contentIdeal_eq_top
    rw [contentIdeal_map_eq_map_contentIdeal,
      (isPrimitive_iff_contentIdeal_eq_top p).mp (hir.isPrimitive hd),Ideal.map_top]
  refine ⟨p.map φ, hn,?_⟩
  have he : (algebraMap S L).comp φ = (aeval x).toRingHom := RingHom.ext fun s => (aeval_algHom_apply S.val a s).symm
  rw [aeval_def, eval₂_map,he]; exact h

/-- The unique ordinate on the section at a given abscissa different from `u`. -/
noncomputable def second (u v : K) (x : L) : L := algebraMap K L v + (x-algebraMap K L u)⁻¹

theorem section_eq_second {u v : K} {x y : L} (h : (x-algebraMap K L u)*(y-algebraMap K L v)=1) :
    y = second u v x := by
  have hx : x-algebraMap K L u ≠ 0 := by rintro H; simp [H] at h
  unfold second; field_simp; linear_combination h

theorem second_covariant (u v : K) : Covariant K (second u v : L→L) := by
  intro σ x; simp [second]

noncomputable def ratAt (f : RatFunc k) (x : L) : L := aeval x f.num / aeval x f.denom

/-- The total coordinate formula agrees with any field embedding realizing that coordinate. -/
theorem ratAt_eq (ψ : RatFunc k →ₐ[k] L) (f : RatFunc k) : ratAt f (ψ RatFunc.X) = ψ f := by
  rw [ratAt, aeval_algHom_apply,aeval_algHom_apply,RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.aeval_X_left_eq_algebraMap,← map_div₀,RatFunc.num_div_denom]

theorem covariant_ratAt (f : RatFunc k) : Covariant K (ratAt f : L → L) := by
  intro σ x
  change σ.restrictScalars k (aeval x f.num / aeval x f.denom) = _
  rw [map_div₀]; unfold ratAt
  change _ = aeval (σ.restrictScalars k x) _ / aeval (σ.restrictScalars k x) _
  simp only [aeval_algHom_apply]

/-- A descended unary form obtained in the orbit fork over `k(t)`. Its coefficient is
polynomial in the second coordinate with rational coefficients in the first. -/
noncomputable def unaryCoeff (P : (RatFunc k)[X]) (u v : K) (x : L) : L :=
  ∑ j ∈ Finset.range (P.natDegree+1), ratAt (P.coeff j) x * (second u v x)^j

theorem unaryCoeff_covariant (P : (RatFunc k)[X]) (u v : K) : Covariant K (unaryCoeff P u v : L → L) := by
  intro σ x
  unfold unaryCoeff
  simp only [map_sum, map_mul, map_pow, covariant_ratAt _ σ, second_covariant _ _ σ]

omit [Algebra k K] [IsScalarTower k K L] in
theorem unaryCoeff_eq (P : (RatFunc k)[X]) (u v : K) (ψ : RatFunc k →ₐ[k] L) {x y : L}
    (hx : ψ RatFunc.X = x) (hy : y = second u v x) : unaryCoeff P u v x = P.eval₂ ψ.toRingHom y := by
  subst x y
  simp only [unaryCoeff,eval₂_eq_sum_range,ratAt_eq]; rfl

/-- Count the same roots as in the ordinary separable-section theorem. -/
theorem fiber_card [IsAlgClosed L] [CharZero K] {p : K[X]} (hp : Irreducible p) :
    (fiber p L).card = p.natDegree := by
  classical
  have heq : (fiber p L : Set L) = p.rootSet L := by ext z; rw [Finset.mem_coe,mem_fiber,mem_rootSet]
  rw [← Set.ncard_coe_finset,heq,Set.ncard_eq_toFinset_card']
  simpa only [Set.toFinset_card] using Polynomial.card_rootSet_eq_natDegree (K := L) hp.separable (IsAlgClosed.splits (p.map (algebraMap K L)))

/-- The common-support section of size four. -/
theorem four_section [Normal K L] [CharZero L] {p : K[X]} (hp : Irreducible p) (h4 : (fiber p L).card = 4)
    (z : Fin 3 → L) (hinj : Function.Injective z) (hz : ∀ i, z i ∈ fiber p L)
    (hind : ∀ x ∈ fiber p L, x ≠ z 0 → AlgebraicIndependent k ![x,z 0])
    {A : L → L} (hA : Covariant K A) (hnz : A (z 0) ≠ 0)
    (hrel : ∀ D : Derivation k L L, ∑ i, A (z i)*D (z i) = 0) : False := by
  classical
  let t := Finset.univ.image z
  have ht : t.card=3 := by simp [t,Finset.card_image_of_injective _ hinj]
  have hsub : t ⊆ fiber p L := Finset.image_subset_iff.mpr (fun j _ => hz j)
  have hc : ((fiber p L) \ t).card=1 := by rw [Finset.card_sdiff_of_subset hsub,h4,ht]
  obtain ⟨x,hs⟩ := Finset.card_eq_one.mp hc
  have hx : x ∈ (fiber p L) \ t := hs ▸ Finset.mem_singleton_self _
  obtain ⟨hxf,hxt⟩ := Finset.mem_sdiff.mp hx
  have hxs : x ≠ z 0 := fun he => hxt (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have heq : (fiber p L).erase x = t := by
    ext a
    constructor
    · intro h; by_contra ha
      have hax := Finset.mem_erase.mp h
      have hsingle := hs ▸ Finset.mem_sdiff.mpr ⟨hax.2,ha⟩
      exact hax.1 (Finset.mem_singleton.mp hsingle)
    · intro h; exact Finset.mem_erase.mpr ⟨fun he => hxt (he ▸ h),hsub h⟩
  obtain ⟨σ,hσ⟩ := fiber_trans hp (hz 0) hxf
  refine omit_one hp hxf (hz 0) (hind _ hxf hxs) hA ?_ ?_
  · rw [← hσ,← hA σ]; exact (map_ne_zero_iff _ σ.injective).mpr hnz
  · intro D
    rw [heq,dsum,Finset.sum_image hinj.injOn]; exact hrel D

/-- The repeated support has exactly two distinct roots; the singleton role has its own
(possibly larger) generic section. -/
theorem two_section [Normal K L] [CharZero L] {p r : K[X]} (hr : Irreducible r)
    (h2 : (fiber p L).card = 2) (hr2 : 2 ≤ (fiber r L).card)
    {x₁ x₂ y : L} (hx₁ : x₁ ∈ fiber p L) (hx₂ : x₂ ∈ fiber p L) (h12 : x₁ ≠ x₂)
    (hy : y ∈ fiber r L) (hind : ∀ y' ∈ fiber r L, y ≠ y' → AlgebraicIndependent k ![y,y'])
    {A B : L → L} (hA : Covariant K A) (hB : Covariant K B) (hnz : B y ≠ 0)
    (hrel : ∀ D : Derivation k L L, A x₁ * D x₁ + A x₂ * D x₂ + B y * D y = 0) : False := by
  classical
  have hpair : ({x₁,x₂}:Finset L) = fiber p L := Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂)) (by simp [h2,h12])
  obtain ⟨y',hy',hne⟩ := Finset.exists_mem_ne (by omega : 1 < (fiber r L).card) y
  refine full_plus_one (p:=p) hr hy hy' (hind y' hy' hne.symm) hA hB hnz ?_
  simpa [← hpair,dsum,h12] using hrel


/-- A section polynomial over the center field certifies that each of its roots indexes
an actual unit-incidence with the given support equation. -/
def Supports (u v : K) (p : k[X][X]) (q : K[X]) (L : Type*) [Field L] [Algebra K L]
    [Algebra k L] : Prop :=
  ∀ a ∈ fiber q L, a ≠ algebraMap K L u ∧ p.eval₂ (aeval a).toRingHom (second u v a) = 0

omit [Algebra k K] [IsScalarTower k K L] in
theorem Supports.indep {u v : K} {p : k[X][X]} {q : K[X]} (hs : Supports u v p q L)
    (hgen : AlgebraicIndependent k ![algebraMap K L u,algebraMap K L v])
    (hir : Irreducible p) (hd : p.natDegree ≠ 0) {x y : L} (hx : x ∈ fiber q L)
    (hy : y ∈ fiber q L) (hne : x ≠ y) : AlgebraicIndependent k ![x,y] := by
  obtain ⟨hxu,hpx⟩ := hs x hx
  obtain ⟨hyu,hpy⟩ := hs y hy
  have unit (a : L) (h : a ≠ algebraMap K L u) :
      (algebraMap K L u-a) * (algebraMap K L v-second u v a)=1 := by
    have ha := sub_ne_zero.mpr h
    dsimp [second]; field_simp; ring
  exact independent_section_pair hgen hne (ordinate_algebraic hir hd hpx) (ordinate_algebraic hir hd hpy)
    (unit x hxu) (unit y hyu)

/-- Final generic-section contradiction for three slots on a common symmetric bidegree
`(2,2)` support: the generic circle has four roots. -/
theorem four_root_obstruction [Normal K L] [IsAlgClosed L] [CharZero K] [CharZero L]
    {u v : K} {p : k[X][X]} {q : K[X]} (hs : Supports u v p q L)
    (hgen : AlgebraicIndependent k ![algebraMap K L u,algebraMap K L v])
    (hp : Irreducible p) (hpd : p.natDegree ≠ 0) (hq : Irreducible q) (hqd : q.natDegree = 4)
    (z : Fin 3 → L) (hinj : Function.Injective z) (hz : ∀ i, aeval (z i) q = 0)
    (P : (RatFunc k)[X]) (hnz : unaryCoeff P u v (z 0) ≠ 0)
    (hrel : ∀ D : Derivation k L L, ∑ i, unaryCoeff P u v (z i)*D (z i) = 0) : False := by
  have hzp (i) : z i ∈ fiber q L := mem_fiber.mpr ⟨hq.ne_zero,hz i⟩
  exact four_section hq ((fiber_card hq).trans hqd) z hinj hzp
    (fun _ hx hne => hs.indep hgen hp hpd hx (hzp 0) hne) (unaryCoeff_covariant P u v) hnz hrel

/-- Final generic-section contradiction for two slots filling one common `(1,1)`
section and one on a different positive-bidegree section. Only the second section's
pair independence is needed here. -/
theorem two_root_obstruction [Normal K L] [IsAlgClosed L] [CharZero K] [CharZero L]
    {u v : K} {p : k[X][X]} {q r : K[X]} (hs : Supports u v p r L)
    (hgen : AlgebraicIndependent k ![algebraMap K L u,algebraMap K L v])
    (hp : Irreducible p) (hpd : p.natDegree ≠ 0) (hq : Irreducible q) (hqd : q.natDegree = 2)
    (hr : Irreducible r) (hrd : 2 ≤ r.natDegree) {x x' y : L} (hne : x ≠ x')
    (hx : aeval x q = 0) (hx' : aeval x' q = 0) (hy : aeval y r = 0)
    (P Q : (RatFunc k)[X]) (hnz : unaryCoeff Q u v y ≠ 0)
    (hrel : ∀ D : Derivation k L L, unaryCoeff P u v x*D x + unaryCoeff P u v x'*D x' +
       unaryCoeff Q u v y*D y = 0) : False := by
  have hy' : y ∈ fiber r L := mem_fiber.mpr ⟨hr.ne_zero,hy⟩
  exact two_section hr ((fiber_card hq).trans hqd) (hrd.trans_eq (fiber_card hr).symm)
    (mem_fiber.mpr ⟨hq.ne_zero,hx⟩) (mem_fiber.mpr ⟨hq.ne_zero,hx'⟩) hne hy'
    (fun _ h hne => hs.indep hgen hp hpd hy' h hne) (unaryCoeff_covariant P u v)
    (unaryCoeff_covariant Q u v) hnz hrel

/-- It is impossible for a proper triple to be entirely inside a section of size two. -/
theorem too_many_roots [IsAlgClosed L] [CharZero K] {q : K[X]} (hq : Irreducible q) (hd : q.natDegree < 3)
    (x : Fin 3 → L) (hx : Function.Injective x) (h : ∀ i, aeval (x i) q=0) : False := by
  classical
  have hsub : Finset.univ.image x ⊆ fiber q L := Finset.image_subset_iff.mpr fun i _ => mem_fiber.mpr ⟨hq.ne_zero,h i⟩
  have ht := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin,fiber_card hq] at ht
  omega

end Erdos104.SectionTrace19
