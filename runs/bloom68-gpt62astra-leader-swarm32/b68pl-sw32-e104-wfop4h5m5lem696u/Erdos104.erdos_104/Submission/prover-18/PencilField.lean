import FormalConjecturesUtil

/-! # Generic pencils of independent coordinates

A generic line in transcendence coordinates, with slopes transcendental even over the
entire original data field, reduces to a one-parameter field without making any
nonconstant element of the data field constant. -/

noncomputable section

namespace Erdos104.PencilField

open Function Set
open scoped IntermediateField

variable {ι : Type*}

/-- A single coordinate followed by an indexed family. -/
def block {A : Type*} (a : A) (z : ι → A) (o : Option ι) : A := o.elim a z

private def fromOpt : Option ι → Sum ι Unit
  | none => .inr ()
  | some i => .inl i
private def toOpt : Sum ι Unit → Option ι
  | .inl i => some i
  | .inr _ => none
private lemma fromOpt_inj : Injective (@fromOpt ι) := by
  rintro (_|i) (_|j) <;> simp [fromOpt]
private lemma toOpt_inj : Injective (@toOpt ι) := by
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [toOpt]

section Ring
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A family independent over a single adjoined coordinate. -/
theorem block_iff (a : A) (z : ι → A) : AlgebraicIndependent k (block a z) ↔
    Transcendental k a ∧ AlgebraicIndependent (Algebra.adjoin k {a}) z := by
  have h : AlgebraicIndependent k (block a z) ↔
      AlgebraicIndependent k (Sum.elim z (fun _:Unit ↦ a)) := by
    constructor
    · intro h
      convert h.comp toOpt toOpt_inj using 1
      funext o; rcases o with i|⟨⟩ <;> rfl
    · intro h
      convert h.comp fromOpt fromOpt_inj using 1
      funext o; cases o <;> rfl
  rw [h, AlgebraicIndependent.sumElim_iff, algebraicIndependent_unique_type_iff,
    Set.range_const (ι := Unit)]

/-- Lift a single transcendental coordinate followed by a tower-independent family. -/
theorem first_tower {E : Type*} [CommRing E] [Algebra k E] [Algebra E A] [IsScalarTower k E A]
    (x : E) (hx : Transcendental k x) {z : ι→A} (hz : AlgebraicIndependent E z) :
    AlgebraicIndependent k (block (algebraMap E A x) z) := by
  have ha : AlgebraicIndependent k (fun _:Unit ↦ x) := algebraicIndependent_unique_type_iff.mpr hx
  convert (ha.sumElim_comp hz).comp fromOpt fromOpt_inj using 1
  funext o; cases o <;> rfl

end Ring

section Generic
variable {E Ω Λ : Type*} [Field E] [Field Ω] [Field Λ]
    [Algebra E Ω] [Algebra Ω Λ] [Algebra E Λ] [IsScalarTower E Ω Λ]

/-- Affine transformations in each independent coordinate preserve independence. -/
private theorem affineAI {S A : Type*} [Field S] [Field A] [Algebra S A]
    {u : ι → A} (hu : AlgebraicIndependent S u) (t : ι → S) {a : S} (ha : a ≠ 0) :
    AlgebraicIndependent S (fun i ↦ algebraMap S A (t i) + algebraMap S A a * u i) := by
  let f (i : ι) := Polynomial.C a * Polynomial.X + Polynomial.C (t i)
  have htrans i : Transcendental S (f i) := by
    apply Polynomial.transcendental
    · simp [f, Polynomial.natDegree_linear ha]
    · simpa [f, Polynomial.leadingCoeff_linear ha] using mem_nonZeroDivisors_of_ne_zero ha
  simpa [f, add_comm] using hu.polynomial_aeval_of_transcendental htrans

/-- A second generic value of the line parameter produces a *whole tuple* independent
even over the coefficient field of the original coordinates. -/
theorem independent_line {v : ι→Ω} (hv : AlgebraicIndependent E v)
    (t : ι→E) (T : E) {Y : Λ} (hY : Transcendental Ω Y) :
    AlgebraicIndependent E (block Y (fun i ↦ algebraMap E Λ (t i) +
      (Y-algebraMap E Λ T)*algebraMap Ω Λ (v i))) := by
  let U := E⟮Y⟯
  have hv' : AlgebraicIndependent E (algebraMap Ω Λ ∘ v) :=
    hv.map' (f := IsScalarTower.toAlgHom E Ω Λ) (algebraMap Ω Λ).injective
  have hboth : AlgebraicIndependent E (block Y (algebraMap Ω Λ ∘ v)) :=
    (hv'.option_iff_transcendental _).2 (by
      have h : AlgebraicIndependent Ω (fun _ : Unit ↦ Y) := algebraicIndependent_unique_type_iff.mpr hY
      have he := AlgebraicIndependent.sumElim_iff.mp (hv.sumElim_comp h)
      exact algebraicIndependent_unique_type_iff.mp he.2)
  have h := (block_iff Y (algebraMap Ω Λ ∘ v)).mp hboth
  have hVU : AlgebraicIndependent U (algebraMap Ω Λ ∘ v) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr h.2
  let Y' : U := ⟨Y,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hne : Y' - algebraMap E U T ≠ 0 := by
    intro he; apply h.1
    have eqn := congrArg ((↑) : U → Λ) (sub_eq_zero.mp he)
    change Y = algebraMap E Λ T at eqn
    rw [eqn]; exact isAlgebraic_algebraMap T
  have hi := affineAI hVU (fun i ↦ algebraMap E U (t i)) hne
  apply (block_iff _ _).mpr
  refine ⟨h.1,(IntermediateField.algebraicIndependent_adjoin_iff (s := {Y})).mp ?_⟩
  simpa only [map_sub, ← IsScalarTower.algebraMap_apply E U Λ,
    show algebraMap U Λ Y' = Y by rfl, Function.comp_apply] using hi

end Generic

section Shear
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A triangular shear in coordinates `T,v,t`. -/
private def shear {A : Type*} [CommRing A] (s : A) (z : Option (ι ⊕ ι) → A) :
    Option (ι ⊕ ι) → A
  | none => z none
  | some (.inl i) => z (some (.inl i))
  | some (.inr i) => z (some (.inr i)) + s * (z (some (.inl i)) * z none)

private theorem shear_independent {z : Option (ι ⊕ ι) → A} (hz : AlgebraicIndependent R z)
    (s : R) : AlgebraicIndependent R (shear (algebraMap R A s) z) := by
  let g (s : R) := shear (MvPolynomial.C s) (MvPolynomial.X (R := R) (σ := Option (ι ⊕ ι)))
  have hinv : (MvPolynomial.aeval (g (-s))).comp (MvPolynomial.aeval (g s)) =
      AlgHom.id R _ := by
    ext ( _ | (i|i)) <;> simp [g,shear]
  have hAI : AlgebraicIndependent R (g s) := by
    change Injective (MvPolynomial.aeval (g s))
    apply Function.LeftInverse.injective (g := MvPolynomial.aeval (g (-s)))
    intro p; exact DFunLike.congr_fun hinv p
  convert hz.aeval_of_algebraicIndependent hAI using 1
  funext o; rcases o with _|(i|i) <;> simp [shear,g]

end Shear

section Line
variable {k E Ω : Type*} [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]

/-- The field generated by all slopes and intercepts of the generic line. -/
def constants (k : Type*) {E Ω : Type*} [Field k] [Field E] [Field Ω]
    [Algebra E Ω] [Algebra k Ω] (t : ι → E) (T : E) (v : ι → Ω) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range <| Sum.elim v (fun i ↦
    algebraMap E Ω (t i) - v i * algebraMap E Ω T))

private def spread : Option (ι ⊕ ι) → ι ⊕ Option ι
  | none => .inr none
  | some (.inl i) => .inl i
  | some (.inr i) => .inr (some i)
private lemma spread_inj : Injective (@spread ι) := by
  rintro (_ | (i|i)) (_ | (j|j)) <;> simp [spread]

/-- The slopes, intercepts and one remaining parameter are independent. -/
theorem independent_line_coordinates {t : ι→E} {T : E} (ht : AlgebraicIndependent k (block T t))
    {v : ι→Ω} (hv : AlgebraicIndependent E v) :
    AlgebraicIndependent k (block (algebraMap E Ω T) (Sum.elim v (fun i ↦
      algebraMap E Ω (t i) - v i * algebraMap E Ω T))) := by
  have hh := (ht.sumElim_comp hv).comp spread spread_inj
  convert shear_independent hh (-1) using 1
  funext o; rcases o with _|(i|i) <;> simp [shear,spread,block,sub_eq_add_neg]

/-- Original parameter remains transcendental over all slopes and intercepts. -/
theorem parameter_transcendental {t : ι→E} {T : E} (ht : AlgebraicIndependent k (block T t))
    {v : ι→Ω} (hv : AlgebraicIndependent E v) :
    Transcendental (constants k t T v) (algebraMap E Ω T) :=
  IntermediateField.transcendental_adjoin_iff.mpr
    (AlgebraicIndependent.option_iff.mp (independent_line_coordinates ht hv)).2

/-- Moving `T` to another parameter does not destroy independence in the reverse direction
if the original `T` is transcendental over the coefficients of the family. -/
private theorem replay {k C A D σ : Type*} [Field k] [Field C] [Field A] [Field D]
    [Algebra k C] [Algebra C A] [Algebra k A] [IsScalarTower k C A]
    [Algebra C D] [Algebra k D] [IsScalarTower k C D] (z : σ → Polynomial C)
    {T : A} (hT : Transcendental C T) {Y : D}
    (hi : AlgebraicIndependent k (fun i ↦ Polynomial.aeval Y (z i))) :
    AlgebraicIndependent k (fun i ↦ Polynomial.aeval T (z i)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let Q := MvPolynomial.aeval z p
  have hq : Polynomial.aeval T Q = 0 := by
    have eqn := DFunLike.congr_fun (MvPolynomial.comp_aeval z ((Polynomial.aeval T).restrictScalars k)) p
    exact eqn.trans hp
  have hz : Q = 0 := transcendental_iff.mp hT Q hq
  apply hi.eq_zero_of_aeval_eq_zero
  have eqn := DFunLike.congr_fun (MvPolynomial.comp_aeval z ((Polynomial.aeval Y).restrictScalars k)) p
  exact eqn.symm.trans (show (Polynomial.aeval Y) Q = 0 by rw [hz,map_zero])

/-- Simultaneous pencil preservation: algebraic dependence of an original transcendental
on the old coordinates cannot make it algebraic over the new constants. -/
theorem preserve {t : ι→E} {T : E} (ht : AlgebraicIndependent k (block T t))
    {v : ι→Ω} (hv : AlgebraicIndependent E v) {x : E} (hx : Transcendental k x)
    (halg : IsAlgebraic (Algebra.adjoin k (range (block T t))) x) :
    Transcendental (constants k t T v) (algebraMap E Ω x) := by
  intro hxb
  let B := constants k t T v
  let b (i : ι) := algebraMap E Ω (t i) - v i * algebraMap E Ω T
  have memB (i : ι ⊕ ι) : Sum.elim v b i ∈ B :=
    IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  let C := (B : Type _)⟮algebraMap E Ω x⟯
  have : Algebra.IsAlgebraic B C := IntermediateField.isAlgebraic_adjoin_simple hxb.isIntegral
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr (algebraMap B C).injective
  have hT : Transcendental C (algebraMap E Ω T) :=
    (Algebra.IsAlgebraic.transcendental_iff B C (A := Ω)).mp (parameter_transcendental ht hv)
  let Λ := RatFunc Ω
  let Y : Λ := RatFunc.X
  have hY : Transcendental Ω Y := RatFunc.transcendental_X
  have : IsScalarTower k C Ω := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower k C Λ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k Ω Λ, IsScalarTower.algebraMap_apply C Ω Λ,
      ←IsScalarTower.algebraMap_apply k C Ω]
  let x' : C := ⟨_,IntermediateField.mem_adjoin_simple_self _ _⟩
  let u (i : ι ⊕ ι) : C := algebraMap B C ⟨_,memB i⟩
  let z : Option (Option ι) → Polynomial C := block (Polynomial.C x')
    (block Polynomial.X fun i ↦ Polynomial.C (u (.inr i)) + Polynomial.C (u (.inl i)) * Polynomial.X)
  have hnew := first_tower x hx (independent_line hv t T hY)
  have hm (c : C) : algebraMap C Λ c = algebraMap Ω Λ (c:Ω) := IsScalarTower.algebraMap_apply _ _ _ _
  have hnew' : AlgebraicIndependent k (fun i ↦ Polynomial.aeval Y (z i)) := by
    convert hnew using 1 <;> try rfl
    funext o; rcases o with _|(_|i)
    · change Polynomial.aeval Y (Polynomial.C x') = algebraMap E Λ x
      rw [Polynomial.aeval_C,hm,IsScalarTower.algebraMap_apply E Ω Λ]
    · exact Polynomial.aeval_X _
    · change Polynomial.aeval Y (Polynomial.C (u _) + Polynomial.C (u _) * Polynomial.X) = _
      simp only [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,hm]
      change algebraMap Ω Λ (b i) + algebraMap Ω Λ (v i) * Y = algebraMap E Λ (t i) +
        (Y - algebraMap E Λ T) * algebraMap Ω Λ (v i)
      simp only [b,map_sub,map_mul,← IsScalarTower.algebraMap_apply E Ω Λ]; ring
  have hold := replay z hT hnew'
  have hboth : AlgebraicIndependent k (block x (block T t)) := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E Ω)
    convert hold using 1
    funext o; rcases o with _|(_|i)
    · change algebraMap E Ω x = Polynomial.aeval (algebraMap E Ω T) (Polynomial.C x')
      rw [Polynomial.aeval_C]; rfl
    · exact (Polynomial.aeval_X _).symm
    · change _ = Polynomial.aeval (algebraMap E Ω T)
        (Polynomial.C (u _) + Polynomial.C (u _) * Polynomial.X)
      simp only [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
      change algebraMap E Ω (t i) = b i + v i * algebraMap E Ω T
      simp [b]
  exact (AlgebraicIndependent.option_iff.mp hboth).2 halg

/-- On a transcendence basis the result holds for *every* nonalgebraic original element. -/
theorem constants_transcendental {t : ι → E} {T : E} (ht : IsTranscendenceBasis k (block T t))
    {v : ι → Ω} (hv : AlgebraicIndependent E v) (x : E) (hx : Transcendental k x) :
    Transcendental (constants k t T v) (algebraMap E Ω x) :=
  preserve ht.1 hv hx (ht.isAlgebraic.1 x)

/-- A finite field model over any field containing the images of a transcendence basis. -/
private theorem basechange {δ : Type*} (z : δ→E) (hz : IsTranscendenceBasis k z)
    [Algebra.EssFiniteType k E] (L : IntermediateField k Ω)
    (hm : ∀ i, algebraMap E Ω (z i) ∈ L) :
    ∃ M : IntermediateField L Ω, FiniteDimensional L M ∧ ∀ x : E, algebraMap E Ω x ∈ M := by
  let f := IsScalarTower.toAlgHom k E Ω
  let A := IntermediateField.adjoin k (range z)
  have hle : A ≤ L.comap f := IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hm)
  let g := (f.comp A.val).codRestrict L.toSubalgebra (fun x ↦ hle x.2)
  let : Algebra A L := g.toRingHom.toAlgebra
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ha (x : E) : IsAlgebraic L (algebraMap E Ω x) := by
    have xa : IsAlgebraic A (algebraMap E Ω x) :=
      (hz.isAlgebraic_field.1 x).algHom (IsScalarTower.toAlgHom A E Ω)
    exact xa.extendScalars g.injective
  obtain ⟨s,hs,hgen⟩ := IntermediateField.fg_def.mp (IntermediateField.fg_top k E)
  let M := IntermediateField.adjoin L (f '' s)
  have : Finite (f '' s) := (hs.image f).to_subtype
  refine ⟨M, IntermediateField.finiteDimensional_adjoin ?_, fun x ↦ ?_⟩
  · rintro _ ⟨e,_,rfl⟩; exact (ha e).isIntegral
  · have le : IntermediateField.adjoin k s ≤ (M.restrictScalars k).comap f := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact fun e he ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f he)
    exact le (show x ∈ IntermediateField.adjoin k s by simp [hgen])

/-- The field of the enlarged constants, taken inside the common ambient field. -/
abbrev closedConstants (k : Type*) {E Ω : Type*} [Field k] [Field E] [Field Ω]
    [Algebra E Ω] [Algebra k Ω] (t : ι→E) (T : E) (v : ι→Ω) :=
  algebraicClosure (constants k t T v) Ω

/-- Over an algebraically closed base the original data and the new constants intersect
exactly in the base. -/
theorem intersection [IsAlgClosed k] {t : ι→E} {T : E} (ht : IsTranscendenceBasis k (block T t))
    {v : ι→Ω} (hv : AlgebraicIndependent E v) (x : E) :
    algebraMap E Ω x ∈ closedConstants k t T v ↔ x ∈ range (algebraMap k E) := by
  rw [mem_algebraicClosure_iff]
  constructor
  · intro h
    by_contra hn
    have ht' : Transcendental k x := by
      intro ha; apply hn
      have hmem := mem_algebraicClosure_iff.mpr ha
      rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E), IntermediateField.mem_bot] at hmem
    exact constants_transcendental ht hv x ht' h
  · rintro ⟨c,rfl⟩
    rw [← IsScalarTower.algebraMap_apply k E Ω, IsScalarTower.algebraMap_apply k (constants k t T v) Ω]
    exact isAlgebraic_algebraMap _

/-- The pencil theorem with algebraic closure of the constant field. When the ambient Ω is
algebraically closed, `closedConstants` is algebraically closed. `L` is the rational
function field over these constants in the remaining coordinate; all the original
elements are in a single finite extension of `L`. -/
theorem pencil [Algebra.EssFiniteType k E] {t : ι→E} {T : E} (ht : IsTranscendenceBasis k (block T t))
    {v : ι→Ω} (hv : AlgebraicIndependent E v) :
    let D := closedConstants k t T v
    let L := (D : Type _)⟮algebraMap E Ω T⟯
    Transcendental D (algebraMap E Ω T) ∧
    (∀ x : E, Transcendental k x → Transcendental D (algebraMap E Ω x)) ∧
    ∃ M : IntermediateField L Ω, FiniteDimensional L M ∧ ∀ x : E, algebraMap E Ω x ∈ M := by
  intro D L
  let B := constants k t T v
  have : FaithfulSMul B D := (faithfulSMul_iff_algebraMap_injective B D).mpr (algebraMap B D).injective
  have mov (a : Ω) : Transcendental B a → Transcendental D a := (Algebra.IsAlgebraic.transcendental_iff B D).mp
  refine ⟨mov _ (parameter_transcendental ht.1 hv),fun x h ↦ mov _ (constants_transcendental ht hv _ h),?_⟩
  have : IsScalarTower k D Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let L' := L.restrictScalars k
  have hT : algebraMap E Ω T ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have hin (y : Ω) (h : y ∈ B) : y ∈ L := by
    have hd : y ∈ D := mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨y,h⟩ : B))
    exact L.algebraMap_mem (⟨y,hd⟩ : D)
  have htL (o : Option ι) : algebraMap E Ω (block T t o) ∈ L' := by
    cases o with
    | none => exact hT
    | some i =>
      change algebraMap E Ω (t i) ∈ L
      have h1 : v i ∈ B := IntermediateField.subset_adjoin _ _ ⟨Sum.inl i,rfl⟩
      have h2 : algebraMap E Ω (t i) - v i * algebraMap E Ω T ∈ B :=
        IntermediateField.subset_adjoin _ _ ⟨Sum.inr i,rfl⟩
      simpa using L.add_mem (hin _ h2) (L.mul_mem (hin _ h1) hT)
  exact basechange _ ht L' htL

end Line

/-- One explicit ambient field providing genuinely generic slopes over all original data. -/
abbrev Ambient (ι E : Type*) [Field E] := AlgebraicClosure (FractionRing (MvPolynomial ι E))

/-- Free polynomial variables, embedded into the common algebraically closed field. -/
def slopes (ι E : Type*) [Field E] (i : ι) : Ambient ι E :=
  algebraMap (MvPolynomial ι E) (Ambient ι E) (MvPolynomial.X i)

theorem independent_slopes (ι E : Type*) [Field E] : AlgebraicIndependent E (slopes ι E) := by
  let P := MvPolynomial ι E
  let F := FractionRing P
  have hinj : Injective (algebraMap P (Ambient ι E)) := by
    rw [IsScalarTower.algebraMap_eq P F (Ambient ι E)]
    exact (algebraMap F _).injective.comp (IsFractionRing.injective P F)
  exact (MvPolynomial.algebraicIndependent_X ι E).map' (f := IsScalarTower.toAlgHom E P _) hinj

section Canonical
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- A basis can be chosen among specified generators, keeping a specified transcendental
seed as the univariate pencil parameter. -/
theorem among_generators {S : Set E} (hs : IntermediateField.adjoin k S = ⊤)
    {T : E} (hT : T ∈ S) (ht : Transcendental k T) :
    ∃ U : Set E, ∃ hu : T ∈ U, U ⊆ S ∧ IsTranscendenceBasis k
      (block T fun i : {u : U // u ≠ ⟨T,hu⟩} ↦ (i.1 : E)) := by
  classical
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k S) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (by rw [hs]; infer_instance)
  have hsingle : AlgebraicIndepOn k id ({T} : Set E) :=
    (algebraicIndependent_singleton_iff (⟨T,rfl⟩ : ({T} : Set E))).mpr ht
  obtain ⟨U,hu,hS,HB⟩ := exists_isTranscendenceBasis_between {T} S (singleton_subset_iff.mpr hT) hsingle
  let u : U := ⟨T,hu (rfl : T ∈ ({T} : Set E))⟩
  refine ⟨U,u.2,hS,?_⟩
  convert HB.comp_equiv (Equiv.optionSubtypeNe u) using 1
  funext o; cases o <;> rfl

/-- Canonical pencil: there is no ambient-field or existence-of-independent-slopes
assumption. The new constant field is actually algebraically closed. -/
theorem canonical_pencil [Algebra.EssFiniteType k E] {t : ι→E} {T : E}
    (ht : IsTranscendenceBasis k (block T t)) :
    let Ω := Ambient ι E
    let D := closedConstants k t T (slopes ι E)
    let L := (D : Type _)⟮algebraMap E Ω T⟯
    IsAlgClosed D ∧ Transcendental D (algebraMap E Ω T) ∧
    (∀ x : E, Transcendental k x → Transcendental D (algebraMap E Ω x)) ∧
    ∃ M : IntermediateField L Ω, FiniteDimensional L M ∧ ∀ x : E, algebraMap E Ω x ∈ M := by
  intro Ω D L
  exact ⟨IsAlgClosure.isAlgClosed (constants k t T (slopes ι E)),pencil ht (independent_slopes ι E)⟩
end Canonical

end Erdos104.PencilField
