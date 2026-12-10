import FormalConjecturesUtil

/-! # Lifting finite separable function-field covers to ordinary formal arcs

A field embedding into `K⟦X⟧` is trivially valued.  For a finite separable
extension of that field, *every* prescribed compatible embedding into the
residue field has a lift along the arc, not just a map into Puiseux series.
The lift works simultaneously on the entire extension.
-/

open Polynomial
open scoped PowerSeries
noncomputable section
namespace Erdos104.ArcLift

variable {K : Type*} [Field K]

local notation "res" => (PowerSeries.constantCoeff (R:=K))

/-- Ordinary simple-root Hensel lifting in the exact `K⟦X⟧ → K` chart. -/
theorem hensel_section {P : (K⟦X⟧)[X]} (hP : P.Monic) {p : K} (hp : (P.map res).IsRoot p)
    (hd : (P.map res).derivative.eval p≠0) : ∃ b : K⟦X⟧, P.IsRoot b ∧ res b=p := by
  let I : Ideal K⟦X⟧ := Ideal.span {PowerSeries.X}
  let a₀ := PowerSeries.C p
  have he : res a₀ = p := PowerSeries.constantCoeff_C _
  have h0 : P.eval a₀ ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,← eval_map_apply,he]
    exact hp
  have h1 : IsUnit (P.derivative.eval a₀) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply Ne.isUnit
    simpa only [← eval_map_apply,he,derivative_map] using hd
  obtain ⟨b,hb,hb0⟩ := HenselianRing.is_henselian P hP a₀ h0 (h1.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,sub_eq_zero,he] at hb0
  exact ⟨b,hb,hb0⟩

/-- Lift a specified residue embedding of the entire finite cover, extending
the given arc on its base.  No algebraically closed hypothesis is required
if the chosen residue embedding `σ` is supplied. -/
theorem lift_specified {A E : Type*} [Field A] [Field E] [Algebra A E] [FiniteDimensional A E]
    [Algebra.IsSeparable A E] (f : A →+* K⟦X⟧) (σ : E →+* K)
    (hσ : ∀ a, σ (algebraMap A E a)=res (f a)) :
    ∃ Φ : E →+* K⟦X⟧, (∀a, Φ (algebraMap A E a)=f a) ∧ ∀x,res (Φ x)=σ x := by
  let : Algebra A K⟦X⟧ := f.toAlgebra
  let : Algebra A K := ((res).comp f).toAlgebra
  let ρ : E →ₐ[A] K := { σ with commutes' := hσ }
  let rr : K⟦X⟧ →ₐ[A] K := { res with commutes' := fun _ => rfl }
  let B := Field.powerBasisOfFiniteOfSeparable A E
  let M := minpoly A B.gen
  let P := M.map f
  have hp : P.Monic := (minpoly.monic B.isIntegral_gen).map f
  have hh : (P.map res).IsRoot (ρ B.gen) := by
    rw [IsRoot.def,Polynomial.eval_map,eval₂_map]
    change aeval (ρ B.gen) M = 0
    rw [aeval_algHom_apply]
    simp [M]
  have hM : M.Separable := Algebra.IsSeparable.isSeparable A B.gen
  have hsep : (P.map res).Separable := hM.map.map
  have hd : (P.map res).derivative.eval (ρ B.gen)≠0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id K) hh.eq_zero
  obtain ⟨b,hb,hb0⟩ := hensel_section hp hh hd
  have hb' : aeval b M = 0 := by
    change eval₂ f b M = 0
    rw [← eval_map]; exact hb
  let Φ := B.lift b hb'
  refine ⟨Φ.toRingHom, fun a => Φ.commutes a, ?_⟩
  have h : rr.comp Φ=ρ := B.algHom_ext (by simpa [Φ,rr] using hb0)
  intro x
  exact AlgHom.congr_fun h x

/-- Every finite separable cover of a field of ordinary unit-valued arcs has
an ordinary arc lift when the residue coefficients are algebraically closed. -/
theorem lift [IsAlgClosed K] {A : Type*} (E : Type*) [Field A] [Field E] [Algebra A E]
    [FiniteDimensional A E] [Algebra.IsSeparable A E] (f : A →+* K⟦X⟧) :
    ∃ Φ : E →+* K⟦X⟧, ∀a, Φ (algebraMap A E a)=f a := by
  let : Algebra A K := ((res).comp f).toAlgebra
  let σ : E →ₐ[A] K := IsAlgClosed.lift
  obtain ⟨Φ,h,_⟩ := lift_specified f σ.toRingHom σ.commutes
  exact ⟨Φ,h⟩

open scoped nonZeroDivisors TensorProduct

/-- A transcendental residue abscissa admits substitution of every rational
function without poles along the whole formal disk. -/
theorem rational_arc {k : Type*} [Field k] [Algebra k K] (z : K⟦X⟧)
    (hz : Transcendental k (res z)) :
    ∃ φ : RatFunc k →+* K⟦X⟧, φ RatFunc.X=z ∧
      ∀ a : k, φ (RatFunc.C a)=PowerSeries.C (algebraMap k K a) := by
  let C₀ := (PowerSeries.C (R:=K)).comp (algebraMap k K)
  let g := eval₂RingHom C₀ z
  have he (p : k[X]) : res (g p)=aeval (res z) p := by
    change res (eval₂ C₀ z p) = eval₂ (algebraMap k K) (res z) p
    rw [hom_eval₂]
    have eq : (res).comp C₀=algebraMap k K := by ext; simp [C₀]
    rw [eq]
  have h (b : k[X]⁰) : IsUnit (g b) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply Ne.isUnit
    rw [he]
    exact fun hh => nonZeroDivisors.ne_zero b.2 (transcendental_iff.mp hz _ hh)
  use IsLocalization.lift (S:=RatFunc k) h
  constructor
  · rw [← RatFunc.algebraMap_X,IsLocalization.lift_eq]; exact eval₂_X ..
  · intro a; rw [← RatFunc.algebraMap_C,IsLocalization.lift_eq]; exact eval₂_C ..

/-- A homomorphism from an algebraic domain is injective as soon as its
composition with the coefficient-ring map is. This needs no integral-finite
degree bound: every nonzero principal ideal meets the base. -/
theorem injective_of_algebraic {R S T : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Ring T] (f : S →+* T) (hbase : Function.Injective (f.comp (algebraMap R S)))
    (h : ∀ s : S,IsAlgebraic R s) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hxx
  obtain ⟨r,hr,⟨t,ht⟩⟩ := (h x).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hxx)
  apply hr
  apply hbase
  simp [ht,hx]

/-- Test a product of two record covers for genericity by just one abscissa.
The constant record field is `A`, the moving one is `C`. Geometric
integrality is expressed as `IsDomain (A ⊗[k] C)`. Only algebraicity over the
coordinate in the moving input is used, in a polynomial-presentation form.
A nonconstant test in the target exposes every nonzero rational denominator
by the principal-ideal contraction argument. -/
theorem product_injective {k A C S : Type*} [Field k] [Field A] [Field C] [Ring S]
    [Algebra k A] [Algebra k C] [IsDomain (A ⊗[k] C)] (f : A ⊗[k] C →+* S) (z : C)
    (hc : ∀ y : C,∃ P : (k[X])[X], P≠0 ∧ eval₂ (aeval z).toRingHom y P = 0)
    (hi : Function.Injective (f.comp
      (aeval (Algebra.TensorProduct.includeRight (A:=A) z) : A[X] →ₐ[A] A ⊗[k] C).toRingHom)) :
    Function.Injective f := by
  let T := A ⊗[k] C
  let i : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  let B : A[X] →ₐ[A] T := aeval (i z)
  let B₀ : k[X] →ₐ[k] C := aeval z
  let ι := mapRingHom (algebraMap k A)
  let : Algebra A[X] T := B.toRingHom.toAlgebra
  let : Algebra k[X] C := B₀.toRingHom.toAlgebra
  have hcomm : B.toRingHom.comp ι=i.toRingHom.comp B₀.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [B,B₀,ι,IsScalarTower.algebraMap_apply k A T]
    · simp [B,B₀,ι]
  have hy (y : C) : IsAlgebraic A[X] (i y) := by
    have halg : IsAlgebraic k[X] y := hc y
    apply halg.ringHom_of_comp_eq ι i.toRingHom
    · exact Polynomial.map_injective _ (algebraMap k A).injective
    · exact hcomm
  apply injective_of_algebraic (R:=A[X]) f hi
  intro q
  induction q using TensorProduct.induction_on with
  | zero => exact isAlgebraic_zero
  | add u v hu hv => exact hu.add hv
  | tmul a c =>
    have h : IsAlgebraic A[X] (B (Polynomial.C a)) := isAlgebraic_algebraMap _
    have eq : B (Polynomial.C a)*(i c)= a ⊗ₜ[k] c := by
      simp [B,i,T,Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    exact eq ▸ h.mul (hy c)

/-- A spatially nonconstant power series over a field is transcendental over
that field.  This includes positive characteristic, without perfectness. -/
theorem series_transcendental (z : K⟦X⟧) (hz : z≠PowerSeries.C (res z)) : Transcendental K z := by
  rintro ⟨p,hp,he⟩
  obtain ⟨q,hq,hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (res z)
  have hne : z-(algebraMap K K⟦X⟧) (res z)≠0 := sub_ne_zero.mpr hz
  rw [hq,map_mul,map_pow,map_sub,aeval_X,aeval_C] at he
  have hqz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hne)
  apply hnd
  apply dvd_iff_isRoot.mpr
  change q.eval (res z)=0
  have h := congrArg res hqz
  change res (eval₂ PowerSeries.C z q)=res 0 at h
  simpa only [hom_eval₂,PowerSeries.constantCoeff_comp_C,map_zero,eval₂_id] using h

/-- Turn the usual curve hypothesis `C` algebraic over the simple intermediate
field `k(z)` into denominator-free polynomial equations for arbitrary records. -/
theorem curve_certificates {k C : Type*} [Field k] [Field C] [Algebra k C]
    (z : C) (hc : ∀ y : C,IsAlgebraic (↥(IntermediateField.adjoin k {z})) y) :
    ∀ y : C,∃ P : (k[X])[X], P≠0 ∧ eval₂ (aeval z).toRingHom y P = 0 := by
  intro y
  let U := Algebra.adjoin k ({z} : Set C)
  obtain ⟨P,hp,he⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp (hc y)
  let ev : k[X] →ₐ[k] U := aeval (⟨z,Algebra.subset_adjoin (Set.mem_singleton z)⟩ : U)
  have ev_apply (q : k[X]) : (ev q : C)=aeval z q := by
    exact (aeval_algHom_apply U.val _ _).symm
  have hsurj : Function.Surjective ev := by
    intro ⟨r,hr⟩
    dsimp [U] at hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨q,hq⟩ := hr
    exact ⟨q,Subtype.ext (by rw [ev_apply]; exact hq)⟩
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective ev.toRingHom hsurj P
  refine ⟨Q,fun hh => hp (by rw [←hQ,hh,Polynomial.map_zero]), ?_⟩
  rw [← hQ,aeval_def,eval₂_map] at he
  have heval : (algebraMap U C).comp ev.toRingHom = (aeval z).toRingHom := RingHom.ext ev_apply
  rwa [heval] at he

/-- Frozen/moving product integration. The entire two-record function ring
embeds in the unramified disk, so all rational formulas specialize to its
fraction field. The constant base may even be a proper subfield of `K`.
No derivative, second independent deformation parameter, or algebraic closure
of `K` is used in the injectivity argument. -/
theorem constant_moving_injective {k A C : Type*} [Field k] [Field A] [Field C]
    [Algebra k A] [Algebra k C] [Algebra k K] [IsDomain (A ⊗[k] C)]
    (σ : A →ₐ[k] K) (φ : C →ₐ[k] K⟦X⟧) (z : C) (hv : φ z≠PowerSeries.C (res (φ z)))
    (hc : ∀ y : C,IsAlgebraic (↥(IntermediateField.adjoin k {z})) y) :
    Function.Injective (Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k K K⟦X⟧).comp σ) φ
      (fun _ _ => Commute.all ..)) := by
  let g := (IsScalarTower.toAlgHom k K K⟦X⟧).comp σ
  let f := Algebra.TensorProduct.lift g φ (fun _ _ => Commute.all ..)
  let j : C →ₐ[k] (A ⊗[k] C) := Algebra.TensorProduct.includeRight
  let ev : A[X] →ₐ[A] (A ⊗[k] C) := aeval (j z)
  have he : f.toRingHom.comp ev.toRingHom = (aeval (φ z)).toRingHom.comp (mapRingHom σ.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [f,ev,Algebra.TensorProduct.algebraMap_apply,g]
    · simp [f,ev,j]
  apply product_injective f.toRingHom z (curve_certificates z hc)
  rw [show (aeval (Algebra.TensorProduct.includeRight z) : A[X] →ₐ[A] A ⊗[k] C)=ev from rfl,he]
  exact (transcendental_iff_injective.mp (series_transcendental _ hv)).comp
    (Polynomial.map_injective _ σ.injective)

/-- Realize an entire finite cover of the plane curve field.  `P` is a
denominator-cleared equation for the ordinate `B.gen` over `k(x)` (up to an
arbitrary nonzero scalar).  The ordinate at the chosen point of the secant
is prescribed, not left as one of many conjugate roots. -/
theorem plane_cover_arc {k F E : Type*} [Field k] [Algebra k K] [Field F] [Field E]
    [Algebra (RatFunc k) F] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsAlgClosed K] (B : PowerBasis (RatFunc k) F) (P : (k[X])[X])
    (u : RatFunc k) (hu : u≠0)
    (hEq : P.map (algebraMap k[X] (RatFunc k)) = Polynomial.C u * minpoly (RatFunc k) B.gen)
    (z w : K⟦X⟧) (hz : Transcendental k (res z)) (hP : P.eval₂ (aeval z).toRingHom w=0) :
    ∃ φ : E →+* K⟦X⟧,
      φ (algebraMap F E (algebraMap (RatFunc k) F RatFunc.X))=z ∧
      φ (algebraMap F E B.gen)=w ∧
      ∀ a : k, φ (algebraMap F E (algebraMap (RatFunc k) F (RatFunc.C a))) =
        PowerSeries.C (algebraMap k K a) := by
  obtain ⟨γ,hz',hconst⟩ := rational_arc z hz
  let : Algebra (RatFunc k) K⟦X⟧ := γ.toAlgebra
  have heval : γ.comp (algebraMap k[X] (RatFunc k))=(aeval z : k[X] →ₐ[k] K⟦X⟧).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change γ (RatFunc.C a)=aeval z (Polynomial.C a)
      rw [hconst,aeval_C,IsScalarTower.algebraMap_apply k K K⟦X⟧,PowerSeries.algebraMap_eq]
    · change γ RatFunc.X=aeval z X
      rw [hz',aeval_X]
  have h : eval₂ γ w (P.map (algebraMap k[X] (RatFunc k)))=0 := by
    rw [eval₂_map,heval]; exact hP
  rw [hEq,eval₂_mul,eval₂_C] at h
  have hw : aeval w (minpoly (RatFunc k) B.gen)=0 :=
    (mul_eq_zero.mp h).resolve_left ((map_ne_zero γ).mpr hu)
  let β := B.lift w hw
  obtain ⟨φ,hφ⟩ := lift E β.toRingHom
  refine ⟨φ,?_,?_,?_⟩
  · rw [hφ]; exact (β.commutes RatFunc.X).trans hz'
  · rw [hφ]; exact B.lift_gen _ _
  · intro a
    rw [hφ]; exact (β.commutes (RatFunc.C a)).trans (hconst a)

/-- In the pencil through one fixed secant point, the other genuine
residue-generic abscissa cannot be constant throughout the formal arc.
The proof also covers vanishing tangent slopes at `z(0)`. -/
theorem pivot_moves {k : Type*} [Field k] [Algebra k K] {P : (k[X])[X]} (hP : P≠0)
    (z w : K⟦X⟧) (hz : Transcendental k (res z)) (hw : P.eval₂ (aeval z).toRingHom w=0)
    (m j b : K) (hne : res z≠b) (hline : w=PowerSeries.C m*z + PowerSeries.C j +
      (z-PowerSeries.C b)*PowerSeries.X) : z≠PowerSeries.C (res z) := by
  intro h
  have h1 : PowerSeries.coeff 1 w = res z-b := by
    rw [hline,h]
    simp
  have hnc : w≠PowerSeries.C (res w) := by
    intro hh
    have hn := congrArg (PowerSeries.coeff 1) hh
    simp only [PowerSeries.coeff_C,one_ne_zero,ite_false,h1] at hn
    exact hne (sub_eq_zero.mp hn)
  let φ : k[X]→+* K := (aeval (res z)).toRingHom
  have hinn : Function.Injective φ := transcendental_iff_injective.mp hz
  have hv : (aeval z : k[X] →ₐ[k] K⟦X⟧).toRingHom=(PowerSeries.C (R:=K)).comp φ := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval z (Polynomial.C a) = PowerSeries.C (aeval (res z) (Polynomial.C a))
      rw [aeval_C,aeval_C,IsScalarTower.algebraMap_apply k K K⟦X⟧,PowerSeries.algebraMap_eq]
    · change aeval z Polynomial.X=PowerSeries.C (aeval (res z) Polynomial.X)
      simpa using h
  have hs : aeval w (P.map φ)=0 := by
    change eval₂ PowerSeries.C w _=0
    rwa [eval₂_map,← hv]
  exact hP ((Polynomial.map_eq_zero_iff hinn).mp ((transcendental_iff.mp (series_transcendental _ hnc)) _ hs))

/-- Pencil fixing the point `(b,m*b+j)` on the special secant. -/
def pivot (m j b : K) (P : (K[X])[X]) : (K⟦X⟧)[X] :=
  P.eval₂ (mapRingHom PowerSeries.C) (C (PowerSeries.C m)*X+C (PowerSeries.C j)+
    (X-C (PowerSeries.C b))*C PowerSeries.X)

theorem pivot_eval (m j b : K) (P : (K[X])[X]) (z : K⟦X⟧) :
    (pivot m j b P).eval z = P.eval₂ (aeval z).toRingHom (PowerSeries.C m*z+PowerSeries.C j+
        (z-PowerSeries.C b)*PowerSeries.X) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [pivot,eval₂_add,eval_add] at *; rw [hP,hQ]
  | monomial n A => simp [pivot,eval_map,aeval_def,PowerSeries.algebraMap_eq]

private theorem rescale_C (r a : K) : PowerSeries.rescale r (PowerSeries.C a)=PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

/-- At any constant abscissa, a pivoting pencil has the ordinary vertical
Taylor series, rescaled by the signed distance to the pivot. -/
theorem pivot_at_const (m j b p : K) (P : (K[X])[X]) :
    (pivot m j b P).eval (PowerSeries.C p) = PowerSeries.rescale (p-b)
      (taylor (m*p+j) (P.map (evalRingHom p)) : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [pivot,eval₂_add,eval_add,Polynomial.map_add,map_add,coe_add] at *
    rw [hP,hQ]
  | monomial n A =>
    simp [pivot,taylor_apply,← C_mul_X_pow_eq_monomial,eval_map_apply, mul_comp, pow_comp,
      PowerSeries.rescale_X,rescale_C]
    ring_nf
    simp

/-- First variation in the deformation parameter, with no differentiability
of algebraic branches needed. -/
theorem pivot_first (m j b p : K) (P : (K[X])[X]) :
    PowerSeries.coeff 1 ((pivot m j b P).eval (PowerSeries.C p)) =
      (p-b) * (P.map (evalRingHom p)).derivative.eval (m*p+j) := by
  rw [pivot_at_const,PowerSeries.coeff_rescale,pow_one,coeff_coe,taylor_coeff_one]

/-- The pivot itself gives a constant section. -/
theorem pivot_section {m j b : K} {P : (K[X])[X]}
    (hb : (P.eval (C m*X+C j)).IsRoot b) : (pivot m j b P).IsRoot (PowerSeries.C b) := by
  rw [IsRoot.def,pivot_at_const,sub_self,PowerSeries.rescale_zero_apply,constantCoeff_coe,
    taylor_coeff_zero,eval_map] at ⊢
  suffices h : eval₂ (evalRingHom b) (m*b+j) P=0 by rw [h,map_zero]
  change evalRingHom b (P.eval₂ (RingHom.id _) _) = 0 at hb
  rw [hom_eval₂] at hb
  simpa using hb

theorem pivot_special (m j b : K) (P : (K[X])[X]) :
    (pivot m j b P).map res=P.eval (C m*X+C j) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [pivot,eval₂_add,Polynomial.map_add,eval_add] at *; rw [hP,hQ]
  | monomial n A => simp [pivot,eval₂_monomial,map_map]

/-- Algebraicity over the abscissa in a finite tower above a rational
function field. -/
theorem algebraic_over_abscissa {k E : Type*} [Field k] [Field E] [Algebra k E]
    [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] [Algebra.IsAlgebraic (RatFunc k) E]
    (y : E) : IsAlgebraic (↥(IntermediateField.adjoin k ({algebraMap (RatFunc k) E RatFunc.X} : Set E))) y := by
  let φ := IsScalarTower.toAlgHom k (RatFunc k) E
  have hr : φ.fieldRange=IntermediateField.adjoin k ({φ RatFunc.X} : Set E) := by
    rw [AlgHom.fieldRange_eq_map,←RatFunc.adjoin_X,IntermediateField.adjoin_map,Set.image_singleton]
  change IsAlgebraic (↥(IntermediateField.adjoin k ({φ RatFunc.X} : Set E))) y
  rw [←hr]
  have h := Algebra.IsAlgebraic.isAlgebraic (R:=RatFunc k) y
  let γ : RatFunc k →+* φ.fieldRange := (AlgEquiv.ofInjectiveField φ).toRingHom
  exact h.ringHom_of_comp_eq γ (RingHom.id E) γ.injective rfl

/-- The full generic product arc.  A given stationary-sheet embedding and a
residue-generic solution `(z,w)` on the *pivoting* secant give a generic
unramified realization of the entire product with any finite separable cover
of the moving site. Thus there is no exceptional denominator even if the
two sites' records have high degrees. -/
theorem cover_product {k A F E : Type*} [Field k] [Field A] [Field F] [Field E]
    [Algebra k A] [Algebra k K] [Algebra (RatFunc k) F] [Algebra F E] [Algebra k E]
    [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] [IsScalarTower (RatFunc k) F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsAlgClosed K]
    [IsDomain (A ⊗[k] E)] (σ : A →ₐ[k] K) (B : PowerBasis (RatFunc k) F)
    (P : (k[X])[X]) (hp : P≠0) (u : RatFunc k) (hu : u≠0)
    (hEq : P.map (algebraMap k[X] (RatFunc k))=Polynomial.C u*minpoly (RatFunc k) B.gen)
    (z w : K⟦X⟧) (hz : Transcendental k (res z)) (hP : P.eval₂ (aeval z).toRingHom w=0)
    (m j b : K) (hne : res z≠b) (hline : w=PowerSeries.C m*z + PowerSeries.C j +
      (z-PowerSeries.C b)*PowerSeries.X) :
    ∃ φ : E →ₐ[k] K⟦X⟧, φ (algebraMap (RatFunc k) E RatFunc.X)=z ∧
      φ (algebraMap F E B.gen)=w ∧ Function.Injective (Algebra.TensorProduct.lift
        ((IsScalarTower.toAlgHom k K K⟦X⟧).comp σ) φ (fun _ _ => Commute.all ..)) := by
  obtain ⟨φ,hx,hy,hc⟩ := plane_cover_arc (E:=E) B P u hu hEq z w hz hP
  have hφ (a : k) : φ (algebraMap k E a)=algebraMap k K⟦X⟧ a := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) E,IsScalarTower.algebraMap_apply (RatFunc k) F E]
    exact (hc a).trans (by rw [IsScalarTower.algebraMap_apply k K K⟦X⟧,PowerSeries.algebraMap_eq])
  let Φ : E →ₐ[k] K⟦X⟧ := { φ with commutes' := hφ }
  have hx' : Φ (algebraMap (RatFunc k) E RatFunc.X)=z := by
    rwa [IsScalarTower.algebraMap_apply (RatFunc k) F E]
  let : FiniteDimensional (RatFunc k) F := B.finite
  let : FiniteDimensional (RatFunc k) E := Module.Finite.trans F E
  refine ⟨Φ,hx',hy,constant_moving_injective σ Φ (algebraMap (RatFunc k) E RatFunc.X) ?_
    (algebraic_over_abscissa (k:=k))⟩
  rw [hx']
  exact pivot_moves hp z w hz hP m j b hne hline

end Erdos104.ArcLift
