import FormalConjecturesUtil
import Submission.Tangent18

/-! Uniform exceptional loci for specialization of algebraic point witnesses. -/

noncomputable section

namespace Erdos101.Specialize18

open PrimeSpectrum MvPolynomial

variable {k L R A : Type*} [Field k] [Field L] [CommRing R] [CommRing A]

def specPt (h : R →+* L) : PrimeSpectrum R := ⟨RingHom.ker h, RingHom.ker_isPrime h⟩

lemma specPt_basic (s : BasicConstructibleSetData R) (f : R →+* L) :
    specPt f ∈ s.toSet ↔ (∀ i, f (s.g i)=0) ∧ f s.f ≠ 0 := by
  simp [BasicConstructibleSetData.toSet,mem_zeroLocus,specPt,Set.range_subset_iff]

lemma specPt_comap (f : A →+* L) (ι : R →+* A) :
    comap ι (specPt f) = specPt (f.comp ι) := rfl

lemma max_avoid [IsJacobsonRing A] (Q : PrimeSpectrum A) (f : A) (hf : f ∉ Q.asIdeal) :
    ∃ M : Ideal A, M.IsMaximal ∧ Q.asIdeal ≤ M ∧ f ∉ M := by
  by_contra! h
  apply hf
  rw [← Q.isPrime.radical, Ideal.radical_eq_jacobson,Ideal.jacobson,Submodule.mem_sInf]
  exact fun J hJ ↦ h _ hJ.2 hJ.1

/-- A prime-valued lift of a closed `k`-point landing in a constructible set admits an
actual `k`-valued lift in the very same set. -/
theorem lift_char [IsAlgClosed k] [Algebra k R] [Algebra k A] [Algebra.FiniteType k A]
    (f : R →ₐ[k] A) (s : ConstructibleSetData A) (z : R →ₐ[k] k)
    (hin : specPt z.toRingHom ∈ comap f.toRingHom '' s.toSet) :
    ∃ v : A →ₐ[k] k, v.comp f = z ∧ specPt v.toRingHom ∈ s.toSet := by
  classical
  obtain ⟨Q,hQ,hz⟩ := hin
  obtain ⟨C,hCs,hC⟩ := Set.mem_iUnion₂.mp hQ
  obtain ⟨hg,hf⟩ := hC
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨M,hM,hQM,hfM⟩ := max_avoid Q C.f (by simpa [mem_zeroLocus] using hf)
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  let j : (A ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  let v := j.comp (Ideal.Quotient.mkₐ k M)
  have hv (a : A) : v a = 0 ↔ a ∈ M := by
    change j (Ideal.Quotient.mk M a) = 0 ↔ _
    rw [map_eq_zero_iff j j.injective, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨v,?_,Set.mem_iUnion₂.mpr ⟨C,hCs,(specPt_basic C v.toRingHom).mpr ?_⟩⟩
  · ext r
    let d := r - algebraMap k R (z r)
    have hd : d ∈ (specPt z.toRingHom).asIdeal := by change z d = 0; simp [d]
    rw [← hz] at hd
    have := (hv _).mpr (hQM hd)
    change v (f (r - _)) = 0 at this
    simpa [map_sub,sub_eq_zero] using this
  · exact ⟨fun i ↦ (hv _).mpr (hQM (hg ⟨i,rfl⟩)),fun h ↦ hfM ((hv _).mp h)⟩


/-- If a generic point lifts through a finite-presentation morphism obeying fixed
constructible incidence constraints, every specialization avoiding one polynomial also
lifts. The exceptional polynomial comes from a *single fixed finite list*, even for
varying parameters (include the parameters in the base ring). -/
theorem uniform_generic_open [IsAlgClosed k] [Algebra k R] [Algebra k A] [Algebra k L]
    [Algebra.FiniteType k A] (f : R →ₐ[k] A) (hfp : f.toRingHom.FinitePresentation)
    (s : ConstructibleSetData A) :
    ∃ tests : Finset R, ∀ ν : R →ₐ[k] L,
      specPt ν.toRingHom ∈ comap f.toRingHom '' s.toSet →
      ∃ h ∈ tests, ν h ≠ 0 ∧ ∀ χ : R →ₐ[k] k, RingHom.ker ν ≤ RingHom.ker χ → χ h≠0 →
        ∃ v : A →ₐ[k] k, v.comp f = χ ∧ specPt v.toRingHom ∈ s.toSet := by
  classical
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr <|
    isConstructible_comap_image hfp s.isConstructible_toSet
  refine ⟨T.image BasicConstructibleSetData.f,fun ν hν ↦ ?_⟩
  rw [← hT] at hν
  obtain ⟨c,hct,hc⟩ := Set.mem_iUnion₂.mp hν
  obtain ⟨hgc,hfc⟩ := (specPt_basic c ν.toRingHom).mp hc
  refine ⟨c.f,Finset.mem_image.mpr ⟨c,hct,rfl⟩,hfc,fun χ hχ hn ↦ lift_char f s χ ?_⟩
  rw [← hT]
  exact Set.mem_iUnion₂.mpr ⟨c,hct,(specPt_basic _ _).mpr ⟨fun i ↦ hχ (hgc i),hn⟩⟩

section Curves

open Erdos101.Tangent18 Polynomial
variable [Algebra k L]

/-- Evaluation on a bivariate plane curve, as a `k`-algebra character. -/
def atXY (x y : L) : Bi k →ₐ[k] L :=
  { (eval₂RingHom (Polynomial.aeval x).toRingHom y) with
    commutes' := fun t ↦ by simp [Bi, Polynomial.algebraMap_apply] }

lemma atXY_apply (x y : L) (g : Bi k) : atXY x y g = point g x y := by
  simp [atXY,point,fiber,Polynomial.eval_map]

lemma ker_specializes {f : Bi k} (hm : f.Monic) (hi : Irreducible (genericFiber f))
    {r v : L} (hr : Transcendental k r) (hG : point f r v=0)
    {x y : k} (hh : point f x y=0) :
    RingHom.ker (atXY (k := k) r v) ≤ RingHom.ker (atXY (k := k) x y) := by
  intro g h
  change atXY r v g = 0 at h
  change atXY x y g = 0
  suffices hd : f ∣ g by
    obtain ⟨t,rfl⟩ := hd
    rw [map_mul,atXY_apply,hh,zero_mul]
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  by_contra hz
  let s := g %ₘ f
  have hc : IsCoprime (genericFiber f) (genericFiber s) := by
    apply hi.coprime_iff_not_dvd.mpr
    apply not_dvd_of_natDegree_lt
    · exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective k[X] (FractionRing k[X]))).mpr hz
    · simpa [genericFiber, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (FractionRing k[X]))] using
        (natDegree_lt_natDegree hz (degree_modByMonic_lt g hm))
  apply common_tangent_is_curve_point hc hr hG
  rw [← atXY_apply]
  simp [s,modByMonic_eq_sub_mul_div,h,atXY_apply (g := f),hG]

/-- The bidegrees are at most `n` (zero polynomials allowed). -/
def Bdd (p : Bi k) (n : ℕ) : Prop := ∀ i j, n < i ∨ n < j → (p.coeff i).coeff j = 0

lemma bdd_mono {p : Bi k} {n m : ℕ} (h : Bdd p n) (h' : n ≤ m) : Bdd p m :=
  fun i j hij ↦ h i j (hij.imp (h'.trans_lt ·) (h'.trans_lt ·))

lemma bdd_exists (p : Bi k) : ∃ n, Bdd p n := by
  let n := (Finset.range (p.natDegree+1)).sup (fun i ↦ (p.coeff i).natDegree)
  refine ⟨max p.natDegree n,fun i j hij ↦ ?_⟩
  by_cases hi : p.natDegree < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi,Polynomial.coeff_zero]
  have hn : (p.coeff i).natDegree ≤ n := Finset.le_sup (f := fun i ↦ (p.coeff i).natDegree)
    (Finset.mem_range.mpr (by omega))
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma bdd_small {p : Bi k} {n : ℕ} (h : Bdd p n) :
    p.natDegree ≤ n ∧ ∀ i, (p.coeff i).natDegree ≤ n := by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    exact Polynomial.ext fun j ↦ (h m j (.inl hm)).trans (Polynomial.coeff_zero _).symm
  · intro i; exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj ↦ h i j (.inr hj))

variable {P W : Type*}

def par (τ : P → k) : MvPolynomial P (Bi k) →ₐ[k] Bi k :=
  (MvPolynomial.aeval (algebraMap k _ ∘ τ)).restrictScalars k

lemma par_bdd (g : MvPolynomial P (Bi k)) : ∃ d, ∀ τ, Bdd (par τ g) d := by
  induction g using MvPolynomial.induction_on with
  | C a => obtain ⟨d,h⟩ := bdd_exists a; exact ⟨d,fun τ ↦ by simpa [par] using h⟩
  | add g h hg hh =>
    obtain ⟨n,hn⟩ := hg; obtain ⟨m,hm⟩ := hh
    refine ⟨max n m, fun τ i j h' ↦ ?_⟩
    simp [bdd_mono (hn τ) (le_max_left n m) i j h', bdd_mono (hm τ) (le_max_right n m) i j h']
  | mul_X g p ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨d,fun τ i j h' ↦ ?_⟩
    have hh := h τ i j h'
    simp [par, Polynomial.algebraMap_apply,Function.comp_apply] at hh ⊢
    exact Or.inl hh

variable (P W) [Finite P] [Finite W]

abbrev fullRing (k : Type*) [Field k] (P W : Type*) := MvPolynomial W (MvPolynomial P (Bi k))

local instance parCommRing : CommRing (MvPolynomial P (Bi k)) := inferInstance
local instance fullCommRing : CommRing (fullRing k P W) :=
  @AddMonoidAlgebra.commRing _ (W →₀ ℕ) (parCommRing P (k := k)) inferInstance

/-- Let the ground coordinates represent a center `(x,y)`, let `P` index boundedly
many constant parameters, and let `W` index finitely many auxiliary witnesses. For
a fixed constructible polynomial system in these variables, if there is a witness
over a generic point of a monic, generically irreducible curve, then *all* its
`k`-points have a witness except on a single transverse plane-curve cut. The degree
of the cut is bounded uniformly in the parameters and the curve. -/
theorem specialize_curve [IsAlgClosed k] (S : ConstructibleSetData (fullRing k P W)) :
    ∃ B : ℕ, ∀ (τ : P → k) (f : Bi k), f.Monic → Irreducible (genericFiber f) →
      ∀ (r v : L), Transcendental k r → point f r v=0 →
      (∃ z : fullRing k P W →ₐ[k] L, (∀ t : MvPolynomial P (Bi k),
        z (MvPolynomial.C t) = atXY r v (par τ t)) ∧ specPt (R := fullRing k P W) z.toRingHom ∈ S.toSet) →
      ∃ h : Bi k, h.natDegree ≤ B ∧ (∀ j, (h.coeff j).natDegree ≤ B) ∧ point h r v ≠ 0 ∧
        ∀ x y : k, point f x y=0 → point h x y ≠ 0 →
          ∃ z : fullRing k P W →ₐ[k] k, (∀ t : MvPolynomial P (Bi k),
            z (MvPolynomial.C t) = atXY x y (par τ t)) ∧ specPt (R := fullRing k P W) z.toRingHom ∈ S.toSet := by
  classical
  let R₀ := MvPolynomial P (Bi k)
  let T := fullRing k P W
  have : Algebra.FiniteType k (Bi k) := (inferInstance : Algebra.FiniteType k k[X]).trans inferInstance
  have : Algebra.FiniteType k R₀ := (inferInstance : Algebra.FiniteType k (Bi k)).trans inferInstance
  have : Algebra.FiniteType k T := (inferInstance : Algebra.FiniteType k R₀).trans inferInstance
  let ι := IsScalarTower.toAlgHom k R₀ T
  have hfp : ι.toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
  obtain ⟨tests,htests⟩ := uniform_generic_open (L := L) ι hfp S
  choose d hd using fun t : R₀ ↦ par_bdd t
  refine ⟨tests.sup d,fun τ f hm hi r v hr hf ⟨z,hz,hmem⟩ ↦ ?_⟩
  let c := (atXY r v).comp (par τ)
  have hc : z.comp ι = c := AlgHom.ext hz
  obtain ⟨p,hp,hn,h⟩ := htests c ⟨_,hmem,(specPt_comap _ _).trans (congrArg
    (fun f : R₀ →ₐ[k] L ↦ specPt f.toRingHom) hc)⟩
  obtain ⟨h₁,h₂⟩ := bdd_small (bdd_mono (hd p τ) (Finset.le_sup hp))
  refine ⟨par τ p,h₁,h₂,?_,fun x y hxy hnon ↦ ?_⟩
  · simpa [c,atXY_apply] using hn
  obtain ⟨v',hv',hmem'⟩ := h ((atXY x y).comp (par τ))
    (fun x' hx' ↦ ker_specializes hm hi hr hf hxy hx') (by simpa [atXY_apply] using hnon)
  exact ⟨v',fun x' ↦ DFunLike.congr_fun hv' x',hmem'⟩

end Curves

end Erdos101.Specialize18
