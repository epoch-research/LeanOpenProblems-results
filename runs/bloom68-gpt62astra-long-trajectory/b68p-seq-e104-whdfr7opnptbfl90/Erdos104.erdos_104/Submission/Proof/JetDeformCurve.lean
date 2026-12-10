import Submission.Proof.JetDeformBranch
import Submission.Proof.LayerWallResidue
import Mathlib.FieldTheory.AlgebraicClosure

/-! # A finite curve cover with the specified old residue

The auxiliary clock here does *not* prescribe any physical velocity. It
only moves the Noether parameters from the old values into generic position.
The place may be ramified over this clock.
-/
namespace Audit104.JetDeform
noncomputable section
open Polynomial IntermediateField Module
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall

section Cover
variable {B R A Ω : Type*} [Field B] [Field Ω] [Algebra B Ω] [Algebra.IsAlgebraic B Ω]
  [CommRing R] [CommRing A] [Algebra R A] [Algebra R Ω] [Module.Finite R A]

/-- One finite extension contains the images of *all* sheets. -/
theorem common_cover (u : R →+* B) (hu : ∀ r, algebraMap R Ω r = algebraMap B Ω (u r)) :
    ∃ L : IntermediateField B Ω, FiniteDimensional B L ∧ ∀ (e : A →ₐ[R] Ω) a, e a ∈ L := by
  classical
  obtain ⟨t,ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A).FG)
  let vals (p : (A →ₐ[R] Ω) × t) : Ω := p.1 p.2
  let L := adjoin B (Set.range vals)
  refine ⟨L, finiteDimensional_adjoin (fun a _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := B) a).isIntegral), ?_⟩
  intro e a
  have ha : a ∈ Submodule.span R (t : Set A) := by rw [ht]; trivial
  induction ha using Submodule.span_induction with
  | mem b hb => exact subset_adjoin B _ ⟨(e,⟨b,hb⟩),rfl⟩
  | zero => rw [map_zero]; exact L.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
  | smul r b _ hb => rw [Algebra.smul_def,map_mul,e.commutes,hu]; exact L.mul_mem (L.algebraMap_mem _) hb
end Cover

section Clock
variable {K L : Type*} [Field K] [Field L] [IsAlgClosed K] [CharZero K]
  [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [FunctionField K L]

theorem exists_zero_place : ∃ P : Place K L, Reads P (clock K L) 0 := by
  let t := clock K L
  have ht := clock_transcendental K L
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  obtain ⟨s,hs,hsum⟩ := Height.zeroFiber ht
  have hn : s.Nonempty := by
    by_contra! h
    have h0 : s = ∅ := h
    have hpos := Module.finrank_pos (R := K⟮t⟯) (M := L)
    simp [h0] at hsum
    exact hpos.ne' (by exact_mod_cast hsum.symm)
  obtain ⟨P,hP⟩ := hn
  have ht₀ : clock K L ≠ 0 := fun hz ↦ ht (hz ▸ isAlgebraic_zero)
  exact ⟨P,by simpa [Reads] using (P.valuation_lt_one_iff_ord_pos ht₀).mpr ((hs P).mp hP)⟩

/-- The actual polynomial chart inside the integers of a reading. -/
def integerPolynomial (P : Place K L) (ht : Reads P (clock K L) 0) : K[X] →+* P.integers :=
  eval₂RingHom ((algebraMap K L).codRestrict P.integers P.algebraMap_mem_integers)
    (⟨clock K L, integral_of_reads P ht⟩ : P.integers)

omit [IsAlgClosed K] [CharZero K] [IsScalarTower K (RatFunc K) L] [FunctionField K L] in
theorem integerPolynomial_coe (P : Place K L) (ht : Reads P (clock K L) 0) (p : K[X]) :
    (integerPolynomial P ht p : L) = aeval (clock K L) p := by
  change (SubringClass.subtype P.integers) (p.eval₂ _ _) = _
  rw [hom_eval₂]; rfl

omit [CharZero K] in
theorem integerPolynomial_read (P : Place K L) (ht : Reads P (clock K L) 0) (p : K[X]) :
    read P (integerPolynomial P ht p) = p.eval 0 := by
  change (read P) (p.eval₂ _ _) = _
  rw [hom_eval₂, (read_eq_iff P _ 0).mpr ht]
  have he : (read P).comp ((algebraMap K L).codRestrict P.integers P.algebraMap_mem_integers) = RingHom.id K := by
    ext c; apply (read_eq_iff P _ c).mpr; simp [Reads]
  rw [he]; rfl
end Clock

section Lift
variable {k K R A : Type*} [Field k] [Infinite k] [Field K] [CharZero K] [IsAlgClosed K]
  [Algebra k K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra k R]
  [CommRing A] [IsDomain A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [IsTorsionFree R A] [Module.Finite R A]

/-- Lift an integral Noether chart along an injective polynomial arc in the
parameter space. The old map is prescribed on the *whole* component algebra,
not only on the base parameters. -/
theorem lift_chart (s : A →ₐ[k] K) (g : R →ₐ[k] K[X]) (hg : Function.Injective g)
    (h0 : ∀ r, (g r).eval 0 = s (algebraMap R A r)) :
    ∃ L : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)), ∃ _ : FunctionField K L,
    ∃ (P : Place K L) (e : A →ₐ[k] L), Function.Injective e ∧ ∀ a, Reads P (e a) (s a) := by
  let Ω := AlgebraicClosure (RatFunc K)
  let u := (algebraMap K[X] (RatFunc K)).comp g.toRingHom
  let v := (algebraMap (RatFunc K) Ω).comp u
  let : Algebra R Ω := v.toAlgebra
  have iv : Function.Injective v := (algebraMap (RatFunc K) Ω).injective.comp
    ((IsFractionRing.injective K[X] (RatFunc K)).comp hg)
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr iv
  have : Algebra.IsIntegral R A := .of_finite ..
  obtain ⟨L,hfin,hcover⟩ := common_cover (A := A) (Ω := Ω) u (fun _ ↦ rfl)
  have hc : ∀ c : k, u (algebraMap k R c) = algebraMap K (RatFunc K) (algebraMap k K c) := by
    intro c; change algebraMap K[X] (RatFunc K) (g (algebraMap k R c)) = _
    rw [g.commutes]; rfl
  obtain ⟨P,hP⟩ := exists_zero_place (K := K) (L := L)
  let i := (integerPolynomial P hP).comp g.toRingHom
  let inc := L.val.toRingHom.comp (SubringClass.subtype P.integers)
  have inc_inj : Function.Injective inc := L.val.injective.comp Subtype.val_injective
  have polynomial_chart (p : K[X]) : aeval (clock K L) p = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p) := by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact IsScalarTower.algebraMap_apply K (RatFunc K) L c
    | add _ _ hp hq => simp only [map_add,hp,hq]
    | monomial n c h => rw [pow_succ,← mul_assoc,map_mul (aeval _),map_mul (algebraMap K[X] _),map_mul (algebraMap (RatFunc K) _),h,aeval_X]; rfl
  have hi : inc.comp i = algebraMap R Ω := by
    ext r; change L.val (integerPolynomial P hP (g r) : L) = v r
    rw [integerPolynomial_coe,polynomial_chart,L.val.commutes]; rfl
  let l (e : A →ₐ[R] Ω) := e.toRingHom.codRestrict L (hcover e)
  let : Algebra R L := ((SubringClass.subtype P.integers).comp i).toAlgebra
  have comm (e : A →ₐ[R] Ω) (r : R) : l e (algebraMap R A r) = algebraMap R L r := by
    apply L.val.injective
    exact (e.commutes r).trans (DFunLike.congr_fun hi r).symm
  let el (e : A →ₐ[R] Ω) : A →ₐ[R] L := ⟨l e, comm e⟩
  have intg (e : A →ₐ[R] Ω) (a : A) : el e a ∈ P.integers :=
    P.mem_integers_of_isIntegral (fun r : R ↦ (i r).2) ((Algebra.IsIntegral.isIntegral a).map (el e))
  let lift (e : A →ₐ[R] Ω) := (el e).toRingHom.codRestrict P.integers (intg e)
  have hs : s.toRingHom.comp (algebraMap R A) = (read P).comp i := RingHom.ext fun r ↦
    (h0 r).symm.trans (integerPolynomial_read P hP (g r)).symm
  have hr (e : A →ₐ[R] Ω) (r : R) : lift e (algebraMap R A r) = i r := Subtype.ext (comm e r)
  let red (e : A →ₐ[R] Ω) : A →ₐ[k] K := { (read P).comp (lift e) with
    commutes' c := by
      change read P (lift e (algebraMap k A c)) = _
      rw [IsScalarTower.algebraMap_apply k R A, hr]
      exact (DFunLike.congr_fun hs (algebraMap k R c)).symm.trans
        ((congrArg s (IsScalarTower.algebraMap_apply k R A c).symm).trans (s.commutes c)) }
  obtain ⟨e,he⟩ := joint_match s.toLinearMap (fun e ↦ (red e).toLinearMap)
    (match_scalar i inc inc_inj hi (read P) s.toRingHom hs lift (fun _ _ ↦ rfl))
  let f : A →ₐ[k] L := { l e with
    commutes' c := by
      apply L.val.injective; change e (algebraMap k A c) = _
      rw [IsScalarTower.algebraMap_apply k R A,e.commutes]
      change algebraMap (RatFunc K) Ω (u _) = _
      rw [hc]; rfl }
  exact ⟨L,hfin,P,f,fun _ _ h ↦ sheet_injective e (congrArg L.val h),
    fun a ↦ (read_eq_iff P (lift e a) _).mp (LinearMap.congr_fun he a)⟩
end Lift
end
end Audit104.JetDeform
