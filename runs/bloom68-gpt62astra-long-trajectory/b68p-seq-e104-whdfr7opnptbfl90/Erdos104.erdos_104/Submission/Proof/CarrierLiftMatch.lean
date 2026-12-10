import Submission.Proof.CarrierLiftTransport
import Submission.Proof.CarrierLiftResidual
import Submission.Proof.CarrierLiftFields

/-! # Reading an arbitrary secant in the tangent chart

The marked points may be on different algebraic covers of their abscissae. We
prescribe the two ordinate sheets successively, the second over the first
unary field. No map on a tensor product and no specialization of a mixed
rational function at its pole are required. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
open scoped PowerSeries LaurentSeries
variable {k A L : Type*} [Field k] [Field A] [Field L] [Algebra k A] [Algebra k L]
universe v
variable {K E : Type v} [Field K] [Field E] [Algebra k K] [Algebra k E]

/-- Naturality of the relative pure closure, including non-surjective embeddings. -/
theorem map_unary (j : L →ₐ[k] E) {x a : L} (h : a ∈ acl k {x}) : j a ∈ acl k {j x} := by
  let B := k⟮x⟯; let D := k⟮j x⟯
  have le : B ≤ D.comap j := map_le_iff_le_comap.mp (le_of_eq (by rw [adjoin_map,Set.image_singleton]))
  let f : B →ₐ[k] D := (j.comp B.val).codRestrict D.toSubalgebra (fun a ↦ le a.2)
  exact mem_acl.mpr ((mem_acl.mp h).ringHom_of_comp_eq f.toRingHom j.toRingHom f.injective (RingHom.ext fun _ ↦ rfl))

variable [Algebra A L] [IsScalarTower k A L]

/-- `F` and `G` are unary component equations. Irreducibility is needed over
`k(X)` for the first and over `A(Y)` for the second, as given for absolutely
irreducible plane models by `irreducible_vertical`. -/
theorem match_pair [IsAlgClosed E] (F G : Bivar k) {x a : A} {y b : L}
    (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ A] (hy : Transcendental A y)
    [Algebra.IsAlgebraic A⟮y⟯ L] (f : Irreducible (vertical F (AdjoinSimple.gen k x)))
    (g : Irreducible (vertical G (AdjoinSimple.gen A y))) (fa : val₂ F x a = 0) (gb : val₂ G y b = 0)
    {u s v t : E} (hu : Transcendental k u) (hv : Transcendental (acl k {u}) v)
    (us : val₂ F u s = 0) (vt : val₂ G v t = 0) : ∃ j : L →ₐ[k] E,
      j (algebraMap A L x) = u ∧ j (algebraMap A L a) = s ∧ j y = v ∧ j b = t := by
  obtain ⟨i,ix,ia⟩ := embed_pin F hx f fa hu us
  let D := acl k {u}
  have land (z : A) : i z ∈ D := by
    change i z ∈ acl k {u}; rw [← ix]; exact map_unary i (mem_acl.mpr (Algebra.IsAlgebraic.isAlgebraic (R := k⟮x⟯) z))
  let l := i.codRestrict D.toSubalgebra land
  let : Algebra A E := i.toRingHom.toAlgebra
  have : IsScalarTower k A E := .of_algebraMap_eq fun z ↦ (i.commutes z).symm
  have hv' : Transcendental A v := fun h ↦ hv (h.ringHom_of_comp_eq l.toRingHom (RingHom.id E) l.injective (RingHom.ext fun _ ↦ rfl))
  obtain ⟨j,jy,jb⟩ := embed_pin G hy g gb hv' vt
  exact ⟨j.restrictScalars k,(j.commutes x).trans ix,(j.commutes a).trans ia,jy,jb⟩

omit [Algebra k A] [Algebra A L] [IsScalarTower k A L] in
/-- Two unary abscissae on a line of rank two are independent, as soon as
both ordinates are algebraic over their abscissae. -/
theorem independent_on_line [CharZero E] {x a y b m n : E} (dx : x ≠ y) (ax : a ∈ acl k {x}) (by' : b ∈ acl k {y})
    (ap : a = m*x+n) (bp : b = m*y+n) (hm : Transcendental k m) (hn : Transcendental k⟮m⟯ n) :
    Transcendental (acl k {x}) y := by
  intro h; let D := acl k {x}
  change IsAlgebraic (algebraicClosure k⟮x⟯ E) y at h
  have hy : y ∈ D := mem_acl.mpr (isIntegral_trans y h.isIntegral).isAlgebraic
  have xD : x ∈ D := subset_acl {x} (by simp)
  have hle : acl k {y} ≤ D := acl_le (Set.singleton_subset_iff.mpr hy)
  have sm : m = (a-b)/(x-y) := (eq_div_iff (sub_ne_zero.mpr dx)).mpr (by rw [ap,bp]; ring)
  have im : m ∈ D := sm ▸ D.div_mem (D.sub_mem ax (hle by')) (D.sub_mem xD hy)
  have inn : n ∈ D := (show n = a-m*x by rw [ap]; ring) ▸ D.sub_mem ax (D.mul_mem im xD)
  exact hn (mem_acl.mp ((pure_eq_of_mem hm im).symm ▸ inn))

def seriesAt (i : K⸨X⸩ →ₐ[k] E) : K⟦X⟧ →ₐ[k] E := i.comp ⟨HahnSeries.ofPowerSeries ℤ K,fun _ ↦ rfl⟩

omit [Algebra k A] [Algebra A L] [IsScalarTower k A L] in
/-- No residual root on the actual supremum of the two pure closures.
Only the two *marked abscissae* and the quartic equation are read by the map;
no compatibility on higher covers or on the residual sheet is an assumption. -/
theorem MixedSection.excludes [CharZero K] [IsAlgClosed K] {P : K⟦X⟧[X]} (S : MixedSection P)
    (i : K⸨X⸩ →ₐ[k] E) (j : L →ₐ[k] E) {x y w : L} (ux : j x = seriesAt i S.U) (vy : j y = seriesAt i S.V)
    (hu : Parameter k (res S.U)) (hv : Parameter k (res S.V)) (wx : w ≠ x) (wy : w ≠ y)
    (root : (P.map (seriesAt i).toRingHom).eval (j w) = 0) : w ∉ acl k {x} ⊔ acl k {y} := by
  have le (a : L) (s : K⟦X⟧) (ea : j a = seriesAt i s) (hs : Parameter k (res s)) : acl k {a} ≤ i.fieldRange.comap j := by
    intro t ht; apply pure_lands i s hs
    exact ea ▸ map_unary j ht
  intro h; obtain ⟨z,ez⟩ := (sup_le (le x _ ux hu) (le y _ vy hv)) h
  have nu : z ≠ (S.U : K⸨X⸩) := fun e ↦ wx (j.injective (ez.symm.trans ((congrArg i e).trans ux.symm)))
  have nv : z ≠ (S.V : K⸨X⸩) := fun e ↦ wy (j.injective (ez.symm.trans ((congrArg i e).trans vy.symm)))
  let l := HahnSeries.ofPowerSeries ℤ K
  have rr : (P.map l).eval z = 0 := by
    apply i.injective; rw [map_zero,← Polynomial.eval_map_apply (f := i.toRingHom),Polynomial.map_map,ez]; exact root
  rw [S.factorization] at rr
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add,
    eval_mul,eval_sub,eval_X,eval_C,eval_add,eval_pow] at rr
  have hq := (mul_eq_zero.mp rr).resolve_left (mul_ne_zero (sub_ne_zero.mpr nu) (sub_ne_zero.mpr nv))
  apply simple_nonsquare S.zero S.simple
  refine ⟨2*z+l S.B,?_⟩
  change l _ = _; simp only [map_sub,map_mul,map_pow,map_ofNat]; linear_combination -4*hq
end
end Audit104.CarrierLift
