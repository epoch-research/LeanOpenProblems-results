import Submission.PlaceReparam

/-! # Ramified analytic Euler specialization

In the straightened splitting-field chart, the normalized base Euler derivation
has ordinary representative `(t / e) * deriv(rep f)(t)`. In particular this
comparison is equality of germs, not an equality of leading terms. The proof
uses derivation uniqueness over a separating parameter with values in a general
commutative ring, since ordinary punctured germs do not form a field.
-/
noncomputable section
open Filter Polynomial TauCeti
open scoped Topology IntermediateField
namespace Erdos104.PlaceSplit
open PlaceShift

lemma zero_over_param {k K A : Type*} [Field k] [Field K] [CharZero k]
    [Algebra k K] [CommRing A] (j : K →+* A) (d : K → A) (z : K)
    [FiniteDimensional k⟮z⟯ K]
    (hC : ∀ c, d (algebraMap k K c) = 0) (hz : d z = 0)
    (hadd : ∀ x y, d (x+y)=d x + d y)
    (hmul : ∀ x y, d (x*y)=j x * d y + j y * d x) : ∀ x, d x=0 := by
  have h0 : d 0=0 := by simpa using hC 0
  have h1 : d 1=0 := by simpa using hC 1
  have halg (x : k⟮z⟯) : d (x:K) = 0 := by
    refine IntermediateField.adjoin_induction k (p:=fun a _ => d a = 0) ?_ hC ?_ ?_ ?_ x.prop
    · intro a ha; change a = z at ha; simpa [ha] using hz
    · intro a b _ _ ha hb; rw [hadd,ha,hb,add_zero]
    · intro a _ ha; by_cases h : a=0
      · simpa [h] using h0
      · apply ((isUnit_iff_ne_zero.mpr h).map j).mul_right_eq_zero.mp
        simpa only [mul_inv_cancel₀ h, h1, ha, mul_zero, add_zero] using (hmul a a⁻¹).symm
    · intro a b _ _ ha hb; rw [hmul,ha,hb,mul_zero,mul_zero,add_zero]
  intro x
  let p := minpoly k⟮z⟯ x
  have derivPoly (q : k⟮z⟯[X]) : d (aeval x q) = j (aeval x q.derivative) * d x := by
    induction q using Polynomial.recOnHorner with
    | M0 => simp [h0]
    | MC p a hz ha ih =>
      simp only [map_add,aeval_C,derivative_C,add_zero]
      rw [hadd,ih,show d ((algebraMap k⟮z⟯ K) a) = 0 from halg a,add_zero]
    | MX p hn ih =>
      simp only [map_mul,aeval_X,derivative_mul,derivative_X,mul_one,map_add]
      rw [hmul,ih]; ring
  have hsep : IsSeparable k⟮z⟯ x := Algebra.IsSeparable.isSeparable _ _
  have hnon := hsep.aeval_derivative_ne_zero (minpoly.aeval k⟮z⟯ x)
  apply ((isUnit_iff_ne_zero.mpr hnon).map j).mul_right_eq_zero.mp
  simpa only [p,minpoly.aeval,h0] using (derivPoly p).symm

variable {F : Type*} [Field F] [Algebra ℂ F] {w : Place ℂ F} (m : Model w)

def Model.dRep (x : F) : Germ₀ := Germ.ofFun (deriv (m.rep x))

lemma Model.dRep_add (x y : F) : m.dRep (x+y) = m.dRep x + m.dRep y := by
  have h : m.rep (x+y) =ᶠ[𝓝[≠] 0] m.rep x + m.rep y := Germ.coe_eq.mp <|
    (m.rel _).symm.trans (by rw [map_add,m.rel,m.rel]; rfl)
  apply Germ.coe_eq.mpr
  filter_upwards [h.nhdsNE_deriv,(m.mero x).eventually_analyticAt,(m.mero y).eventually_analyticAt] with t ht hx hy
  exact ht.trans (deriv_add hx.differentiableAt hy.differentiableAt)

lemma Model.dRep_mul (x y : F) : m.dRep (x*y) = m.hom x * m.dRep y + m.hom y * m.dRep x := by
  have h : m.rep (x*y) =ᶠ[𝓝[≠] 0] m.rep x * m.rep y := Germ.coe_eq.mp <|
    (m.rel _).symm.trans (by rw [map_mul,m.rel,m.rel]; rfl)
  rw [m.rel,m.rel]; apply Germ.coe_eq.mpr
  filter_upwards [h.nhdsNE_deriv,(m.mero x).eventually_analyticAt,(m.mero y).eventually_analyticAt] with t ht hx hy
  rw [ht,deriv_mul hx.differentiableAt hy.differentiableAt]; ring

lemma Model.dRep_const (a : ℂ) : m.dRep (algebraMap ℂ F a) = 0 := by
  have h : m.rep (algebraMap ℂ F a) =ᶠ[𝓝[≠] 0] fun _ => a := Germ.coe_eq.mp ((m.rel _).symm.trans (m.fixed a))
  apply Germ.coe_eq.mpr; filter_upwards [h.nhdsNE_deriv] with t ht
  simpa only [deriv_const] using ht

/-- In a model where the old parameter is `t^e`, any Euler-normalized derivation over
constants is transported to exactly `e⁻¹ t d/dt` on the old field. -/
theorem Model.euler {K : Type*} [Field K] [Algebra ℂ K] [Algebra K F] [IsScalarTower ℂ K F]
    (π : K) [FiniteDimensional ℂ⟮π⟯ K] (D : Derivation ℂ K K) (hd : D π = π)
    (e : ℕ) (he : 0 < e) (hp : m.rep (algebraMap K F π) =ᶠ[𝓝[≠] 0] (fun t => t^e))
    (x : K) : m.rep (algebraMap K F (D x)) =ᶠ[𝓝[≠] 0]
      (fun t => (t / e) * deriv (m.rep (algebraMap K F x)) t) := by
  let i := algebraMap K F
  let j := m.hom.comp i
  let a : Germ₀ := Germ.ofFun (fun t : ℂ => t / e)
  let d := fun y : K => a*m.dRep (i y) - j (D y)
  have hC (c : ℂ) : d (algebraMap ℂ K c) = 0 := by
    simp only [d, i, ←IsScalarTower.algebraMap_apply, m.dRep_const, D.map_algebraMap, map_zero]; ring
  have hz : d π = 0 := by
    change a * m.dRep (i π) - m.hom (i (D π)) = 0
    rw [hd,sub_eq_zero,m.rel]; apply Germ.coe_eq.mpr
    filter_upwards [hp,hp.nhdsNE_deriv] with t ht ht'
    change t/e * deriv (m.rep (algebraMap K F π)) t = m.rep (algebraMap K F π) t
    rw [ht,ht',(hasDerivAt_pow e t).deriv]
    have he0 : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    cases e with
    | zero => omega
    | succ e => simp only [Nat.add_one_sub_one, pow_succ]; field_simp
  have ha (x y : K) : d (x+y) = d x + d y := by
    simp only [d,map_add,m.dRep_add]; ring
  have hm (x y : K) : d (x*y) = j x * d y + j y * d x := by
    simp only [d,map_mul,m.dRep_mul,D.leibniz,smul_eq_mul,map_add,j,RingHom.comp_apply]; ring
  have h' := zero_over_param (k:=ℂ) j d π hC hz ha hm x
  change a * m.dRep (i x) - m.hom (i (D x)) = 0 at h'
  rw [sub_eq_zero,m.rel] at h'
  exact Germ.coe_eq.mp h'.symm

end Erdos104.PlaceSplit
