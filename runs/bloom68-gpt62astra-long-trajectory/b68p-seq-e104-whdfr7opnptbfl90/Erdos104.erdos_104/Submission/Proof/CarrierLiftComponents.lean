import Submission.Proof.CarrierLiftQuartic
import Submission.Proof.CarrierLiftDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # The one-quartic and two-conic presentations

Positive vertical degree at least two is an ordinary choice of axes. We use
the generic point of the third input as the point of tangency. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
open scoped PowerSeries LaurentSeries
variable {k : Type*} [Field k]

/-- A nonlinear absolutely irreducible component only needs to be tested at
the constant fields actually used. No absolute factorization algorithm. -/
structure Model (F : Bivar k) : Prop where
  irreducible : Irreducible (vertical F (X : k[X]))
  nonlinear : 2 ≤ (vertical F (X : k[X])).natDegree

variable {K A L : Type*} [Field K] [Field A] [Field L] [Algebra k K] [Algebra k A] [Algebra k L]

theorem Model.rational {F : Bivar k} (h : Model F) : Irreducible (vertical F (RatFunc.X : RatFunc k)) := by
  let j := IsScalarTower.toAlgHom k k[X] (RatFunc k)
  have ir := ((h.irreducible.isPrimitive (by have := h.nonlinear; omega)).irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp h.irreducible
  change Irreducible ((vertical F (X : k[X])).map j.toRingHom) at ir
  rw [vertical_map] at ir; exact ir

theorem Model.fibers {F : Bivar k} (h : Model F) (c : k) : vertical F c ≠ 0 := by
  let p := vertical F (X : k[X]); intro eq
  have dv : C (X-C c) ∣ p := by
    apply (C_dvd_iff_dvd_coeff ..).mpr; intro i; apply dvd_iff_isRoot.mpr
    let j : k[X] →ₐ[k] k := aeval c
    have he : p.map j.toRingHom = 0 := by change (vertical F X).map j.toRingHom = 0; rw [vertical_map j F X,show j X = c from aeval_X c,eq]
    have hi := congrArg (fun f : k[X] ↦ f.coeff i) he
    simpa [p,j,Polynomial.aeval_def] using hi
  obtain ⟨q,hq⟩ := dv
  have nq : IsUnit q := (h.irreducible.isUnit_or_isUnit hq).resolve_left (by
    rw [isUnit_C]; intro hu; have he := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at he; contradiction)
  have d := h.nonlinear
  change 2 ≤ p.natDegree at d; rw [hq,natDegree_C_mul (X_sub_C_ne_zero _),natDegree_eq_zero_of_isUnit nq] at d
  omega

theorem Model.projection [CharZero k] [IsAlgClosed k] {F : Bivar k} (h : Model F) : Projection F K :=
  CarrierLift.projection F h.fibers h.rational.separable

/-- The generic ordinate is not affine in the abscissa with algebraic constants. -/
theorem Model.not_line [IsAlgClosed k] {F : Bivar k} (h : Model F) {r t : K}
    (hr : Transcendental k r) (ht : val₂ F r t = 0) (a b : K) (ha : IsAlgebraic k a) (hb : IsAlgebraic k b) : t ≠ a*r+b := by
  have cst {x : K} (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k K c = x :=
    mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K) ▸ mem_algebraicClosure_iff.mpr hx)
  obtain ⟨α,rfl⟩ := cst ha; obtain ⟨β,rfl⟩ := cst hb; rintro rfl
  let B := k⟮r⟯; let R := AdjoinSimple.gen k r
  let Y : B := algebraMap k B α * R + algebraMap k B β
  have eq : (vertical F R).IsRoot Y := by
    rw [IsRoot,vertical_eval]; apply B.val.injective
    change B.val (val₂ F R Y) = B.val 0
    rw [val₂_map,map_zero]; exact ht
  have eq' := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root
    (irreducible_vertical F hr h.irreducible (by have := h.nonlinear; omega)) eq)
  have hm : (vertical F R).natDegree = (vertical F (X : k[X])).natDegree := by
    have hm := vertical_map (aeval R) F (X : k[X])
    rw [aeval_X] at hm; rw [← hm,natDegree_map_eq_of_injective]
    exact transcendental_iff_injective.mp (fun hx ↦ hr (hx.algHom B.val))
  change (vertical F R).natDegree = 1 at eq'
  exact (by decide : ¬ (2:ℕ) ≤ 1) ((hm.symm.trans eq') ▸ h.nonlinear)

private theorem double_only {P : K[X]} (degree : P.natDegree = 2) {r : K} (h : P.eval r = 0)
    (d : P.derivative.eval r = 0) {a : K} (e : P.eval a = 0) : a = r := by
  obtain ⟨Q,eq⟩ := dvd_iff_isRoot.mpr h
  have eq' : Q.eval r = 0 := by simpa [eq,derivative_mul] using d
  obtain ⟨R,eq₂⟩ := dvd_iff_isRoot.mpr eq'
  have hn : R ≠ 0 := fun h ↦ by simp [eq,eq₂,h] at degree
  rw [eq,eq₂,natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) hn),
    natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at degree
  have he := eq_C_of_natDegree_eq_zero (p := R) (by omega)
  have h₀ : R.coeff 0 ≠ 0 := fun h ↦ hn (he.trans (h ▸ C_0))
  rw [eq,eq₂,he] at e
  simpa [h₀,sub_eq_zero] using e

/-- The mixed section for a product, with the two simple Hensel roots on the
**specified first component**. Tangency is on the second component. -/
theorem two_conic_marking {G H : Bivar k} {m n g r : K} (hg : g ≠ 0)
    (S : MixedSection (family (G*H) m n g)) (deg : (cut H m n).natDegree = 2)
    (h : (cut H m n).eval r = 0) (hd : (cut H m n).derivative.eval r = 0) :
    ∀ u : K⟦X⟧, u = S.U ∨ u = S.V → val₂ G u (PowerSeries.C m*u+(PowerSeries.C n+PowerSeries.X)) = 0 := by
  intro u hu
  let y := PowerSeries.C m*u+(PowerSeries.C n+PowerSeries.X)
  have eq := S.on_family hg u hu
  rw [val₂,map_mul] at eq
  refine (mul_eq_zero.mp eq).resolve_right fun hy ↦ ?_
  let red : K⟦X⟧ →ₐ[k] K := ⟨res,fun _ ↦ by simp [PowerSeries.algebraMap_apply,res]⟩
  have hh := congrArg red hy
  rw [val₂_map,map_zero] at hh
  have er : res u = r := double_only deg h hd (by rw [eval_cut]; simpa [red,y,res] using hh)
  have q : ((family (G*H) m n g).map res).derivative.eval (res u) ≠ 0 := by rcases hu with rfl|rfl; exact S.transverseU; exact S.transverseV
  apply q; rw [residue_family,er,show cut (G*H) m n = cut G m n*cut H m n from map_mul _ _ _]
  simp [derivative_mul,h,hd]

variable [Algebra A L] [IsScalarTower k A L]

/-- The two-conic branch on the original secant; the two marks are on `G`,
the third is on `H`, and the output generic point of `H` supplies the tangent. -/
theorem conics_nonsplit [IsAlgClosed k] [CharZero k] [CharZero K] [IsAlgClosed K] (G H : Bivar k)
    (MG : Model G) (MH : Model H) (dg : G.totalDegree = 2) (dh : H.totalDegree = 2)
    (cop : IsCoprime (vertical G (RatFunc.X : RatFunc k)) (vertical H (RatFunc.X : RatFunc k)))
    {r s : K} (hr : Transcendental k r) [Algebra.IsAlgebraic k⟮r⟯ K] (hs : val₂ H r s = 0)
    {x a : A} {y b w m n : L} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ A] (hy : Transcendental A y)
    [Algebra.IsAlgebraic A⟮y⟯ L] (fx : Irreducible (vertical G (AdjoinSimple.gen k x)))
    (fy : Irreducible (vertical G (AdjoinSimple.gen A y))) (ga : val₂ G x a = 0) (gb : val₂ G y b = 0)
    (la : algebraMap A L a = m*algebraMap A L x+n) (lb : b = m*y+n)
    (wx : w ≠ algebraMap A L x) (wy : w ≠ y) (hw : val₂ H w (m*w+n) = 0) :
    w ∉ acl k {algebraMap A L x} ⊔ acl k {y} := by
  let F := G*H
  have gn : G ≠ 0 := fun e ↦ by simp [e] at dg
  have hn : H ≠ 0 := fun e ↦ by simp [e] at dh
  have dF : F.totalDegree = 4 := by rw [MvPolynomial.totalDegree_mul_of_isDomain gn hn,dg,dh]
  have proj : Projection F K := projection F (fun c ↦ by simpa only [F,vertical,val₂,map_mul] using mul_ne_zero (MG.fibers c) (MH.fibers c))
    (by simpa only [F,vertical,val₂,map_mul] using MG.rational.separable.mul MH.rational.separable cop)
  obtain ⟨d,dr⟩ := Nonstationary.exists_derivation_one hr
  have bend := varying_slope hr d dr s (MH.not_line hr hs)
  have hm : Transcendental k (d s) := fun alg ↦ bend ((unary_kernel hr d dr).mpr alg)
  let t := s-d s*r
  obtain ⟨_,g,hg,mon,deg⟩ := full_degree (mul_ne_zero gn hn) hm t
  have fs : val₂ F r s = 0 := by dsimp only [F,val₂]; rw [map_mul]; exact mul_eq_zero_of_right _ hs
  obtain ⟨S,U,V⟩ := tangent_mixed F proj hr fs d dr bend hg mon (deg.trans dF)
  obtain ⟨ord,_⟩ := generic_tangent H MH.projection hr hs d dr bend
  have marks := two_conic_marking hg S ((full_degree hn hm t).1.trans dh) ord.root ord.tangent
  have param : Parameter k r := (algebraicIndependent_unique_type_iff.mpr hr).isTranscendenceBasis_iff_isAlgebraic.mpr (by
    rw [Set.range_const]; exact IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance)
  exact marked_nonsplit F G hg S (change_parameter param U) (change_parameter param V) hm
    (by simpa only [F,vertical,val₂,map_mul] using mul_ne_zero MG.rational.ne_zero MH.rational.ne_zero) marks hx hy fx fy ga gb la lb wx wy (by
      dsimp only [F,val₂]; rw [map_mul]; exact mul_eq_zero_of_right _ hw)
end
end Audit104.CarrierLift
