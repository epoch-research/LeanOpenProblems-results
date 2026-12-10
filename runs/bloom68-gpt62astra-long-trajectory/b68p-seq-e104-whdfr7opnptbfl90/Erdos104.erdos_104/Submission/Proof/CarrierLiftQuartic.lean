import Submission.Proof.CarrierLiftLocal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The residual quadratic on the original generic secant

The local discriminant is simple over a rank-one residue field. Transport is
made from the original field, first over constants and then over the first
input field, so the non-membership is in the supremum of the actual relative
algebraic closures, not just in the field of rational point coordinates. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
open scoped PowerSeries LaurentSeries
variable {k A L K : Type*} [Field k] [Field A] [Field L] [Field K]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [Algebra k K]

private theorem line_unique {E : Type*} [Field E] {x y m n s t : E} (h : x ≠ y)
    (hx : m*x+n=s*x+t) (hy : m*y+n=s*y+t) : m = s ∧ n = t := by
  have e : (m-s)*(x-y) = 0 := by linear_combination hx-hy
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h))
  exact ⟨eq,add_left_cancel (eq ▸ hx)⟩

/-- Interface for an irreducible quartic or two conics. `G` is the component
carrying the two marked inputs. The field `A` may already be algebraically
closed. All members of the separate closures, not only `A` and the second
coordinate field, are tested. -/
theorem marked_nonsplit [CharZero K] [IsAlgClosed K] (F G : Bivar k) {s t g : K} (hg : g ≠ 0)
    (S : MixedSection (family F s t g)) (hu : Parameter k (res S.U)) (hv : Parameter k (res S.V))
    (hs : Transcendental k s) (Fv : vertical F (RatFunc.X : RatFunc k) ≠ 0)
    (marked : ∀ u : K⟦X⟧, u = S.U ∨ u = S.V → val₂ G u (PowerSeries.C s*u+(PowerSeries.C t+PowerSeries.X)) = 0)
    {x a : A} {y b w m n : L} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ A] (hy : Transcendental A y)
    [Algebra.IsAlgebraic A⟮y⟯ L] (fx : Irreducible (vertical G (AdjoinSimple.gen k x)))
    (fy : Irreducible (vertical G (AdjoinSimple.gen A y))) (ga : val₂ G x a = 0) (gb : val₂ G y b = 0)
    (la : algebraMap A L a = m*algebraMap A L x+n) (lb : b = m*y+n)
    (wx : w ≠ algebraMap A L x) (wy : w ≠ y) (fw : val₂ F w (m*w+n) = 0) :
    w ∉ acl k {algebraMap A L x} ⊔ acl k {y} := by
  let E := AlgebraicClosure K⸨X⸩
  have : CharZero K⸨X⸩ := charZero_of_injective_ringHom ((algebraMap K K⸨X⸩).injective)
  have : CharZero E := charZero_of_injective_ringHom ((algebraMap K⸨X⸩ E).injective)
  let i : K⸨X⸩ →ₐ[k] E := IsScalarTower.toAlgHom k K⸨X⸩ E
  let q := seriesAt i; let M := constantsAt i s; let N := q (PowerSeries.C t+PowerSeries.X)
  have eq (u) (h : u = S.U ∨ u = S.V) : val₂ G (q u) (M*q u+N) = 0 := by
    have he := congrArg q (marked u h)
    change val₂ G (q u) (q (PowerSeries.C s)*q u+q (PowerSeries.C t+PowerSeries.X)) = 0
    simpa only [val₂_map,map_add,map_mul,map_zero] using he
  have hU := hu.1.transcendental (); have hV := hv.1.transcendental ()
  obtain ⟨j,jx,ja,jy,jb⟩ := match_pair G G hx hy fx fy ga gb (trans_read i S.U hU)
    (S.independent i hg Fv hs hU hV) (eq _ (.inl rfl)) (eq _ (.inr rfl))
  have lj := congrArg j la; have rj := congrArg j lb
  simp only [map_add,map_mul,ja,jb,jx,jy] at lj rj
  have hne : q S.U ≠ q S.V := fun e ↦ S.distinct (congrArg res ((i.injective.comp HahnSeries.ofPowerSeries_injective) e))
  obtain ⟨jm,jn⟩ := line_unique hne lj.symm rj.symm
  apply S.excludes i j jx jy hu hv wx wy
  have ew := congrArg j fw
  rw [val₂_map,map_add,map_mul,jm,jn,map_zero] at ew
  simp only [family,Polynomial.map_mul,Polynomial.map_C,map_cut,eval_mul,eval_C,eval_cut]
  change q (PowerSeries.C g)*val₂ F (j w) (M*j w+N)=0; rw [ew,mul_zero]

/-- The irreducible-quartic branch. No tangent line, residue sheets, simple
roots, field embeddings, or odd-order hypotheses. The generic point
`(r,s)` is on the quartic. The monic normalization and ordinate projection are
ordinary affine-presentation checks, independent of the source secant. -/
theorem quartic_nonsplit [CharZero K] [IsAlgClosed K] (F : Bivar k) (proj : Projection F K)
    (Fv : vertical F (RatFunc.X : RatFunc k) ≠ 0) {r s : K} (hr : Transcendental k r)
    [Algebra.IsAlgebraic k⟮r⟯ K] (fs : val₂ F r s = 0)
    (nonlinear : ∀ m n : K, IsAlgebraic k m → IsAlgebraic k n → s ≠ m*r+n)
    (four : ∀ m n : K, Transcendental k m → ∃ g : K, g ≠ 0 ∧ (family F m n g).Monic ∧
      (family F m n g).natDegree = 4)
    {x a : A} {y b w m n : L} (hx : Transcendental k x) [Algebra.IsAlgebraic k⟮x⟯ A] (hy : Transcendental A y)
    [Algebra.IsAlgebraic A⟮y⟯ L] (fx : Irreducible (vertical F (AdjoinSimple.gen k x)))
    (fy : Irreducible (vertical F (AdjoinSimple.gen A y))) (fa : val₂ F x a = 0) (fb : val₂ F y b = 0)
    (la : algebraMap A L a = m*algebraMap A L x+n) (lb : b = m*y+n)
    (wx : w ≠ algebraMap A L x) (wy : w ≠ y) (fw : val₂ F w (m*w+n) = 0) :
    w ∉ acl k {algebraMap A L x} ⊔ acl k {y} := by
  obtain ⟨d,dr⟩ := Nonstationary.exists_derivation_one hr
  have bend := varying_slope hr d dr s nonlinear
  have hm : Transcendental k (d s) := fun alg ↦ bend ((unary_kernel hr d dr).mpr alg)
  obtain ⟨g,hg,mon,deg⟩ := four (d s) (s-d s*r) hm
  obtain ⟨S,U,V⟩ := tangent_mixed F proj hr fs d dr bend hg mon deg
  have param : Parameter k r := (algebraicIndependent_unique_type_iff.mpr hr).isTranscendenceBasis_iff_isAlgebraic.mpr (by
    rw [Set.range_const]; exact IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance)
  exact marked_nonsplit F F hg S (change_parameter param U) (change_parameter param V) hm Fv (S.on_family hg)
    hx hy fx fy fa fb la lb wx wy fw

omit [Algebra A L] [IsScalarTower k A L] [Algebra k A] in
/-- Both line parameters in the output closure would make the first input
algebraic over it. Noncontainment is checked on the univariate section. -/
theorem rank_secant (F : Bivar k) {x z m n : L} (xz : Transcendental k⟮z⟯ x)
    (fx : val₂ F x (m*x+n) = 0) (finiteCut : cut F m n ≠ 0) : ¬ (m ∈ acl k {z} ∧ n ∈ acl k {z}) := by
  rintro ⟨hm,hn⟩
  let Z := acl k {z}; let M : Z := ⟨m,hm⟩; let N : Z := ⟨n,hn⟩
  apply (show Transcendental Z x from xz.algebraicClosure)
  refine ⟨cut F M N,fun h ↦ finiteCut ?_,?_⟩
  · have e := congrArg (Polynomial.map Z.val.toRingHom) h
    rw [map_cut,Polynomial.map_zero] at e; exact e
  · rw [← eval_map_algebraMap]; change ((cut F M N).map Z.val.toRingHom).eval x = 0
    rw [map_cut,eval_cut]; exact fx
end
end Audit104.CarrierLift
