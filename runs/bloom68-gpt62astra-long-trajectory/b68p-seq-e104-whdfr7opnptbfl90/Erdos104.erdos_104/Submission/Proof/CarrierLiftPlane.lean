import Submission.Proof.CarrierLiftGeometry
import Submission.Proof.RectangleIncidenceClocks
import Mathlib.LinearAlgebra.CrossProduct

/-! # Algebraic trisecants, via two normalized tangent normals

Work in the real two-clock field (it need not be algebraically closed). The
normal computed at either endpoint is the same projective vector. Its ratios
are stationary in **both** independent directions. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence
open scoped Matrix
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private theorem dx_cross (d : Derivation k L L) (u v : P3 L) :
    d ∘ (u ⨯₃ v) = (d ∘ u) ⨯₃ v + u ⨯₃ (d ∘ v) := by
  funext i; fin_cases i <;> simp [cross_apply,Derivation.leibniz,smul_eq_mul] <;> ring

private theorem stationary_ratios (d : Derivation k L L) {n : P3 L} {b : L}
    (h : d ∘ n = b • n) (i j : Fin 3) : d (n i/n j) = 0 := by
  rw [d.leibniz_div]; simp only [smul_eq_mul]
  have hh (s) : d (n s) = b * n s := congrFun h s
  rw [hh,hh]; ring

private theorem tangent_normals (p q : Derivation k L L) (U V : P3 L)
    (hp : p ∘ V = 0) (hq : q ∘ U = 0) (hpq : p ∘ (q ∘ V) = 0) (hqp : q ∘ (p ∘ U) = 0)
    {a b : L} (ha : a ≠ 0) (h : q ∘ V = a • (p ∘ U) + b • (V-U))
    {j : Fin 3} :
    let N := (p ∘ U) ⨯₃ (V-U)
    ∀ i, p (N i/N j) = 0 ∧ q (N i/N j) = 0 := by
  let S := V-U; let N := (p ∘ U) ⨯₃ S; let M := (q ∘ V) ⨯₃ S
  have qS : q ∘ S = q ∘ V := funext fun i ↦ by simp [S,show q (U i) = 0 from congrFun hq i]
  have pS : p ∘ S = -(p ∘ U) := funext fun i ↦ by simp [S,Function.comp_def,show p (V i) = 0 from congrFun hp i]
  have hre : q ∘ V = a • (p ∘ U) + b • S := h
  have MN : M = a • N := by change ((q ∘ V) ⨯₃ S) = _; rw [hre]; simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,smul_zero,add_zero,N]
  have qN : q ∘ N = b • N := by rw [dx_cross,hqp,qS,h]; simp [S,N]
  have pM : p ∘ M = (b/a) • M := by
    have h' : q ∘ V = a • (p ∘ U) + b • S := h
    have c : S ⨯₃ (p ∘ U) = -N := (cross_anticomm _ _).symm
    change p ∘ ((q ∘ V) ⨯₃ S) = _
    rw [dx_cross,hpq,pS,MN,h']
    simp only [map_zero,LinearMap.zero_apply,zero_add,map_neg,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,cross_self,smul_zero,zero_add,c,smul_neg,neg_neg,smul_smul,div_mul_cancel₀ _ ha]
  change ∀ i, p (N i/N j) = 0 ∧ q (N i/N j) = 0
  intro i
  have he : M i/M j = N i/N j := by rw [MN]; change a*N i/(a*N j) = _; exact mul_div_mul_left _ _ ha
  exact ⟨he ▸ stationary_ratios p pM i j,stationary_ratios q qN i j⟩

private theorem pure_directions [CharZero L] {x y : L} (hx : Transcendental k x)
    (hy : Transcendental k⟮x⟯ y) : ∃ p : Derivation k L L, p x = 1 ∧ p y = 0 ∧
      ∀ t ∈ acl k {x}, p t ∈ acl k {x} := by
  let A := acl k {x}
  let u : A := ⟨x,subset_acl {x} (by simp)⟩
  have hu : Transcendental k u := fun e ↦ hx (e.algHom A.val)
  obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one hu
  have h : Transcendental A y := hy.algebraicClosure
  obtain ⟨p,hp,py⟩ := JetDeform.extend_killing d h
  exact ⟨p,(hp u).trans (by simp [hd]),py,fun t ht ↦ hp ⟨t,ht⟩ ▸ (d ⟨t,ht⟩).2⟩

private theorem no_ruling [LinearOrder L] [IsStrictOrderedRing L] {x : L} {U V A : P3 L}
    (hU : ∀ i, U i ∈ acl k {x}) (hA : ∀ i, A i ∈ acl k {x}) (hn : A ≠ 0)
    (onSurf : surface (V 0) (V 1) (V 2) = 0) {t : L} (line : V-U = t • A) : t ∈ acl k {x} := by
  let H := algebraicClosure k⟮x⟯ L; let o (i) : H := ⟨U i,hU i⟩; let v (i) : H := ⟨A i,hA i⟩
  have hn' : lineSection o v ≠ 0 := by
    intro eq; apply lineSection_ne_zero U hn
    have h := congrArg (Polynomial.map H.val.toRingHom) eq
    simpa only [lineSection,surface,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_C,Polynomial.map_zero,show ∀ i, H.val.toRingHom (o i) = U i from fun _ ↦ rfl,
      show ∀ i, H.val.toRingHom (v i) = A i from fun _ ↦ rfl] using h
  have he (i) : V i = U i + t*A i := by have eq := congrFun line i; change V i-U i = t*A i at eq; linear_combination eq
  have hh : IsAlgebraic H t := ⟨lineSection o v,hn',by
    simpa only [lineSection,surface,map_sub,map_mul,map_add,map_pow,map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X,he,o,v,IntermediateField.algebraMap_apply] using onSurf⟩
  exact mem_acl.mpr (isIntegral_trans t hh.isIntegral).isAlgebraic

/-- `x,y` are the separate clocks; the points recover them algebraically, not
necessarily rationally. The only dimension assumption on the field is the
natural one for a corner: it is algebraic over the clock pair. Coefficients of
the resulting affine equation are algebraic over the **original** constants. -/
theorem constant_plane [LinearOrder L] [IsStrictOrderedRing L] {x y z : L}
    [Algebra.IsAlgebraic (adjoin k {x,y}) L] (hi : AlgebraicIndependent k ![x,y])
    (hz : Corner k x y z) {U V W : P3 L} (hu : ∀ i, U i ∈ acl k {x})
    (hv : ∀ i, V i ∈ acl k {y}) (hw : ∀ i, W i ∈ acl k {z})
    (ux : x ∈ acl k (Set.range U)) (vy : y ∈ acl k (Set.range V))
    (onSurf : surface (V 0) (V 1) (V 2) = 0) {l : L} (l0 : l ≠ 0) (l1 : l ≠ 1)
    (line : W = U + l • (V-U)) : ∃ (n : P3 L) (c : L), n ≠ 0 ∧
      (∀ i, IsAlgebraic k (n i)) ∧ IsAlgebraic k c ∧ U ⬝ᵥ n = c ∧ V ⬝ᵥ n = c ∧ W ⬝ᵥ n = c := by
  have hxy : Transcendental k⟮x⟯ y := fun h ↦ hi.transcendental_adjoin (i := 1) (s := {(0:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact IntermediateField.isAlgebraic_adjoin_iff.mp h)
  have hyx : Transcendental k⟮y⟯ x := fun h ↦ hi.transcendental_adjoin (i := 0) (s := {(1:Fin 2)}) (by decide)
    (by rw [Set.image_singleton]; exact IntermediateField.isAlgebraic_adjoin_iff.mp h)
  obtain ⟨p,px,py,pureP⟩ := pure_directions (x := x) (hi.transcendental 0) hxy
  obtain ⟨q,qy,qx,pureQ⟩ := pure_directions (x := y) (hi.transcendental 1) hyx
  have pKill {t} (ht : t ∈ acl k {y}) := stationary p (s := {y}) (by simpa using py) ht
  have qKill {t} (ht : t ∈ acl k {x}) := stationary q (s := {x}) (by simpa using qx) ht
  have pV : p ∘ V = 0 := funext fun i ↦ pKill (hv i)
  have qU : q ∘ U = 0 := funext fun i ↦ qKill (hu i)
  have pU : p ∘ U ≠ 0 := fun h ↦ one_ne_zero (px.symm.trans (stationary p
    (s := Set.range U) (fun _ ⟨i,e⟩ ↦ e ▸ congrFun h i) ux))
  have vn : q ∘ V ≠ 0 := fun h ↦ one_ne_zero (qy.symm.trans (stationary q
    (s := Set.range V) (fun _ ⟨i,e⟩ ↦ e ▸ congrFun h i) vy))
  obtain ⟨a,b,_,_,ha,hb,der⟩ := corner_partials hi hz
  let d := b • p - a • q
  have dz : d z = 0 := by change b*p z-a*q z = 0; rw [der p,der q,px,qy,py,qx]; ring
  have rel : q ∘ V = ((1-l)*b/(l*a)) • (p ∘ U) + ((d l)/(l*a)) • (V-U) := by
    funext i
    have he := congrArg d (congrFun line i)
    rw [stationary d (s := {z}) (by simpa using dz) (hw i)] at he
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_add,Derivation.leibniz,map_sub] at he
    change 0 = (b*p (U i)-a*q (U i)) + _ at he
    change 0 = _ + (l*((b*p (V i)-a*q (V i))-(b*p (U i)-a*q (U i)))+(V i-U i)*d l) at he
    rw [pKill (hv i),qKill (hu i)] at he
    change q (V i) = _ * p (U i) + _ * (V i-U i)
    field_simp; linear_combination he
  let N := (p ∘ U) ⨯₃ (V-U)
  have hn : N ≠ 0 := by
    apply crossProduct_ne_zero_iff_linearIndependent.mpr
    apply (LinearIndependent.pair_iff' pU).mpr
    intro t ht
    have rt := no_ruling hu (fun i ↦ pureP _ (hu i)) pU onSurf ht.symm
    apply vn; funext i
    have h := congrArg q (congrFun ht i)
    simpa [Pi.smul_apply,smul_eq_mul,Derivation.leibniz,qKill rt,qKill (pureP _ (hu i)),
      qKill (hu i),Function.comp_def,Pi.sub_apply] using h.symm
  obtain ⟨j,hj⟩ : ∃ j, N j ≠ 0 := by simpa [funext_iff] using hn
  have norm := tangent_normals p q U V pV qU (funext fun i ↦ pKill (pureQ _ (hv i)))
    (funext fun i ↦ qKill (pureP _ (hu i))) (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr l1.symm) hb) (mul_ne_zero l0 ha)) rel (j := j)
  let n := (N j)⁻¹ • N
  have atn (i) : n i = N i/N j := by simp [n,div_eq_inv_mul]
  have pN (i) : p (n i) = 0 := atn i ▸ (norm i).1
  have qN (i) : q (n i) = 0 := atn i ▸ (norm i).2
  have orth : (V-U) ⬝ᵥ n = 0 := by change (V-U) ⬝ᵥ ((N j)⁻¹ • ((p ∘ U) ⨯₃ (V-U))) = 0; rw [dotProduct_smul,dot_cross_self,smul_zero]
  have vplane : V ⬝ᵥ n = U ⬝ᵥ n := sub_eq_zero.mp (by rwa [sub_dotProduct] at orth)
  have cst {t : L} (hp : p t = 0) (hq : q t = 0) : IsAlgebraic k t := by
    by_contra ht
    obtain ⟨r,hr⟩ := Nonstationary.exists_derivation_one ht
    let s := r - r x • p - r y • q
    have hx : s x = 0 := by simp [s,px,qx]
    have hy : s y = 0 := by simp [s,py,qy]
    have eq := stationary s (s := {x,y}) (by simpa using And.intro hx hy)
      (mem_acl.mpr (Algebra.IsAlgebraic.isAlgebraic (R := adjoin k {x,y}) t))
    simp [s,hp,hq,hr] at eq
  refine ⟨n,U ⬝ᵥ n,fun he ↦ hj (by simpa [n,hj] using congrFun he j),fun i ↦ cst (pN i) (qN i),
    cst ?_ ?_,rfl,vplane,?_⟩
  · rw [← vplane]; simp [dotProduct,Derivation.leibniz,smul_eq_mul,pN,show ∀ i, p (V i) = 0 from congrFun pV]
  · simp [dotProduct,Derivation.leibniz,smul_eq_mul,qN,show ∀ i, q (U i) = 0 from congrFun qU]
  · rw [line,add_dotProduct,smul_dotProduct,orth,smul_zero,add_zero]
end
end Audit104.CarrierLift
