import Submission.ParamDeriv

/-! Algebraic trisecant criterion in dimension three: motion on three curves, independent
in the first two slots, forces all three into a plane over the constant field. The proof
uses tangents, the osculating plane of one individual curve, and ordinary derivatives. -/

noncomputable section
namespace Erdos104.CurveTrisecant

open Matrix
open scoped Matrix
abbrev V (E : Type*) := Fin 3 → E

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def diff (D : Derivation k E E) (x : V E) : V E := fun j ↦ D (x j)

private theorem multiple {v w : V E} (h : v ≠ 0) (hw : v ⨯₃ w = 0) :
    ∃ r : E, r • v = w := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' h).mpr hn)) hw

private theorem cross_symm_zero {u v : V E} (h : u ⨯₃ v = 0) : v ⨯₃ u = 0 := by
  rw [← cross_anticomm,h,neg_zero]

@[simp] theorem diff_zero (D : Derivation k E E) : diff D (0 : V E) = 0 := by
  funext i; simp [diff]

@[simp] theorem diff_sub (D : Derivation k E E) (a b : V E) :
    diff D (a-b) = diff D a - diff D b := by
  funext i; simp [diff]

@[simp] theorem diff_cross (D : Derivation k E E) (a b : V E) :
    diff D (a ⨯₃ b) = diff D a ⨯₃ b + a ⨯₃ diff D b := by
  funext i; fin_cases i <;> simp [diff,cross_apply,smul_eq_mul] <;> ring

@[simp] theorem diff_dot (D : Derivation k E E) (a b : V E) :
    D (a ⬝ᵥ b) = diff D a ⬝ᵥ b + a ⬝ᵥ diff D b := by
  simp [diff,vec3_dotProduct,smul_eq_mul]; ring

/-- A vector with projectively stationary derivative has constant coordinate ratios. -/
theorem diff_div_zero (D : Derivation k E E) {x : V E} (xn : x ≠ 0)
    (hx : x ⨯₃ diff D x = 0) (j i : Fin 3) : D (x j / x i) = 0 := by
  obtain ⟨s,hs⟩ := multiple xn hx
  have hj := congrFun hs j
  have hi := congrFun hs i
  dsimp [diff] at hj hi
  rw [D.leibniz_div,←hj,←hi]; simp only [smul_eq_mul]; ring

/-- On a genuinely nonlinear curve in characteristic zero, the velocity and acceleration
are not parallel. This formulation needs only the actual differential and its constants. -/
theorem curvature_ne_zero (D : Derivation k E E) (hD : ∀ x, D x = 0 → ∃ r : k, algebraMap k E r = x)
    (z : V E) (hn : ¬ ∃ (u v : V k) (t : E), ∀ i, z i = algebraMap k E (u i) + algebraMap k E (v i)*t) :
    diff D z ⨯₃ diff D (diff D z) ≠ 0 := by
  intro hf
  by_cases h : diff D z=0
  · choose u hu using fun i ↦ hD _ (congrFun h i)
    exact hn ⟨u,0,0,fun i ↦ by simp [hu]⟩
  obtain ⟨i,hi⟩ : ∃ i, diff D z i ≠ 0 := by by_contra! he; exact h (funext he)
  choose v hv using fun j ↦ hD _ (diff_div_zero D h hf j i)
  have co (j) : D (z j - algebraMap k E (v j)*z i) = 0 := by
    rw [map_sub, D.leibniz, D.map_algebraMap]; simp only [smul_eq_mul,hv,mul_zero,add_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (D (z j)) hi).symm
  choose u hu using fun j ↦ hD _ (co j)
  exact hn ⟨u,v,z i,fun j ↦ by rw [hu,sub_add_cancel]⟩

/-- Differential algebra of a family of secants: if the interpolated point stays on its
curve in both independent variations, the two partner tangents are coplanar with the chord. -/
theorem tangent_coplanarity (d e : Derivation k E E) {b c : V E} {s : E}
    (hs : s ≠ 0) (hs' : 1-s ≠ 0) (hbc : diff d c = 0) (hcb : diff e b=0)
    (h : let a := (1-s) • b + s • c; diff d a ⨯₃ diff e a = 0) :
    (c-b) ⬝ᵥ diff d b ⨯₃ diff e c = 0 := by
  let l := c-b
  let a := (1-s) • b + s • c
  have form (δ : Derivation k E E) : diff δ a = δ s • l + (1-s) • diff δ b + s • diff δ c := by
    funext j; simp [diff,a,l,smul_eq_mul]; ring
  change diff d a ⨯₃ diff e a = 0 at h
  rw [form, hbc,smul_zero,add_zero,form,hcb,smul_zero,add_zero] at h
  have triple (v w : V E) (p q r u : E) :
      l ⬝ᵥ ((p • l + q • v) ⨯₃ (r • l + u • w)) = q*(u*(l ⬝ᵥ v ⨯₃ w)) := by
    simp only [vec3_dotProduct, cross_apply, cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have z := (triple _ _ _ _ _ _).symm.trans ((congrArg (dotProduct l) h).trans (dotProduct_zero _))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hs')).resolve_left hs


open IntermediateField Polynomial in
/-- A derivation killing one parameter also kills every element separable algebraic over it. -/
theorem zero_of_sep {T : Type*} [Field T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (D : Derivation k E T) {t x : E} (dt : D t = 0)
    (hs : IsSeparable k⟮t⟯ x) : D x = 0 := by
  let F : IntermediateField k E := {
    carrier := {u | D u = 0}
    algebraMap_mem' := fun r ↦ D.map_algebraMap r
    zero_mem' := map_zero D
    one_mem' := D.map_one_eq_zero
    add_mem' := fun {a b} ha hb ↦ by change D (a+b)=0; rw [map_add,ha,hb,add_zero]
    mul_mem' := fun {a b} ha hb ↦ by change D (a*b)=0; rw [D.leibniz,ha,hb]; simp
    inv_mem' := fun {a} ha ↦ by change D a⁻¹=0; rw [D.leibniz_inv,ha,smul_zero] }
  have le : k⟮t⟯ ≤ F := IntermediateField.adjoin_simple_le_iff.mpr dt
  have hF (r : k⟮t⟯) : D r.val=0 := le r.property
  let : Algebra k⟮t⟯ T := (algebraMap E T).comp (algebraMap k⟮t⟯ E) |>.toAlgebra
  let d' : Derivation k⟮t⟯ E T := {
    toFun := D
    map_add' := map_add D
    map_smul' := fun r y ↦ by change D (r.val*y) = r.val • D y; simp [hF]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have ht := d'.map_aeval (minpoly k⟮t⟯ x) x
  rw [minpoly.aeval,map_zero] at ht
  have han := hs.aeval_derivative_ne_zero (minpoly.aeval k⟮t⟯ x)
  exact (smul_eq_zero.mp ht.symm).resolve_left han

open IntermediateField in
/-- The two derivatives of a generic point on a curve are tangent to the same line. -/
theorem cross_of_sep (d e : Derivation k E E) {a : V E} {t : E}
    (ha : ∀ i, IsSeparable k⟮t⟯ (a i)) : diff d a ⨯₃ diff e a = 0 := by
  by_cases ht : d t = 0
  · have h' : diff d a = 0 := funext (fun i ↦ zero_of_sep d ht (ha i))
    rw [h',map_zero,LinearMap.zero_apply]
  let D : Derivation k E E := d t • e - e t • d
  have hd : D t=0 := by simp [D,smul_eq_mul,mul_comm]
  have he : diff e a = ((e t)/(d t)) • diff d a := by
    funext i
    have hz := zero_of_sep D hd (ha i)
    change (d t)*(e (a i)) - (e t)*(d (a i))=0 at hz
    change e (a i)=e t/d t*d (a i); field_simp; linear_combination hz
  rw [he,map_smul,cross_self,smul_zero]

private theorem normalize (D : Derivation k E E) {b c v : V E}
    (hv : v ≠ 0) (dv : diff D v=0) (db : diff D b=0)
    (hc : diff D c ⨯₃ diff D (diff D c) ≠ 0) (h : (c-b) ⬝ᵥ v ⨯₃ diff D c = 0) :
    ∃ Q : V E, Q ≠ 0 ∧ diff D Q = 0 ∧ Q ⬝ᵥ (c-b) = 0 ∧
        Q ⨯₃ (diff D c ⨯₃ diff D (diff D c)) = 0 := by
  let n := (c-b) ⨯₃ v
  have dn : diff D n = diff D c ⨯₃ v := by simp [n,dv,db]
  have nn : n ≠ 0 := by
    intro he
    have h1 : diff D c ⨯₃ v = 0 := by rw [←dn,he,diff_zero]
    have h2 := congrArg (diff D) h1
    simp only [diff_cross,dv,map_zero,add_zero,diff_zero] at h2
    obtain ⟨r,hr⟩ := multiple hv (cross_symm_zero h1)
    obtain ⟨s,hs⟩ := multiple hv (cross_symm_zero h2)
    apply hc
    calc diff D c ⨯₃ diff D (diff D c) = (r • v) ⨯₃ (s • v) := congrArg₂ (fun u w ↦ u ⨯₃ w) hr.symm hs.symm
         _ = 0 := by simp [cross_self]
  have ortho : diff D c ⬝ᵥ n = 0 := (triple_product_permutation _ _ _).trans h
  have ns : n ⨯₃ diff D n = 0 := by
    rw [dn,cross_cross_eq_smul_sub_smul',ortho,dotProduct_comm n v,dot_cross_self]
    simp
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by by_contra! he; exact nn (funext he)
  let Q : V E := (n i)⁻¹ • n
  have Qi : Q i=1 := by simp [Q,hi]
  have dQ : diff D Q=0 := by
    funext j; simpa [Q,diff,div_eq_inv_mul] using diff_div_zero D nn ns j i
  have qo : Q ⬝ᵥ diff D c = 0 := by
    rw [dotProduct_comm, dotProduct_smul,ortho,smul_zero]
  have qo' := congrArg D qo
  simp only [diff_dot,dQ,zero_dotProduct,zero_add,map_zero] at qo'
  refine ⟨Q,fun h ↦ one_ne_zero (Qi.symm.trans (congrFun h i)), dQ, ?_, ?_⟩
  · rw [dotProduct_comm, dotProduct_smul, dot_self_cross, smul_zero]
  · rw [cross_cross_eq_smul_sub_smul',qo',dotProduct_comm _ Q,qo]; simp

section Descent

variable {L : Type*} [Field L] [Algebra k L]

private theorem comp_cross (φ : L →ₐ[k] E) (u v : V L) :
    φ ∘ (u ⨯₃ v) = (φ ∘ u) ⨯₃ (φ ∘ v) := by
  funext i; fin_cases i <;> simp [cross_apply,Function.comp_def]

private theorem comp_dot (φ : L →ₐ[k] E) (u v : V L) :
    φ (u ⬝ᵥ v) = (φ ∘ u) ⬝ᵥ (φ ∘ v) := by simp [vec3_dotProduct]

/-- Descent of the trisecant plane over the original constants. `δ` on the third position
field has exactly the stated constants. No algebraic-closure assumption is required on the
larger ambient field or on constants of its derivations. -/
theorem common_plane (φ : L →ₐ[k] E) (δ : Derivation k L L)
    (hδ : ∀ x, δ x = 0 → ∃ r : k, algebraMap k L r = x)
    (d e : Derivation k E E) (he : ∀ x, e (φ x) = φ (δ x))
    (b : V E) (c : V L) (s : E)
    (hs : s ≠ 0) (hs' : 1-s ≠ 0) (hb : diff d b ≠ 0) (hbc : diff d (φ ∘ c) = 0)
    (hcb : diff e b=0) (hcb' : diff e (diff d b)=0)
    (hc : ¬ ∃ (u v : V k) (t : L), ∀ i, c i = algebraMap k L (u i) + algebraMap k L (v i)*t)
    (hA : let a := (1-s) • b + s • (φ ∘ c); diff d a ⨯₃ diff e a = 0) :
    ∃ (P : V k) (H : k), P ≠ 0 ∧ (algebraMap k L ∘ P) ⬝ᵥ c = algebraMap k L H ∧
      (algebraMap k E ∘ P) ⬝ᵥ b = algebraMap k E H ∧
      (algebraMap k E ∘ P) ⬝ᵥ ((1-s) • b + s • (φ ∘ c)) = algebraMap k E H := by
  let u := diff δ c
  let v := diff δ u
  let N := u ⨯₃ v
  have lift (w : V L) : diff e (φ ∘ w) = φ ∘ diff δ w := funext (fun j ↦ he (w j))
  have hN : φ ∘ N = diff e (φ ∘ c) ⨯₃ diff e (diff e (φ ∘ c)) := by
    simp only [N, u, v, comp_cross, lift]
  have nN : N ≠ 0 := curvature_ne_zero δ hδ c hc
  have nL : (φ ∘ N) ≠ 0 := fun hh ↦ nN <| funext (fun j ↦ φ.injective <| by simpa using congrFun hh j)
  obtain ⟨Q,nQ,dQ,q0,hqn⟩ := normalize e hb hcb' hcb (hN ▸ nL)
    (tangent_coplanarity d e hs hs' hbc hcb hA)
  rw [←hN] at hqn
  obtain ⟨t, ht⟩ := multiple nQ hqn
  obtain ⟨i,hi⟩ : ∃ i, N i ≠ 0 := by by_contra! h; exact nN (funext h)
  have nφi : φ (N i) ≠ 0 := by simpa using hi
  have tqi : t * Q i = φ (N i) := congrFun ht i
  have qi : Q i ≠ 0 := fun h ↦ nφi <| by rw [←tqi,h,mul_zero]
  let w (j : Fin 3) := N j/N i
  have wq (j) : φ (w j) = Q j/Q i := by
    dsimp only [w]; rw [map_div₀,←tqi,←(show t * Q j = φ (N j) from congrFun ht j)]
    field_simp [qi, left_ne_zero_of_mul (tqi ▸ nφi)]
  have hw (j) : δ (w j)=0 := by
    apply φ.injective; change φ (δ (w j)) = φ 0; rw [map_zero, ←he, wq, e.leibniz_div]
    have dj : e (Q j)=0 := congrFun dQ j
    have di : e (Q i)=0 := congrFun dQ i
    rw [dj,di]; simp
  choose P hP using fun j ↦ hδ _ (hw j)
  have P₀ : P i = 1 := by apply (algebraMap k L).injective; simp [hP,w,hi]
  have Pw : algebraMap k L ∘ P = w := funext hP
  have PQ : algebraMap k E ∘ P = (Q i)⁻¹ • Q := by
    funext j
    simpa only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,←hP,AlgHom.commutes] using wq j
  have qcd : (algebraMap k E ∘ P) ⬝ᵥ (φ ∘ c) = (algebraMap k E ∘ P) ⬝ᵥ b := by
    apply sub_eq_zero.mp; rw [← dotProduct_sub, PQ,smul_dotProduct,q0,smul_zero]
  let h := (algebraMap k L ∘ P) ⬝ᵥ c
  have ch : φ h = (algebraMap k E ∘ P) ⬝ᵥ b := by
    dsimp only [h]; rw [comp_dot,show φ ∘ algebraMap k L ∘ P = algebraMap k E ∘ P from funext (fun j ↦ φ.commutes (P j)),qcd]
  have dh : δ h = 0 := by
    apply φ.injective
    change φ (δ h) = φ 0
    rw [map_zero, ←he,ch, diff_dot, hcb, dotProduct_zero,add_zero]
    have hz : diff e (algebraMap k E ∘ P)=0 := funext (fun j ↦ e.map_algebraMap (P j))
    rw [hz,zero_dotProduct]
  obtain ⟨H,hH⟩ := hδ h dh
  have bh : (algebraMap k E ∘ P) ⬝ᵥ b = algebraMap k E H := by rw [←ch,←hH, AlgHom.commutes]
  refine ⟨P,H,fun hh ↦ one_ne_zero (P₀.symm.trans (congrFun hh i)),hH.symm,bh,?_⟩
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,qcd,bh,smul_eq_mul,smul_eq_mul]; ring

end Descent
end Erdos104.CurveTrisecant
