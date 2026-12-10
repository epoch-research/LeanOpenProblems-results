import Submission.ForkScalar22

/-! # Missing a static pivot: direct affine tests and realized charts. -/

open Polynomial TauCeti
open scoped Polynomial
namespace Erdos101.ForkSpec22
open Erdos101.ForkVisit22

/-- Covariance of bivariate polynomial evaluation. -/
theorem aevalAeval_map {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x y : A) (p : k[X][X]) :
    φ (p.aevalAeval x y) = p.aevalAeval (φ x) (φ y) := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) := by
    apply (aevalAevalEquiv k B).symm.injective
    apply Prod.ext <;> simp [aevalAevalEquiv]
  exact AlgHom.congr_fun h p

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A failed affine bivariate relation is a missing-pivot certificate at every
possible function-field place. This handles poles of either moving coordinate:
coincident reduction with a finite pivot would instead put both in the
valuation ring and specialize that bivariate relation there. -/
theorem miss_of_bi (P : Place k F) (A : V k) (u : V F) (hA : A 2=1) (hu : u 2 ≠ 0)
    (p : k[X][X]) (h : p.aevalAeval (u 0/u 2) (u 1/u 2) = 0) (ha : p.evalEval (A 0) (A 1) ≠ 0) :
    Miss P A u := by
  classical
  obtain ⟨j,hj,Hj⟩ := P.exists_ne_zero_forall_div_mem_integers u hu
  let w (i : Fin 3) : P.integers := ⟨u i/u j,Hj i⟩
  have hwj : w j=1 := Subtype.ext (by simpa [w] using div_self hj)
  refine ⟨(u j)⁻¹,inv_ne_zero hj,w,fun i => by simp [w,div_eq_inv_mul],?_⟩
  let ρ : P.integers →ₐ[k] P.ResidueField := IsScalarTower.toAlgHom k P.integers P.ResidueField
  let inc : P.integers →ₐ[k] F := IsScalarTower.toAlgHom k P.integers F
  by_contra! hz
  have hw (i : Fin 3) : ρ (w i) = algebraMap k P.ResidueField (A i) * ρ (w 2) := by
    have h0 := hz 2 i
    rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField]
    simpa only [hA,map_one,one_mul,map_sub,map_mul,sub_eq_zero,ρ,IsScalarTower.toAlgHom_apply,
      IsLocalRing.ResidueField.algebraMap_eq] using h0
  have h2 : ρ (w 2) ≠ 0 := fun h0 => by simpa [hwj,h0,ρ] using (hw j)
  obtain ⟨v,hv⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h2
  let X (i : Fin 3) : P.integers := w i * ↑v⁻¹
  have hx (i : Fin 3) : X i*w 2 = w i := by rw [← hv]; simp [X,mul_assoc]
  have hu' (i : Fin 3) : inc (X i) = u i/u 2 := by
    have hc := congrArg inc (hx i)
    change (X i:F)*(u 2/u j) = u i/u j at hc
    change (X i:F) = _
    field_simp [hu,hj] at hc ⊢; exact hc
  have hv' (i : Fin 3) : ρ (X i) = algebraMap k P.ResidueField (A i) := by
    have hc : ρ (X i) * ρ (w 2) = ρ (w i) := by rw [← map_mul,hx]
    exact (mul_left_inj' h2).mp (hc.trans (hw i))
  have hzero : p.aevalAeval (X 0) (X 1) = 0 := by
    apply (show Function.Injective inc from P.integers.subtype_injective); rw [aevalAeval_map,hu',hu',h,map_zero]
  have hfinal := congrArg ρ hzero
  rw [aevalAeval_map,hv',hv',map_zero] at hfinal
  apply ha
  apply (algebraMap k P.ResidueField).injective
  rw [← coe_aevalAeval_eq_evalEval, map_zero]
  change (Algebra.ofId k P.ResidueField) (p.aevalAeval (A 0) (A 1))=0
  rw [aevalAeval_map]
  exact hfinal

open scoped EuclideanGeometry

def euclRay (u : ℝ²) : V ℝ := ![u 0,u 1,1]
@[simp] theorem euclRay_last (u : ℝ²) : euclRay u 2=1 := by simp [euclRay]

/-- In the true real drawing, a tagged affine triple determines a nontrivial
secant gain in ℝˣ.  It works for *every* longitudinal linear functional, so
that no common chart is required to obtain gains. -/
theorem primary_gain (a u v : ℝ²) (h : Collinear ℝ ({u,a,v} : Set ℝ²))
    (hua : u≠a) (hva : v≠a) (huv : u≠v) : ∃ g : ℝˣ, g≠1 ∧
    (∀ t, euclRay u t - ↑g*euclRay v t = (1-(g : ℝ))*euclRay a t) ∧
    ∀ (L : ℝ² →ₗ[ℝ] ℝ), L v≠L a → (g : ℝ) = (L u-L a)/(L v-L a) := by
  have hu := h.mem_affineSpan_of_mem_of_ne (p₁:=a) (p₂:=v) (p₃:=u) (by simp) (by simp) (by simp) hva.symm
  obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
  have hn : c≠0 := by intro H; simp [H] at hc; exact hua hc.symm
  have hm : c≠1 := by intro H; simp [H] at hc; exact huv hc.symm
  refine ⟨Units.mk0 c hn, fun h1 => hm (congrArg Units.val h1), ?_, fun L hL => ?_⟩
  · have eq (j : Fin 2) : u j = (1-c)*a j + c*v j := by
      rw [← hc,AffineMap.lineMap_apply_module]; rfl
    intro t; fin_cases t <;> dsimp [euclRay] <;> first | linear_combination eq 0 | linear_combination eq 1 | ring1
  · have eq := congrArg L hc
    rw [AffineMap.lineMap_apply_module', map_add,map_smul,map_sub] at eq
    apply (eq_div_iff (sub_ne_zero.mpr hL)).mpr; exact eq_sub_of_add_eq eq

/-- Distinct finite points in particular give distinct homogeneous rays; the
witness can always be taken against their shared last coordinate. -/
theorem primary_separation {v a : ℝ²} (h : v≠a) : ∃ j, minor (euclRay a) (euclRay v) 2 j ≠ 0 := by
  by_contra! hz; apply h; ext i; fin_cases i
  · simpa [minor,euclRay,sub_eq_zero] using hz 0
  · simpa [minor,euclRay,sub_eq_zero] using hz 1

variable {X Y E : Type*}

/-- One actual finite plane drawing of the nonvisiting subfamily. It may be a
subset of a larger pattern: no validity is required on inactive edges. -/
structure Primary (X Y E : Type*) where
  edges : Finset E
  l : E → X
  r : E → Y
  a : E → ℝ²
  u : X → ℝ²
  v : Y → ℝ²
  pairs : Set.InjOn (fun e => (l e,r e)) edges
  true_line : ∀ e∈edges, Collinear ℝ ({u (l e),a e,v (r e)} : Set ℝ²)
  true_ne : ∀ e∈edges, u (l e)≠a e ∧ v (r e)≠a e ∧ u (l e)≠v (r e)

namespace Primary
noncomputable def gain (M : Primary X Y E) (e : E) : ℝˣ := by
  classical
  exact if he : e∈M.edges then (primary_gain _ _ _ (M.true_line e he) (M.true_ne e he).1 (M.true_ne e he).2.1 (M.true_ne e he).2.2).choose else 1

theorem gain_spec (M : Primary X Y E) {e : E} (he : e∈M.edges) : M.gain e ≠ 1 ∧
    (∀ j, euclRay (M.u (M.l e)) j - (M.gain e : ℝ)*euclRay (M.v (M.r e)) j = (1-(M.gain e : ℝ))*euclRay (M.a e) j) ∧
    ∀ L : ℝ² →ₗ[ℝ] ℝ, L (M.v (M.r e))≠L (M.a e) → (M.gain e : ℝ)=(L (M.u (M.l e))-L (M.a e))/(L (M.v (M.r e))-L (M.a e)) := by
  classical
  simp only [gain,dif_pos he]
  exact (primary_gain _ _ _ (M.true_line e he) (M.true_ne e he).1 (M.true_ne e he).2.1 (M.true_ne e he).2.2).choose_spec
end Primary

open Filter

variable {I R : Type*} [CommRing R] {α β ε : I → Type*}
abbrev CField (L : Ultrafilter I) := (L : Filter I).Germ ℂ

def realRays (L : Ultrafilter I) (x : I → ℝ²) (j : Fin 3) : CField L :=
  Germ.ofFun (fun n => ((euclRay (x n) j : ℝ) : ℂ))

@[simp] theorem realRays_last (L : Ultrafilter I) (x : I → ℝ²) : realRays L x 2 = 1 := by
  apply Germ.coe_eq.mpr; simp [euclRay]

noncomputable def unitsMap : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom

noncomputable def gainGerm (L : Ultrafilter I) (g : I → ℝˣ) : (CField L)ˣ :=
  Units.mk0 (Germ.ofFun (fun i => (unitsMap (g i):ℂ))) (by
    intro h; obtain ⟨i,hi⟩ := (Germ.coe_eq.mp h).exists
    exact (unitsMap (g i)).ne_zero hi)

/-- Convert the finite expressions' projective evaluation certificate (e.g.
`rowPoly.val_eq`) at a chosen copy directly to `Seeded.pcopy`/`qcopy`. -/
theorem realRays_scaled (L : Ultrafilter I) (w : I → ℝ²) (s : I → V ℂ) (q : V (CField L))
    (heval : ∀ j, q j=Germ.ofFun (fun i => s i j))
    (h : ∀ᶠ i in L, ∃ c : ℂ, c ≠ 0 ∧ ∀j, s i j=c*(euclRay (w i) j : ℂ)) :
    ∃ μ : (CField L)ˣ, ∀j, q j=μ.val*realRays L w j := by
  classical
  let μ (i : I) : ℂ := s i 2
  have hμ : ∀ᶠ i in L, μ i≠0 ∧ ∀j, s i j=μ i*(euclRay (w i) j : ℂ) := by
    filter_upwards [h] with i hi
    obtain ⟨c,hc,hs⟩ := hi
    have eq : μ i=c := by simpa [μ] using hs 2
    exact ⟨eq ▸ hc,fun j => eq ▸ hs j⟩
  have hn : (Germ.ofFun μ : CField L)≠0 := by
    intro hz; obtain ⟨i,hi,hz'⟩ := (hμ.and (Germ.coe_eq.mp hz)).exists
    exact hi.1 hz'
  refine ⟨Units.mk0 _ hn, fun j => ?_⟩
  rw [heval]
  exact Germ.coe_eq.mpr (hμ.mono fun _ hi => hi.2 j)

/-- Package the actual and generic seed evaluations after embedding the seed
field injectively into the function field. The single zero-implication can be
obtained before the function-field construction. -/
noncomputable def Spec.ofSeeds {K T F σ : Type*} [Field K] [Field T] [Field F] [Algebra K T]
    (w : σ → K) (z : σ → T) (ψ : T →+* F)
    (h : ∀ p : MvPolynomial σ K, MvPolynomial.aeval z p=0 → MvPolynomial.eval w p=0) :
    Spec (MvPolynomial σ K) F K where
  gen := ψ.comp (MvPolynomial.aeval z).toRingHom
  copy := MvPolynomial.eval w
  zeros p hp := h p (ψ.injective (hp.trans ψ.map_zero.symm))

@[simp] theorem Spec.ofSeeds_generic_C {K T F σ : Type*} [Field K] [Field T] [Field F] [Algebra K T]
    (w : σ → K) (z : σ → T) (ψ : T →+* F) (h) (a : K) :
    (Spec.ofSeeds w z ψ h).gen (MvPolynomial.C a) = ψ (algebraMap K T a) := by simp [Spec.ofSeeds]

@[simp] theorem Spec.ofSeeds_actual_C {K T F σ : Type*} [Field K] [Field T] [Field F] [Algebra K T]
    (w : σ → K) (z : σ → T) (ψ : T →+* F) (h) (a : K) :
    (Spec.ofSeeds w z ψ h).copy (MvPolynomial.C a)=a := by simp [Spec.ofSeeds]

structure Seeded (R k F : Type*) [CommRing R] [Field k] [Field F] [Algebra k F] (L : Ultrafilter I)
    (D : ∀ i, Primary (α i) (β i) (ε i)) where
  S : Spec R F (CField L)
  coeff : CField L →+* R
  κ : CField L →+* k
  generic : ∀ z, S.gen (coeff z) = algebraMap k F (κ z)
  actual : ∀ z, S.copy (coeff z) = z
  p : (∀i, α i) → V R
  q : (∀i, β i) → V R
  pcoh : ∀ x y, (∀ᶠ i in L, x i=y i) → p x=p y
  qcoh : ∀ x y, (∀ᶠ i in L, x i=y i) → q x=q y
  plin : ∀ x, LinearIndependent k (S.gen ∘ p x)
  pcopy : ∀ x, ∃ μ : (CField L)ˣ, ∀t, S.copy (p x t)=μ.val * realRays L (fun i => (D i).u (x i)) t
  qcopy : ∀ x, ∃ μ : (CField L)ˣ, ∀t, S.copy (q x t)=μ.val * realRays L (fun i => (D i).v (x i)) t

namespace Seeded
variable {L : Ultrafilter I} {D : ∀ i, Primary (α i) (β i) (ε i)} (B : Seeded R k F L D)
include B

omit B in
/-- Only active internal edges are used in the generic model. -/
abbrev Hot (L : Ultrafilter I) (D : ∀ i, Primary (α i) (β i) (ε i)) := {e : (∀i,ε i) // ∀ᶠ i in L, e i∈(D i).edges}

private def lx (e : Hot L D) (i : I) := (D i).l (e.val i)
private def ry (e : Hot L D) (i : I) := (D i).r (e.val i)
private def tag (e : Hot L D) := realRays L (fun i => (D i).a (e.val i))
private noncomputable def gh (e : Hot L D) := gainGerm L (fun i => (D i).gain (e.val i))

def genericLeft (e : Hot L D) := B.S.gen ∘ B.p (lx e)
def genericRight (e : Hot L D) := B.S.gen ∘ B.q (ry e)
def genericPivot (e : Hot L D) := B.κ ∘ tag e

private theorem reduced_p (x : ∀i,α i) (t : Fin 3) :
    B.S.copy (B.p x t)=B.S.copy (B.p x 2)*realRays L (fun i => (D i).u (x i)) t ∧ B.S.copy (B.p x 2)≠0 := by
  obtain ⟨μ,hμ⟩ := B.pcopy x
  rw [hμ t,hμ 2,realRays_last,mul_one]; exact ⟨rfl,μ.ne_zero⟩

private theorem reduced_q (x : ∀i,β i) (t : Fin 3) :
    B.S.copy (B.q x t)=B.S.copy (B.q x 2)*realRays L (fun i => (D i).v (x i)) t ∧ B.S.copy (B.q x 2)≠0 := by
  obtain ⟨μ,hμ⟩ := B.qcopy x
  rw [hμ t,hμ 2,realRays_last,mul_one]; exact ⟨rfl,μ.ne_zero⟩

omit B in
private theorem raw_spec (e : Hot L D) (j : Fin 3) : realRays L (fun i => (D i).u (lx e i)) j - (gh e).val *
      realRays L (fun i => (D i).v (ry e i)) j = (1-(gh e).val) * tag e j := by
  apply Germ.coe_eq.mpr
  filter_upwards [e.2] with i hi
  change (((euclRay _ _ : ℝ) : ℂ) - (((D i).gain (e.val i) : ℝ) : ℂ) * ((euclRay _ _ : ℝ) : ℂ)) = (1-(((D i).gain (e.val i) : ℝ) : ℂ))*((euclRay _ _ : ℝ) : ℂ)
  exact_mod_cast ((D i).gain_spec hi).2.1 j

omit B in
private theorem tags_separate (e : Hot L D) : ∃ j, realRays L (fun i => (D i).v (ry e i)) j ≠ tag e j := by
  have ex : ∀ᶠ i in L, ∃ j, euclRay ((D i).v (ry e i)) j ≠ euclRay ((D i).a (e.val i)) j := by
    filter_upwards [e.2] with i hi
    obtain ⟨j,hj⟩ := primary_separation ((D i).true_ne (e.val i) hi).2.1
    refine ⟨j,fun h => hj ?_⟩; simpa only [minor,euclRay_last,one_mul,mul_one,sub_eq_zero,ry] using h
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp ex
  refine ⟨j,fun h => ?_⟩
  obtain ⟨i,hn,he⟩ := (hj.and (Germ.coe_eq.mp h)).exists
  exact hn (Complex.ofReal_inj.mp he)

omit B in
private theorem scale_eqn {K : Type*} [Field K] (a b g x y t : K) (hb : b ≠ 0) (h : x-g*y=(1-g)*t) :
    a*x-(a/b*g)*(b*y)=(a*(1-g))*t := by
  field_simp [hb]; linear_combination a*h

/-- Direct input-output theorem for the nonvisiting branch on a seeded family
of actual finite pictures. No function-field/lift labelling, fraction charts,
pointwise valuations, real specialization, or unary-switch certificates need
be supplied by the caller. -/
theorem nonvisiting_flat [∀ i, Nonempty (ε i)] [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdet : ∀ e : Hot L D, det3 (algebraMap k F ∘ B.genericPivot e) (B.genericLeft e) (B.genericRight e) = 0)
    (hm : ∀ e : Hot L D, ∀ Q ∈ ({B.genericLeft e, B.genericRight e} : Set (V F)),
      ∃ d, ∃ f : MvPolynomial (Fin 3) k, f.IsHomogeneous d ∧ f.eval₂ (algebraMap k F) Q=0 ∧
        MvPolynomial.eval (B.genericPivot e) f ≠ 0) :
    ∀ᶠ i in L, ∃ (a : α i → ℝˣ) (b : β i → ℝˣ) (T : Finset (ε i)), T ⊆ (D i).edges ∧
      (D i).edges.card^2 ≤ 3*((D i).edges.image (D i).l).card*((D i).edges.image (D i).r).card*T.card ∧
      ∀e∈T, (D i).gain e=a ((D i).l e)*b ((D i).r e) := by
  classical
  let A := Set.range B.p; let C := Set.range B.q
  let p (e : Hot L D) : A := ⟨B.p (lx e),lx e,rfl⟩
  let q (e : Hot L D) : C := ⟨B.q (ry e),ry e,rfl⟩
  let α' (x : A) : (CField L)ˣ := Units.mk0 (B.S.copy (x.val 2)) (by
    obtain ⟨a,ha⟩ := x.2; rw [← ha]; exact (B.reduced_p a 2).2)
  let β' (x : C) : (CField L)ˣ := Units.mk0 (B.S.copy (x.val 2)) (by
    obtain ⟨a,ha⟩ := x.2; rw [← ha]; exact (B.reduced_q a 2).2)
  let M : Motion R k F (CField L) A C (Hot L D) := {
    spec:=B.S, left := p, right := q, u:=Subtype.val, v:=Subtype.val,
    a := fun e => B.coeff ∘ tag e, pivot := B.genericPivot, constant := fun e j => B.generic _,
    incident := by
      intro e; have eq : B.S.gen ∘ (B.coeff ∘ tag e) = algebraMap k F ∘ B.genericPivot e := funext fun j => B.generic _
      rw [eq]; exact hdet e,
    nonlinear := by rintro ⟨_,a,rfl⟩; exact B.plin a,
    missing := by
      intro e P
      have hM (Q : V F) (hQ : Q∈({B.genericLeft e, B.genericRight e} : Set (V F))) (hn : Q 2≠0) : Miss P (B.genericPivot e) Q := by
        obtain ⟨d,f,hf,hq,hv⟩ := hm e Q hQ
        exact miss_of_equation P ⟨2,hn⟩ hf hq hv
      exact ⟨hM (B.genericLeft e) (by simp) (fun H => (B.reduced_p (lx e) 2).2 (B.S.zeros _ H)),
        hM (B.genericRight e) (by simp) (fun H => (B.reduced_q (ry e) 2).2 (B.S.zeros _ H))⟩,
    g := gh, leftScale := α', rightScale := β',
    realized := by
      intro e; refine ⟨(α' (p e) : CField L)*(1-(gh e).val),fun t => ?_⟩
      simp only [Units.val_mul,Units.val_div_eq_div_val,Function.comp_apply,B.actual]
      change B.S.copy (B.p (lx e) t) - _ * B.S.copy (B.q (ry e) t) = _
      rw [(B.reduced_p ..).1,(B.reduced_q ..).1]
      exact scale_eqn _ _ _ _ _ _ (β' (q e)).ne_zero (raw_spec e t),
    separated := by
      intro e; obtain ⟨j,hj⟩ := tags_separate e
      refine ⟨2,j,?_⟩
      simp only [minor,map_sub,map_mul,Function.comp_apply,B.actual]
      change tag e 2*B.S.copy (B.q (ry e) j) - tag e j*B.S.copy (B.q (ry e) 2) ≠ 0
      rw [show tag e 2=1 from realRays_last ..,one_mul,sub_ne_zero,(B.reduced_q (ry e) j).1,mul_comm (tag e j)]
      exact fun H => hj (mul_left_cancel₀ (B.reduced_q _ 2).2 H) }
  exact M.round_subgroup L hF hex unitsMap (Units.map_injective Complex.ofRealHom.injective)
    (fun i => (D i).edges) (fun i => (D i).l) (fun i => (D i).r) (fun i => (D i).gain)
    (fun z hz => ⟨z,hz⟩) (fun a b _ _ h => Subtype.ext (B.pcoh _ _ h))
    (fun a b _ _ h => Subtype.ext (B.qcoh _ _ h)) (fun _ _ => rfl) (Eventually.of_forall fun i => (D i).pairs)

end Seeded
end Erdos101.ForkSpec22
#print axioms Erdos101.ForkSpec22.miss_of_bi
#print axioms Erdos101.ForkSpec22.primary_gain
#print axioms Erdos101.ForkSpec22.Seeded.nonvisiting_flat
