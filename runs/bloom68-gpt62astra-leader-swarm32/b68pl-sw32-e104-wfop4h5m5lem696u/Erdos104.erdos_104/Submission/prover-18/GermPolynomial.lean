import Submission.SafeSheetFamily

/-!
# Specializing finite polynomial data through field-to-germ maps

Representatives of a meromorphic function field do not in general give a
ring homomorphism to the fiber at any prescribed ordinary time. We instead
specialize each finite polynomial coefficient list and work with a homomorphism
into *germs of polynomials*. Each fixed identity then holds in all ordinary
fibers on a common sufficiently small punctured neighborhood.
-/

noncomputable section
namespace Erdos104.GermPolynomial
open Filter Polynomial
open scoped Polynomial Topology

variable {ι K R S : Type*} {l : Filter ι} [CommRing K] [CommRing R] [CommRing S]

/-- A pointwise family of ring maps acts on the corresponding germs. -/
def post (f : ι → R →+* S) : Germ l R →+* Germ l S where
  toFun := Germ.map' (fun g t => f t (g t)) fun _ _ h => h.mono fun t ht => congrArg (f t) ht
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun t => map_one (f t))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun t => map_zero (f t))
  map_mul' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun t => map_mul (f t) (a t) (b t))
  map_add' x y := Germ.inductionOn₂ x y fun a b => Germ.coe_eq.mpr
    (Eventually.of_forall fun t => map_add (f t) (a t) (b t))

@[simp] theorem post_apply (f : ι → R →+* S) (g : ι→R) :
    post (l:=l) f (Germ.ofFun g) = Germ.ofFun (fun t => f t (g t)) := rfl

/-- A ring map to germs, with a preferred ordinary representative for
individual values. The reps need NOT be ring maps at any ordinary `t`. -/
structure Lift (l : Filter ι) (K R : Type*) [CommRing K] [CommRing R] where
  hom : K →+* Germ l R
  rep : K → ι → R
  mk_rep : ∀ a, Germ.ofFun (rep a) = hom a

namespace Lift
variable (F : Lift l K R)

theorem zero : F.rep 0 =ᶠ[l] fun _ => 0 := Germ.coe_eq.mp ((F.mk_rep 0).trans (map_zero _))
theorem one : F.rep 1 =ᶠ[l] fun _ => 1 := Germ.coe_eq.mp ((F.mk_rep 1).trans (map_one _))
theorem natCast (n : ℕ) : F.rep n =ᶠ[l] fun _ => n := Germ.coe_eq.mp ((F.mk_rep n).trans (map_natCast ..))
theorem add (a b : K) : F.rep (a+b) =ᶠ[l] fun t => F.rep a t + F.rep b t :=
  Germ.coe_eq.mp (by change Germ.ofFun (F.rep (a+b)) = Germ.ofFun (F.rep a) + Germ.ofFun (F.rep b); simp only [F.mk_rep,map_add])
theorem mul (a b : K) : F.rep (a*b) =ᶠ[l] fun t => F.rep a t * F.rep b t :=
  Germ.coe_eq.mp (by change Germ.ofFun (F.rep (a*b)) = Germ.ofFun (F.rep a) * Germ.ofFun (F.rep b); simp only [F.mk_rep,map_mul])

def polys (p : K[X]) (t : ι) : R[X] := p.sum fun i a => monomial i (F.rep a t)

def polyHom : K[X] →+* Germ l R[X] :=
  eval₂RingHom ((post (fun _ => C)).comp F.hom) (Germ.const X)

theorem polyHom_C (a : K) : F.polyHom (C a) = post (fun _ => C) (F.hom a) :=
  eval₂_C _ _

theorem polyHom_X : F.polyHom X = Germ.const X := eval₂_X _ _

/-- Lift a coefficient presentation to polynomials, preserving all finite
ring identities at the level of germs. -/
def polynomial : Lift l K[X] R[X] where
  hom := F.polyHom
  rep := F.polys
  mk_rep p := by
    classical
    change (Germ.coeRingHom l) (F.polys p) = _
    have hfun : F.polys p = ∑ i ∈ p.support, fun t => monomial i (F.rep (p.coeff i) t) :=
      funext fun t => by simp [polys,Polynomial.sum,Finset.sum_apply]
    rw [hfun,map_sum,congrArg F.polyHom p.as_sum_support,map_sum]
    apply Finset.sum_congr rfl; intro i hi
    have H := eval₂_monomial ((post (l:=l) (fun _ => C)).comp F.hom) (Germ.const (X : R[X])) (n:=i) (r:=p.coeff i)
    change _ = eval₂ _ _ _
    rw [H,RingHom.comp_apply,← F.mk_rep,post_apply]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun t => (C_mul_X_pow_eq_monomial).symm)

theorem polynomial_C (a : K) : F.polynomial.rep (C a) =ᶠ[l] fun t => C (F.rep a t) := by
  apply Germ.coe_eq.mp; rw [F.polynomial.mk_rep]; change F.polyHom _ = _
  rw [F.polyHom_C,← F.mk_rep]; rfl

theorem coeff (p : K[X]) (i : ℕ) (t : ι) :
    (F.polynomial.rep p t).coeff i = if i ∈ p.support then F.rep (p.coeff i) t else 0 := by
  classical
  change (p.sum fun j a => monomial j (F.rep a t)).coeff i = _
  rw [Polynomial.coeff_sum i]; simp only [Polynomial.sum,coeff_monomial,Finset.sum_ite_eq']

theorem coeff_eventually (p : K[X]) (i : ℕ) : (fun t => (F.polynomial.rep p t).coeff i) =ᶠ[l] F.rep (p.coeff i) := by
  by_cases h : i ∈ p.support
  · exact Eventually.of_forall fun t => by simp only [F.coeff p i t,if_pos h]
  · have hi : p.coeff i = 0 := Polynomial.notMem_support_iff.mp h
    filter_upwards [F.zero] with t ht; rw [F.coeff p i t,if_neg h,hi,ht]

theorem natDegree_le (p : K[X]) (t : ι) : (F.polynomial.rep p t).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
  rw [F.coeff,if_neg]; exact notMem_support_iff.mpr (coeff_eq_zero_of_natDegree_lt hi)

/-- At a finite list of evaluation coordinates: no coefficient denominator
regularity hypotheses beyond the map to germs. -/
theorem eval (p : K[X]) (x : K) : (fun t => (F.polynomial.rep p t).eval (F.rep x t)) =ᶠ[l] F.rep (p.eval x) := by
  let H := post (l:=l) (fun t => evalRingHom (F.rep x t))
  have eq : H.comp F.polyHom = F.hom.comp (evalRingHom x) := by
    apply Polynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply,coe_evalRingHom,eval_C,F.polyHom_C,← F.mk_rep,post_apply]
      change Germ.ofFun (fun t => (C (F.rep a t)).eval (F.rep x t)) = _; simp
    · simp only [RingHom.comp_apply,F.polyHom_X,coe_evalRingHom,eval_X,← F.mk_rep]
      change Germ.ofFun (fun t => Polynomial.eval (F.rep x t) X) = _; simp
  apply Germ.coe_eq.mp
  change H (Germ.ofFun (F.polynomial.rep p)) = _
  rw [F.polynomial.mk_rep,F.mk_rep]
  exact DFunLike.congr_fun eq p

/-- A bounded-degree coefficientwise identity is an eventual *polynomial*
identity, uniform simultaneously in every evaluation coordinate. -/
theorem ext {A B : ι → R[X]} (d : ℕ) (hA : ∀ t, (A t).natDegree ≤ d) (hB : ∀ t, (B t).natDegree ≤ d)
    (eq : ∀ i ≤ d, ∀ᶠ t in l, (A t).coeff i = (B t).coeff i) : A =ᶠ[l] B := by
  filter_upwards [(eventually_all (ι:=Fin (d+1))).mpr fun i => eq i (by omega)] with t ht
  ext i; by_cases h : i ≤ d
  · exact ht ⟨i,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((hA t).trans_lt (lt_of_not_ge h)),
      coeff_eq_zero_of_natDegree_lt ((hB t).trans_lt (lt_of_not_ge h))]

theorem derivative (p : K[X]) : F.polynomial.rep p.derivative =ᶠ[l] fun t => (F.polynomial.rep p t).derivative := by
  apply ext p.natDegree
  · exact fun t => (F.natDegree_le _ _).trans ((natDegree_derivative_le _).trans (Nat.sub_le ..))
  · exact fun t => (natDegree_derivative_le _).trans ((Nat.sub_le ..).trans (F.natDegree_le ..))
  · intro i _
    have h := F.coeff_eventually p.derivative i
    simp only [coeff_derivative,← Nat.cast_succ] at h
    filter_upwards [h,F.coeff_eventually p (i+1),F.mul (p.coeff (i+1)) ((i+1:ℕ):K),F.natCast (i+1)] with t h1 h2 h3 h4
    simpa only [coeff_derivative,← Nat.cast_succ,h2,h3,h4] using h1

/-- Every nonzero coefficient may be used as a usual nonzero coefficient
after shrinking. This is automatic for scalar fields and passes to polys. -/
def Regular := ∀ a : K, a ≠ 0 → ∀ᶠ t in l, F.rep a t ≠ 0

theorem Regular.polys (h : F.Regular) : F.polynomial.Regular := by
  intro p hp
  filter_upwards [h p.leadingCoeff (leadingCoeff_ne_zero.mpr hp),F.coeff_eventually p p.natDegree] with t hl hc hz
  apply hl; change (F.rep (p.coeff p.natDegree) t) = 0
  rw [← hc,hz,coeff_zero]

theorem natDegree (h : F.Regular) (p : K[X]) : ∀ᶠ t in l, (F.polynomial.rep p t).natDegree = p.natDegree := by
  by_cases hz : p = 0
  · subst p; exact Eventually.of_forall fun t => le_antisymm (F.natDegree_le ..) (by simp)
  filter_upwards [h p.leadingCoeff (leadingCoeff_ne_zero.mpr hz),F.coeff_eventually p p.natDegree] with t hl hc
  exact natDegree_eq_of_le_of_coeff_ne_zero (F.natDegree_le ..) (hc ▸ hl)

theorem leadingCoeff (h : F.Regular) (p : K[X]) : (fun t => (F.polynomial.rep p t).leadingCoeff) =ᶠ[l] F.rep p.leadingCoeff := by
  filter_upwards [F.natDegree h p,F.coeff_eventually p p.natDegree] with t hd hc
  simpa only [Polynomial.leadingCoeff,hd] using hc

theorem evalEval (p : K[X][X]) (w u : K) :
    (fun t => (F.polynomial.polynomial.rep p t).evalEval (F.rep w t) (F.rep u t)) =ᶠ[l] F.rep (p.evalEval w u) := by
  let H := post (l:=l) (fun t => evalEvalRingHom (F.rep w t) (F.rep u t))
  have eq : H.comp F.polynomial.polyHom = F.hom.comp (evalEvalRingHom w u) := by
    apply Polynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply,F.polynomial.polyHom_C,← F.polynomial.mk_rep,post_apply]
      rw [← F.mk_rep]; apply Germ.coe_eq.mpr
      simpa only [coe_evalRingHom,eval_C,coe_evalEvalRingHom,evalEval_C] using F.eval a w
    · simp only [RingHom.comp_apply,F.polynomial.polyHom_X,← F.mk_rep]
      change Germ.ofFun (fun t => Polynomial.evalEval (F.rep w t) (F.rep u t) X) = _; simp
  apply Germ.coe_eq.mp
  change H (Germ.ofFun (F.polynomial.polynomial.rep p)) = _
  rw [F.polynomial.polynomial.mk_rep,F.mk_rep]
  exact DFunLike.congr_fun eq p

theorem identity {a b c d e : K} (h : a*b+c*d=e) :
    ∀ᶠ t in l, F.rep a t*F.rep b t+F.rep c t*F.rep d t = F.rep e t := by
  filter_upwards [F.mul a b,F.mul c d,F.add (a*b) (c*d)] with t hab hcd hsum
  rw [← hab,← hcd,← hsum,h]

/-- Any other ordinary representative constructed coefficientwise (possibly
using a different degree box) is eventually the very same polynomial. -/
theorem compatible (p : K[X]) {d : ℕ} (Q : ι→R[X]) (bound : ∀ᶠ t in l, (Q t).natDegree ≤ d)
    (hq : ∀ j, (fun t => (Q t).coeff j) =ᶠ[l] F.rep (p.coeff j)) : Q =ᶠ[l] F.polynomial.rep p := by
  let n := max d p.natDegree
  have ht := (eventually_all (ι:=Fin (n+1))).mpr fun j => (hq j).trans (F.coeff_eventually p j).symm
  filter_upwards [ht,bound] with t he hb
  ext i; by_cases h : i ≤ n
  · exact he ⟨i,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((hb.trans (le_max_left ..)).trans_lt (lt_of_not_ge h)),
      coeff_eq_zero_of_natDegree_lt (((F.natDegree_le ..).trans (le_max_right ..)).trans_lt (lt_of_not_ge h))]

def precomp (f : S →+* K) : Lift l S R where
  hom := F.hom.comp f
  rep a := F.rep (f a)
  mk_rep a := F.mk_rep (f a)

/-- If the generic scalar field is extended to split the exceptional
polynomial, its two univariate ordinary presentations agree exactly. -/
theorem precomp_polynomial (f : S →+* K) (hf : Function.Injective f) (p : S[X]) (t : ι) :
    (F.precomp f).polynomial.rep p t = F.polynomial.rep (p.map f) t := by
  ext i
  simp only [Lift.coeff,Polynomial.support_map_of_injective p hf,coeff_map,precomp]

theorem linear (a : K) : F.polynomial.rep (X-C a) =ᶠ[l] fun t => X-C (F.rep a t) := by
  apply Germ.coe_eq.mp
  rw [F.polynomial.mk_rep]; change F.polyHom (X-C a) = _
  rw [map_sub,F.polyHom_X,F.polyHom_C,← F.mk_rep]; rfl

theorem prod_linear (m : Multiset K) : F.polynomial.rep (m.map fun a => X-C a).prod =ᶠ[l]
    fun t => (m.map fun a => X-C (F.rep a t)).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero,Multiset.prod_zero] using F.polynomial.one
  | cons a m ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    filter_upwards [F.polynomial.mul (X-C a) (m.map fun b => X-C b).prod,F.linear a,ih] with t hm hs hi
    rw [hm,hs,hi]

theorem split [IsDomain K] (p : K[X]) (hp : p.Splits) :
    ∀ᶠ t in l, ∀ w, (F.polynomial.rep p t).eval w = F.rep p.leadingCoeff t * (p.roots.map fun a => w-F.rep a t).prod := by
  filter_upwards [F.polynomial.mul (C p.leadingCoeff) (p.roots.map fun a => X-C a).prod,
    F.polynomial_C p.leadingCoeff,F.prod_linear p.roots] with t hm hc hr w
  rw [← hp.eq_prod_roots,hc,hr] at hm
  simp [hm,eval_multiset_prod]

end Lift

section Field
variable {k k' : Type*} [Field k] [Field k']

open SlopeCertificate

theorem Lift.field_regular (F : Lift l k R) [Nontrivial R] : F.Regular := by
  intro a ha; filter_upwards [F.mul a a⁻¹,F.one] with t h h1
  rw [mul_inv_cancel₀ ha,h1] at h; exact left_ne_zero_of_mul (h ▸ one_ne_zero)

private theorem dx_le {L : Type*} [Field L] (P : L[X][X]) : (dx P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_dx,coeff_eq_zero_of_natDegree_lt hi,map_zero]

theorem Lift.dx (F : Lift l k k') (P : k[X][X]) :
    F.polynomial.polynomial.rep (SlopeCertificate.dx P) =ᶠ[l] fun t => SlopeCertificate.dx (F.polynomial.polynomial.rep P t) := by
  apply Lift.ext P.natDegree
  · exact fun t => (F.polynomial.natDegree_le ..).trans (dx_le P)
  · exact fun t => (dx_le _).trans (F.polynomial.natDegree_le ..)
  · intro i _
    have h := F.polynomial.coeff_eventually (SlopeCertificate.dx P) i
    rw [coeff_dx] at h
    filter_upwards [h,F.derivative (P.coeff i),F.polynomial.coeff_eventually P i] with t h1 h2 h3
    simp only [coeff_dx,h1,h2,h3]

private abbrev near := 𝓝[≠] (0:ℂ)

theorem Lift.family (F : Lift near k ℂ) (mer : ∀ a, MeromorphicAt (F.rep a) 0)
    (P : k[X][X]) {d : ℕ} (hp : P.natDegree ≤ d) (hw : wdeg P ≤ d) :
    SafeSheetFamily.Family (F.polynomial.polynomial.rep P) d := by
  constructor
  · filter_upwards with t
    refine ⟨(F.polynomial.natDegree_le ..).trans hp,?_⟩
    intro i; rw [F.polynomial.coeff]; split_ifs
    · exact (F.natDegree_le ..).trans ((coeff_deg ..).trans hw)
    · simp
  · intro i j
    have h := ((F.polynomial.coeff_eventually P i).fun_comp fun p => p.coeff j).trans (F.coeff_eventually (P.coeff i) j)
    exact (mer _).congr h.symm

private theorem family_congr {P Q : ℂ→ℂ[X][X]} {d : ℕ} (hp : SafeSheetFamily.Family P d) (eq : P =ᶠ[near] Q) :
    SafeSheetFamily.Family Q d := by
  constructor
  · filter_upwards [hp.box,eq] with t ht he; simpa only [← he] using ht
  · intro i j; exact (hp.mero i j).congr (eq.fun_comp fun p => (p.coeff i).coeff j)

/-- Generic Bézout identities force ordinary certificates simultaneously for
ALL ordinary evaluation coordinates. The coefficient bound here is not a
counting constant; it may depend arbitrarily on the generic polynomial. -/
theorem Lift.certified (F : Lift near k ℂ) (mer : ∀ a, MeromorphicAt (F.rep a) 0)
    {P : k[X][X]} (hu : P.natDegree ≠ 0) :
    ∃ (B V : ℂ→ℂ[X][X]) (M : ℂ→ℂ[X]) (d : ℕ),
      SafeSheetFamily.Family (F.polynomial.polynomial.rep P) d ∧ SafeSheetFamily.Family B d ∧
      SafeSheetFamily.Family V d ∧ SafeSheetFamily.Family (fun t => C (M t)) d ∧
      (∀ᶠ t in near, F.polynomial.rep (exception P) t = (F.polynomial.polynomial.rep P t).leadingCoeff*M t) ∧
      (∀ᶠ t in near, ∀ w u, (F.polynomial.polynomial.rep P t).evalEval w u = 0 →
        (SlopeCertificate.dx (F.polynomial.polynomial.rep P t)).evalEval w u*(B t).evalEval w u = (F.polynomial.rep (exception P) t).eval w ∧
        (F.polynomial.polynomial.rep P t).derivative.evalEval w u*(V t).evalEval w u = (F.polynomial.rep (exception P) t).eval w) := by
  classical
  let L := P.resultant P.derivative * P.resultant (SlopeCertificate.dx P)
  obtain ⟨A,B,D,V,hx,hy⟩ := certificates hu
  let bank : Finset k[X][X] := {P,B,V,C L}
  let d := bank.sup fun q => max q.natDegree (wdeg q)
  have fit (q) (h : q ∈ bank) := Finset.le_sup (f := fun z : k[X][X] => max z.natDegree (wdeg z)) h
  have fam q (h : q ∈ bank) := F.family mer q ((le_max_left ..).trans (fit q h)) ((le_max_right ..).trans (fit q h))
  refine ⟨F.polynomial.polynomial.rep B,F.polynomial.polynomial.rep V,F.polynomial.rep L,d,
    fam P (by simp [bank]),fam B (by simp [bank]),fam V (by simp [bank]),
    family_congr (fam (C L) (by simp [bank])) (F.polynomial.polynomial_C L),?_,?_⟩
  · have he : exception P = P.leadingCoeff*L := by simp [exception,L,mul_assoc]
    filter_upwards [F.polynomial.mul P.leadingCoeff L, F.polynomial.leadingCoeff (F.field_regular.polys _) P] with t hm hl
    rw [he,hm,hl]
  · filter_upwards [F.polynomial.polynomial.identity hx,F.polynomial.polynomial.identity hy,
      F.polynomial.polynomial_C (exception P),F.dx P,F.polynomial.derivative P] with t h1 h2 hC hW hU w u hp
    rw [hC,hW] at h1; rw [hC,hU] at h2
    exact ⟨by simpa [hp,evalEval_C] using congrArg (Polynomial.evalEval w u) h1,
      by simpa [hp,evalEval_C] using congrArg (Polynomial.evalEval w u) h2⟩

/-- At a normalized branch, `du/dw=dy/dx` because the scales in the two
coordinates are equal. A denominator-free implicit differentiation formula,
valid for every branch including any possible choice through a marked site. -/
theorem framed_tangent {Q : ℂ[X][X]} {S : Finset (ℂ→ℂ)} {D : Set ℂ} (op : IsOpen D)
    {α β θ t : ℂ} {N : ℕ} (hn : θ ≠ 0) (hS : SafeSheetFamily.FramedSheets Q S D α β θ (t:=t) N)
    {g : ℂ→ℂ} (hg : g∈S) {x : ℂ} (hx : x∈D) :
    (SlopeCertificate.dx Q).evalEval (α+θ*x) (β+θ*g x) + Q.derivative.evalEval (α+θ*x) (β+θ*g x)*deriv g x = 0 := by
  let w := α+θ*x
  let A (v : ℂ) := (v-α)/θ
  have Ax : A w = x := by dsimp [w,A]; field_simp; ring
  let G (v : ℂ) := β+θ*g (A v)
  have gd := ((hS.1 g hg).1 x hx).differentiableAt (op.mem_nhds hx)
  have Ad : HasDerivAt A (1/θ) w := ((hasDerivAt_id w).sub_const α).div_const θ
  have Gd : HasDerivAt G (deriv g x) w := by
    convert ((gd.hasDerivAt.comp_of_eq w Ad Ax.symm).const_mul θ).const_add β using 1 <;> first | rfl | field_simp
  have mem : ∀ᶠ v in 𝓝 w, A v ∈ D := Ad.continuousAt.preimage_mem_nhds (op.mem_nhds (Ax ▸ hx))
  have idn (v) : α+θ*A v = v := by dsimp [A]; field_simp; ring
  have hz : HasDerivAt (fun v => Q.evalEval v (G v)) 0 w := (hasDerivAt_const w 0).congr_of_eventuallyEq (by
    filter_upwards [mem] with v hv
    simpa only [idn] using ((hS.1 g hg).2 _ hv).1)
  have zero := (AlgebraicSheets.hasDerivAt_comp_evalEval Q Gd).unique hz
  simpa only [G,Ax,eval_dx] using zero

/-- Finite marked evaluations and all incident sheet slopes, with no choice
of labels consistent across times. -/
def Trace (S : Finset (ℂ→ℂ)) (D : Set ℂ) (α β θ w u z : ℂ) : Prop :=
  ∀ x∈D, α+θ*x=w → (∃ g∈S, β+θ*g x=u) ∧ (∀ g∈S, β+θ*g x=u → deriv g x = z)

theorem Lift.trace (F : Lift near k ℂ) {P : k[X][X]} {w u z : k}
    (hit : P.evalEval w u = 0) (sep : P.derivative.evalEval w u ≠ 0)
    (slope : (SlopeCertificate.dx P).evalEval w u + P.derivative.evalEval w u*z=0) :
    ∀ᶠ t in near, ∀ {S D α β θ N}, IsOpen D → θ ≠ 0 →
      SafeSheetFamily.FramedSheets (F.polynomial.polynomial.rep P t) S D α β θ (t:=t) N →
      Trace S D α β θ (F.rep w t) (F.rep u t) (F.rep z t) := by
  let H := F.polynomial.polynomial.rep P
  let b := P.derivative.evalEval w u
  let a := (SlopeCertificate.dx P).evalEval w u
  filter_upwards [F.evalEval P w u,F.evalEval (SlopeCertificate.dx P) w u,F.evalEval P.derivative w u,
      F.dx P,F.polynomial.derivative P,F.add a (b*z),F.mul b z,F.field_regular _ sep,F.zero] with t h0 hx hy hd hd' ha hb hne hzero
  rw [hit,hzero] at h0
  rw [hd] at hx; rw [hd'] at hy
  change F.rep (a+b*z) t = _ at ha
  rw [slope,hzero,hb] at ha
  intro S D α β θ N hD hθ hs x hm ex
  have yu : β+θ*((F.rep u t-β)/θ) = F.rep u t := by field_simp; ring
  obtain ⟨g,hg,he⟩ := hs.2 x hm ((F.rep u t-β)/θ) (by rwa [ex,yu])
  refine ⟨⟨g,hg,by rwa [he]⟩,?_⟩; intro f hf ef
  have tt := framed_tangent hD hθ hs hf hm
  rw [ex,ef,hx,hy] at tt
  change F.rep a t + F.rep b t * deriv f x = 0 at tt
  apply mul_left_cancel₀ (a:=F.rep b t) hne
  linear_combination tt + ha

/-- The combined output for one generic polynomial and any finite marked
sites. Neither ordinary irreducibility, exact degree preservation, Bézout
identities, nor consistent ordinary sheet labels are assumptions. -/
theorem Lift.marked_affine (F : Lift near k ℂ) (mer : ∀ a, MeromorphicAt (F.rep a) 0)
    {P : k[X][X]} (hu : P.natDegree ≠ 0) {J : Type*} (sites : Finset J) (w u z : J→k)
    (mark : ∀ j∈sites, P.evalEval (w j) (u j) = 0 ∧ P.derivative.evalEval (w j) (u j) ≠ 0 ∧
      (SlopeCertificate.dx P).evalEval (w j) (u j) + P.derivative.evalEval (w j) (u j)*z j = 0)
    {α θ : ℂ→ℂ} (β : ℂ→ℂ) (ha : MeromorphicAt α 0) (hθ : MeromorphicAt θ 0)
    (θ0 : ∀ᶠ t in near, θ t ≠ 0) (o : ℂ) {r : ℝ} (hr : 0<r) {n : ℤ}
    (lower : ∀ᶠ t in near, ∀ x∈Metric.ball o r, ‖t‖^n ≤ ‖(F.polynomial.rep (exception P) t).eval (α t+θ t*x)‖) :
    ∃ N : ℕ, ∀ᶠ t in near, ∃ S : Finset (ℂ→ℂ), S.card ≤ P.natDegree ∧
      SafeSheetFamily.FramedSheets (F.polynomial.polynomial.rep P t) S (Metric.ball o r) (α t) (β t) (θ t) (t:=t) N ∧
      ∀ j∈sites, Trace S (Metric.ball o r) (α t) (β t) (θ t) (F.rep (w j) t) (F.rep (u j) t) (F.rep (z j) t) := by
  obtain ⟨B,V,M,d,hP,hB,hV,hM,lc,cert⟩ := F.certified mer hu
  obtain ⟨N,h⟩ := SafeSheetFamily.affine_safe_sheets hP hB hV hM β ha hθ θ0 o hr lc cert lower
  have ht := (eventually_all_finset sites).mpr fun i hi => F.trace (mark i hi).1 (mark i hi).2.1 (mark i hi).2.2
  refine ⟨N,?_⟩; filter_upwards [h,ht,θ0] with t hs hh hn
  obtain ⟨S,ns,good⟩ := hs
  exact ⟨S,ns.trans (F.polynomial.natDegree_le ..),good,fun i hi => hh i hi Metric.isOpen_ball hn good⟩

end Field
end Erdos104.GermPolynomial
