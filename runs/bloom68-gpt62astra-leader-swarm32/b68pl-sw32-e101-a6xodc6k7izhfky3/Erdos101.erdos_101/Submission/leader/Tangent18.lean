import FormalConjecturesUtil

/-! Generic ordinary tangents to a nonlinear plane curve: differentiation of its line section. -/

noncomputable section

namespace Erdos101.Tangent18

open Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Bivariate polynomial in `Y` with polynomial coefficients in `X`. -/
abbrev Bi (k : Type*) [Semiring k] := Polynomial (Polynomial k)

/-- Fiber polynomial in the vertical coordinate. -/
def fiber (f : Bi k) (u : L) : L[X] := f.map (aeval u).toRingHom

def point (f : Bi k) (u v : L) : L := (fiber f u).eval v

/-- Polynomial in the horizontal coordinate of a point on a nonvertical line. -/
def slice (f : Bi k) (m b : L) : L[X] :=
  f.eval₂ (mapRingHom (algebraMap k L)) (C m*X+C b)

@[simp] lemma slice_add (f g : Bi k) (m b : L) :
    slice (f+g) m b = slice f m b + slice g m b := by simp [slice]
@[simp] lemma slice_mul (f g : Bi k) (m b : L) :
    slice (f*g) m b = slice f m b * slice g m b := by simp [slice]
@[simp] lemma slice_X (m b : L) : slice (X : Bi k) m b = C m*X + C b := by simp [slice]
@[simp] lemma slice_C (p : k[X]) (m b : L) : slice (C p) m b = p.map (algebraMap k L) := by simp [slice]
@[simp] lemma slice_one (m b : L) : slice (1 : Bi k) m b = 1 := by simp [slice]
@[simp] lemma slice_zero (m b : L) : slice (0 : Bi k) m b = 0 := by simp [slice]

lemma eval_slice (f : Bi k) (m b u : L) : (slice f m b).eval u = point f u (m*u+b) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [point, fiber] at *; simp [hp,hq]
  | monomial n c => simp [slice,point,fiber,aeval_def]

/-- The coefficient differential on a polynomial over the function field. The variable
is held fixed. This derivation commutes with the formal derivative in the variable. -/
def coDer (D : Derivation k L L) : Derivation k L[X] L[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] lemma coDer_coeff (D : Derivation k L L) (f : L[X]) (n : ℕ) :
    (coDer D f).coeff n = D (f.coeff n) := rfl

lemma coDer_derivative (D : Derivation k L L) (f : L[X]) :
    coDer D f.derivative = (coDer D f).derivative := by
  ext n
  simp [coeff_derivative, Derivation.leibniz, D.map_natCast,smul_eq_mul]
  ring

lemma coDer_map (D : Derivation k L L) (c : k[X]) : coDer D (c.map (algebraMap k L))=0 := by
  ext n; simp [D.map_algebraMap]

lemma coDer_C (D : Derivation k L L) (c : L) : coDer D (C c) = C (D c) := by
  ext n; simp [coeff_C,apply_ite D]

lemma coDer_X (D : Derivation k L L) : coDer D (X : L[X]) = 0 := by
  ext n; simp [coeff_X,apply_ite D,D.map_one_eq_zero]

lemma deriv_eval (D : Derivation k L L) (p : L[X]) (u : L) :
    D (p.eval u) = (coDer D p).eval u + p.derivative.eval u * D u := by
  induction p using Polynomial.induction_on with
  | C r => simp [coDer_C]
  | add p q hp hq => simp [hp,hq]; ring
  | monomial n r ih =>
    rw [pow_succ,←mul_assoc]
    generalize C r * X^n = g at ih ⊢
    simp [Derivation.leibniz,coDer_X,smul_eq_mul,ih,derivative_mul]; ring

lemma coDer_slice (D : Derivation k L L) (f : Bi k) (m b : L) :
    coDer D (slice f m b) = (C (D m)*X+C (D b)) * slice f.derivative m b := by
  induction f using Polynomial.induction_on with
  | C r => simp [coDer_map]
  | add p q hp hq => simp [hp,hq,mul_add]
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc]
    generalize C r * X^n = g at ih ⊢
    rw [slice_mul,derivative_mul,slice_add,slice_mul,derivative_X,mul_one]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,slice_X,map_add,Derivation.leibniz,
        coDer_C,coDer_C,coDer_X,smul_eq_mul,smul_eq_mul]
    simp; ring

/-- The generic vertical fiber over the rational function field. -/
def genericFiber (f : Bi k) : (FractionRing k[X])[X] := f.map (algebraMap _ _)

lemma fiber_separable {f : Bi k} (hs : (genericFiber f).Separable) {u : L}
    (hu : Transcendental k u) : (fiber f u).Separable := by
  let h : Function.Injective (aeval u : k[X] →ₐ[k] L) := transcendental_iff_injective.mp hu
  let g : FractionRing k[X] →+* L := IsFractionRing.lift (g := (aeval u : k[X] →ₐ[k] L).toRingHom) h
  have hg : g.comp (algebraMap k[X] (FractionRing k[X])) = (aeval u).toRingHom :=
    RingHom.ext fun z ↦ IsFractionRing.lift_algebraMap (g := (aeval u : k[X] →ₐ[k] L).toRingHom) h z
  simpa [genericFiber, fiber,Polynomial.map_map,hg] using (hs.map (f := g))

lemma common_tangent_is_curve_point {f g : Bi k}
    (hg : IsCoprime (genericFiber f) (genericFiber g)) {u v : L} (hu : Transcendental k u)
    (hf : point f u v = 0) : point g u v ≠ 0 := by
  let h : Function.Injective (aeval u : k[X] →ₐ[k] L) := transcendental_iff_injective.mp hu
  let j : FractionRing k[X] →+* L := IsFractionRing.lift (g := (aeval u : k[X] →ₐ[k] L).toRingHom) h
  have hj : j.comp (algebraMap k[X] (FractionRing k[X])) = (aeval u).toRingHom :=
    RingHom.ext fun z ↦ IsFractionRing.lift_algebraMap (g := (aeval u : k[X] →ₐ[k] L).toRingHom) h z
  have hm (p : Bi k) : (genericFiber p).map j = fiber p u := by simp [fiber,genericFiber,map_map,hj]
  obtain ⟨a,b,h⟩ := hg.map (mapRingHom j)
  intro hzg
  have hh := congrArg (eval v) h
  dsimp [point] at hf hzg; simp [hm,hf,hzg] at hh

lemma exists_const [IsAlgClosed k] {u : L} (h : IsAlgebraic k u) :
    ∃ c : k, algebraMap k L c = u := by
  have ht := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)
  exact IntermediateField.mem_bot.mp (ht ▸ mem_algebraicClosure_iff.mpr h)

/-- At a constant abscissa, all values of a vertically monic curve are constants. -/
lemma const_ordinate [IsAlgClosed k] {f : Bi k} (hm : f.Monic) {u v : L}
    (hu : IsAlgebraic k u) (h : point f u v = 0) : IsAlgebraic k v := by
  obtain ⟨c,rfl⟩ := exists_const hu
  let p := f.map (evalRingHom c)
  refine ⟨p,(hm.map _).ne_zero,?_⟩
  have q : fiber f (algebraMap k L c) = p.map (algebraMap k L) := by
    simp only [fiber,p,map_map]
    congr 1; ext <;> simp
  rwa [point,q,Polynomial.eval_map_algebraMap] at h

lemma tangent_diff (D : Derivation k L L) (m b u : L) (f : Bi k) :
    D ((slice f m b).eval u) = (D m*u+D b)*(slice f.derivative m b).eval u +
      (slice f m b).derivative.eval u*D u := by rw [deriv_eval,coDer_slice]; simp

/-- On the generic tangent line with varying slope and contact at `x`, any point
on a nonvertical curve has transcendental abscissa. A constant point cannot lie
on this generic tangent. -/
lemma trans_of_tangent [IsAlgClosed k] {D : Derivation k L L} {m b x : L}
    (hdm : D m ≠ 0) (hb : D b = -x*D m) (hx : D x ≠ 0)
    {g : Bi k} (hm : g.Monic) {u : L} (h : (slice g m b).eval u = 0) : Transcendental k u := by
  intro hu
  obtain ⟨c,hc⟩ := exists_const hu
  have hz : point g u (m*u+b) = 0 := by simpa [eval_slice] using h
  obtain ⟨a,ha⟩ := exists_const (const_ordinate hm hu hz)
  have hdu : D u = 0 := by rw [← hc,D.map_algebraMap]
  have hda := congrArg D ha
  rw [map_add,Derivation.leibniz,hdu,D.map_algebraMap,smul_eq_mul,smul_eq_mul,hb] at hda
  have hh : (u-x)*D m = 0 := by linear_combination -hda
  have hux : u=x := sub_eq_zero.mp <| (mul_eq_zero.mp hh).resolve_right hdm
  exact hx (hux ▸ hdu)

/-- Every repeated section point on this line has the *same* abscissa `x`, even
if we test against a different curve `g`. This proves biduality and ordinary-tangent
uniqueness without general facts about projective dual curves. -/
lemma multiple_eq [IsAlgClosed k] {D : Derivation k L L} {m b x : L}
    (hdm : D m ≠ 0) (hb : D b = -x*D m) (hx : D x ≠ 0)
    {g : Bi k} (hm : g.Monic) (hs : (genericFiber g).Separable) {u : L}
    (h : (slice g m b).eval u = 0) (h' : (slice g m b).derivative.eval u = 0) : u=x := by
  have hu := trans_of_tangent hdm hb hx hm h
  have hg : (slice g.derivative m b).eval u ≠ 0 := by
    rw [eval_slice,point,fiber,←derivative_map]
    apply (fiber_separable hs hu).eval₂_derivative_ne_zero (RingHom.id _)
    exact (eval_slice _ _ _ _).symm.trans h
  have hd := tangent_diff D m b u g
  rw [h,map_zero,h',zero_mul,add_zero,hb] at hd
  have hu' := (mul_eq_zero.mp hd.symm).resolve_right hg
  have : (u-x)*D m=0 := by linear_combination hu'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdm)

/-- The section by the generic tangent has order exactly two at the point of contact,
and no other repeated root. Crucially this applies in an algebraically closed ambient
field, so it counts *all* section points, also those not on a chosen finite cover. -/
theorem ordinary_at_generic [IsAlgClosed k] (D : Derivation k L L) {x y : L} (hx : D x = 1)
    (hDm : D (D y) ≠ 0) {f : Bi k} (hf : f.Monic) (hs : (genericFiber f).Separable)
    (hon : point f x y = 0) :
    let H := slice f (D y) (y-D y*x)
    H.eval x=0 ∧ H.derivative.eval x=0 ∧ H.derivative.derivative.eval x≠0 ∧
      ∀ u, H.eval u=0 → H.derivative.eval u=0 → u=x := by
  let m := D y
  let b := y-m*x
  let H := slice f m b
  have hb : D b = -x*D m := by simp [b,Derivation.leibniz,hx,smul_eq_mul,m]
  have hit : H.eval x = 0 := by simpa [H,b,eval_slice] using hon
  have hsum : D m*x+D b=0 := by rw [hb]; ring
  have hz := tangent_diff D m b x f
  rw [show _ = H.eval x from rfl,hit,map_zero,hsum,zero_mul,zero_add,hx,mul_one] at hz
  have hj : H.derivative.eval x = 0 := hz.symm
  have ht := trans_of_tangent hDm hb (hx ▸ one_ne_zero) hf hit
  have hFy : (slice f.derivative m b).eval x ≠ 0 := by
    rw [eval_slice,point,fiber,←derivative_map]
    exact (fiber_separable hs ht).eval₂_derivative_ne_zero (RingHom.id _)
      ((eval_slice _ _ _ _).symm.trans hit)
  refine ⟨hit,hj,?_,fun u ↦ multiple_eq hDm hb (hx ▸ one_ne_zero) hf hs⟩
  intro hflat
  have hflat' : H.derivative.derivative.eval x = 0 := hflat
  have eq := deriv_eval D H.derivative x
  rw [hj,map_zero,hflat',zero_mul,add_zero,coDer_derivative] at eq
  dsimp only [H] at eq; rw [coDer_slice,derivative_mul] at eq
  simp [hsum] at eq
  exact eq.elim hDm hFy

lemma marked_not_concurrent {D : Derivation k L L} {m b x : L}
    (hdm : D m ≠ 0) (hb : D b = -x*D m) (hx : D x ≠ 0) (c d : k) :
    m * algebraMap k L c + b ≠ algebraMap k L d := by
  intro h
  have hd := congrArg D h
  rw [map_add,Derivation.leibniz,D.map_algebraMap,D.map_algebraMap,smul_eq_mul,smul_eq_mul,hb] at hd
  have hh : (algebraMap k L c - x)*D m = 0 := by linear_combination hd
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hdm)
  exact hx (hx' ▸ D.map_algebraMap c)

lemma other_simple [IsAlgClosed k] {D : Derivation k L L} {m b x : L}
    (hdm : D m ≠ 0) (hb : D b = -x*D m) (hx : D x ≠ 0)
    {f g : Bi k} (hf : f.Monic) (hg : g.Monic) (hgs : (genericFiber g).Separable)
    (hcp : IsCoprime (genericFiber f) (genericFiber g)) (h : (slice f m b).eval x=0)
    {u : L} (hu : (slice g m b).eval u=0) : (slice g m b).derivative.eval u ≠ 0 := by
  intro h'
  obtain rfl := multiple_eq hdm hb hx hg hgs hu h'
  apply common_tangent_is_curve_point hcp (trans_of_tangent hdm hb hx hf h)
    ((eval_slice _ _ _ _).symm.trans h)
  exact (eval_slice _ _ _ _).symm.trans hu


lemma residual_root [IsAlgClosed L] (H : L[X]) (hd : 3 ≤ H.natDegree) (x : L)
    (hxx : H.derivative.derivative.eval x ≠ 0) : ∃ r : L, r ≠ x ∧ H.eval r=0 := by
  classical
  by_contra! h
  have hh : H ≠ 0 := by intro hz; simp [hz] at hd
  have he := (Multiset.eq_replicate_card (s := H.roots) (a := x)).mpr (fun r hr ↦ by
    have h0 : H.eval r = 0 := isRoot_of_mem_roots hr
    exact of_not_not (fun hne ↦ h r hne h0))
  have hc : H.rootMultiplicity x = H.natDegree := by
    rw [← count_roots, (IsAlgClosed.splits H).natDegree_eq_card_roots]
    conv_lhs => rw [he]
    simp
  have hm : (X-C x)^3 ∣ H := (le_rootMultiplicity_iff hh).mp (hc ▸ hd)
  have hlow := pow_sub_dvd_iterate_derivative_of_pow_dvd 2 hm
  apply hxx
  apply dvd_iff_isRoot.mp
  simpa [Function.iterate_succ_apply] using hlow

end Erdos101.Tangent18
