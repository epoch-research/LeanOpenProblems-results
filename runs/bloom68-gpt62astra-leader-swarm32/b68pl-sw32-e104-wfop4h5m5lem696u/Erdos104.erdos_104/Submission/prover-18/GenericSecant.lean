import Submission.QuarticTangent

/-! # Tails of a generic tangent over a differential field

For the equation `p(Z,W)`, differentiation in the constant field direction
holds the secant variable `Z` fixed.  Let the line be tangent at a moving
point `(x,y)` with slope `m` and intercept `b=y-m*x`.
-/

namespace Erdos104.GenericSecant
open Polynomial Differential
open Erdos104.QuarticTangent
open scoped Differential

variable {F : Type*} [Field F] [Differential F]

/-- Differentiation of coefficient functions commutes with the polynomial derivative. -/
lemma mapCoeffs_derivative (q : F[X]) :
    mapCoeffs q.derivative = (mapCoeffs q).derivative := by
  ext i
  simp [Polynomial.coeff_derivative, Derivation.leibniz, smul_eq_mul]
  ring

/-- Evaluate then differentiate in the coefficient-function field. -/
lemma deval (q : F[X]) (x : F) :
    (q.eval x)′ = (mapCoeffs q).eval x + q.derivative.eval x * x′ := by
  simpa only [Polynomial.coe_aeval_eq_eval] using deriv_aeval_eq x q

/-- All scalar coefficients of the plane curve are constants. -/
def ConstantCoeffs (p : F[X][X]) : Prop := ∀ i j, ((p.coeff i).coeff j)′ = 0

lemma dline (p : F[X][X]) (hp : ConstantCoeffs p) (m b : F) :
    mapCoeffs (lineSection p m b) =
    lineSection p.derivative m b * (C m′ * X + C b′) := by
  let _ : Differential F[X] := ⟨mapCoeffs⟩
  have hc : mapCoeffs p = 0 := by
    ext i j
    change (mapCoeffs (p.coeff i)).coeff j = (((0 : F[X][X]).coeff i).coeff j)
    simp [hp i j]
  have h := deriv_aeval_eq (C m * X + C b) p
  simp only [Polynomial.coe_aeval_eq_eval, hc, eval_zero, zero_add] at h
  change mapCoeffs (lineSection p m b) = _ at h
  rw [h]
  change _ * mapCoeffs (C m * X + C b) = _
  simp only [map_add, Derivation.leibniz, mapCoeffs_C, mapCoeffs_X, smul_eq_mul, mul_zero, zero_add]
  rw [mul_comm X]
  rfl

omit [Differential F] in
/-- Specialization of the vertical partial derivative along the line. -/
lemma line_dy_eval (p : F[X][X]) (m b u : F) :
    (lineSection p.derivative m b).eval u = (p.map (evalRingHom u)).derivative.eval (m*u+b) := by
  change (evalRingHom u) (p.derivative.eval _) = _
  rw [Polynomial.eval, Polynomial.hom_eval₂]
  simp [Polynomial.derivative_map, Polynomial.eval_map]

/-- The coefficient-field velocity is normal to the pencil through the contact. -/
lemma dline_pivot (p : F[X][X]) (hp : ConstantCoeffs p) (m b x : F)
    (hb : b′ = -(m′*x)) :
    mapCoeffs (lineSection p m b) =
      lineSection p.derivative m b * C m′ * (X - C x) := by
  rw [dline p hp, hb, map_neg, map_mul]; ring

/-- The differential envelope is an actual tangent. -/
lemma pivot_tangent (p : F[X][X]) (hp : ConstantCoeffs p) (m b x : F)
    (hb : b′ = -(m′*x)) (hx : x′ ≠ 0) (hf : (lineSection p m b).eval x = 0) :
    (lineSection p m b).derivative.eval x = 0 := by
  have h := deval (lineSection p m b) x
  rw [hf, map_zero, dline_pivot p hp _ _ _ hb] at h
  simpa [hx] using h.symm

/-- The contact is ordinary whenever the slope changes and the vertical partial is nonzero. -/
lemma pivot_ordinary (p : F[X][X]) (hp : ConstantCoeffs p) (m b x : F)
    (hb : b′ = -(m′*x)) (hm : m′ ≠ 0) (ht : (lineSection p m b).derivative.eval x = 0)
    (hy : (lineSection p.derivative m b).eval x ≠ 0) :
    (lineSection p m b).derivative.derivative.eval x ≠ 0 := by
  have h := deval (lineSection p m b).derivative x
  rw [ht, map_zero, mapCoeffs_derivative, dline_pivot p hp _ _ _ hb] at h
  intro h₂
  simpa [Polynomial.derivative_mul, h₂, hm, hy] using h.symm

/-- Away from the contact, any other repeated intersection must be a vertical critical point. -/
lemma dy_of_repeated (p : F[X][X]) (hp : ConstantCoeffs p) (m b x u : F)
    (hb : b′ = -(m′*x)) (hm : m′ ≠ 0) (hu : u ≠ x)
    (hf : (lineSection p m b).eval u = 0) (hd : (lineSection p m b).derivative.eval u = 0) :
    (lineSection p.derivative m b).eval u = 0 := by
  have h := deval (lineSection p m b) u
  rw [hf, map_zero, hd, dline_pivot p hp _ _ _ hb] at h
  simpa [sub_ne_zero.mpr hu, hm] using h.symm

/-- Incline and intercept of a curve velocity. -/
lemma intercept_deriv {m x y : F} (h : y′ = m * x′) : (y-m*x)′ = -(m′*x) := by
  simp [Derivation.leibniz, smul_eq_mul, h]
  ring

section Base
variable {k : Type*} [Field k] [Algebra k F]

/-- Base extension for an affine plane equation with coefficients in the ground field. -/
noncomputable def baseExtend (F : Type*) [Field F] [Algebra k F] (p : k[X][X]) : F[X][X] :=
  p.map (mapRingHom (algebraMap k F))

lemma over_const (p : k[X][X]) (hD : ∀ c : k, (algebraMap k F c)′ = 0) :
    ConstantCoeffs (baseExtend F p) := by
  intro i j
  simp [baseExtend, Polynomial.coeff_map, hD]

omit [Differential F] in
lemma over_fiber (p : k[X][X]) (u : F) :
    (baseExtend F p).map (evalRingHom u) = p.map ((aeval u : k[X] →ₐ[k] F).toRingHom) := by
  ext i
  simp [baseExtend, Polynomial.coeff_map, Polynomial.eval_map_algebraMap]

omit [Differential F] in
lemma line_eval_fiber (p : k[X][X]) (m b u : F) :
    (lineSection (baseExtend F p) m b).eval u = (p.map ((aeval u : k[X] →ₐ[k] F).toRingHom)).eval (m*u+b) := by
  change (evalRingHom u) ((baseExtend F p).eval _) = _
  rw [Polynomial.eval, Polynomial.hom_eval₂, ← over_fiber, Polynomial.eval_map]
  congr 1
  simp

omit [Differential F] in
lemma separable_fiber [CharZero k] (p : k[X][X]) (hp : Irreducible p) (hd : p.natDegree ≠ 0)
    {u : F} (hu : Transcendental k u) : (p.map ((aeval u : k[X] →ₐ[k] F).toRingHom)).Separable := by
  let E := FractionRing k[X]
  have hi : Irreducible (p.map (algebraMap k[X] E)) :=
    (hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.1 hp
  let f : E →+* F := IsFractionRing.lift (g := (aeval u : k[X] →ₐ[k] F).toRingHom) (transcendental_iff_injective.mp hu)
  have he : f.comp (algebraMap k[X] E) = (aeval u : k[X] →ₐ[k] F).toRingHom := RingHom.ext fun a ↦
    IsFractionRing.lift_algebraMap (g := (aeval u : k[X] →ₐ[k] F).toRingHom) (transcendental_iff_injective.mp hu) a
  simpa only [Polynomial.map_map, he] using (hi.separable.map (f := f))

omit [Differential F] in
lemma vertical_regular [CharZero k] (p : k[X][X]) (hp : Irreducible p) (hd : p.natDegree ≠ 0)
    {u m b : F} (hu : Transcendental k u) (hr : (lineSection (baseExtend F p) m b).eval u = 0) :
    (lineSection (baseExtend F p).derivative m b).eval u ≠ 0 := by
  rw [line_dy_eval, over_fiber]
  have h := aeval_ne_zero_of_isCoprime (separable_fiber p hp hd hu) (m*u+b)
  simpa [line_eval_fiber] using h.resolve_left (fun hn ↦ hn (by simpa [line_eval_fiber] using hr))

omit [Differential F] in
lemma alg_is_ground [IsAlgClosed k] {x : F} (hx : IsAlgebraic k x) :
    ∃ a : k, algebraMap k F a = x := by
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F), IntermediateField.mem_bot] at h
  exact h

omit [Differential F] [Algebra k F] in
lemma ground_fiber_ne (p : k[X][X]) (hp : p.IsPrimitive) (u : k) :
    p.map (evalRingHom u) ≠ 0 := by
  intro h
  have hd : C (X - C u) ∣ p := (C_dvd_iff_dvd_coeff ..).mpr fun i ↦ dvd_iff_isRoot.mpr <| by
    simpa [Polynomial.coeff_map] using congrArg (fun f : k[X] ↦ f.coeff i) h
  have := natDegree_eq_zero_of_isUnit (hp _ hd)
  simp at this

omit [Differential F] in
lemma fiber_at_ground (p : k[X][X]) (c : k) :
    p.map ((aeval (algebraMap k F c) : k[X] →ₐ[k] F).toRingHom) = (p.map (evalRingHom c)).map (algebraMap k F) := by
  ext i
  simp [Polynomial.coeff_map, aeval_def, Polynomial.eval₂_at_apply]

/-- An intersection at a constant abscissa has constant ordinate on a primitive curve.
The moving tangent's intercept rules it out: all residual roots are themselves generic. -/
lemma all_roots_transcendental [IsAlgClosed k] (p : k[X][X]) (hp : p.IsPrimitive)
    (hD : ∀ c : k, (algebraMap k F c)′ = 0) {x m b u : F}
    (hx : Transcendental k x) (hm : m′ ≠ 0) (hb : b′ = -(m′*x))
    (hr : (lineSection (baseExtend F p) m b).eval u = 0) : Transcendental k u := by
  intro ha
  obtain ⟨c, rfl⟩ := alg_is_ground ha
  rw [line_eval_fiber, fiber_at_ground, Polynomial.eval_map_algebraMap] at hr
  have hval : IsAlgebraic k (m*algebraMap k F c+b) := ⟨_, ground_fiber_ne p hp c, hr⟩
  obtain ⟨d, hd⟩ := alg_is_ground hval
  have h := congrArg Differential.deriv hd
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hD, mul_zero, zero_add, hb] at h
  have hs : m′ * (algebraMap k F c - x) = 0 := by linear_combination -h
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hm)
  exact hx (h' ▸ isAlgebraic_algebraMap (x := c))

omit [Differential F] in
lemma ground_line (p : k[X][X]) (a c : k) :
    (lineSection p a c).map (algebraMap k F) =
      lineSection (baseExtend F p) (algebraMap k F a) (algebraMap k F c) := by
  change (mapRingHom (algebraMap k F)) (p.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  simp [lineSection, baseExtend, Polynomial.eval_map]

omit [Differential F] [Algebra k F] in
lemma not_a_line (p : k[X][X]) (hp : Irreducible p) (hd : 2 ≤ p.natDegree) (m b : k) :
    lineSection p m b ≠ 0 := by
  intro he
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show IsRoot p (C m*X+C b) from he)
  have hnu : ¬IsUnit (X - C (C m*X+C b)) := fun h ↦ by
    simpa only [natDegree_X_sub_C, Nat.one_ne_zero] using natDegree_eq_zero_of_isUnit h
  have hu := (hp.2 hr).resolve_left hnu
  have hne : (X - C (C m*X+C b)) ≠ 0 := X_sub_C_ne_zero _
  rw [hr, Polynomial.natDegree_mul hne hu.ne_zero, natDegree_eq_zero_of_isUnit hu, natDegree_X_sub_C] at hd
  omega

/-- The dual direction of a nonlinear generic point is moving, i.e. the
Gauss map is separable. If `m′ = b′ = 0` the whole curve would be one line. -/
lemma slope_moves (p : k[X][X]) (hp : Irreducible p) (hd : 2 ≤ p.natDegree)
    (hker : ∀ c : F, c′ = 0 → ∃ a : k, algebraMap k F a = c) {m b x : F}
    (hx : Transcendental k x) (hb : b′ = -(m′*x))
    (hr : (lineSection (baseExtend F p) m b).eval x = 0) : m′ ≠ 0 := by
  intro hs
  obtain ⟨a, ha⟩ := hker m hs
  obtain ⟨c, hc⟩ := hker b (by simp [hb, hs])
  rw [← ha, ← hc, ← ground_line, Polynomial.eval_map_algebraMap] at hr
  exact hx ⟨_, not_a_line p hp hd a c, hr⟩

end Base
section Degree
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Total degree at most `d`, stated directly in iterated-polynomial coordinates. -/
def Bounded (p : R[X][X]) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ j ≤ d, (p.coeff j).natDegree ≤ d-j

/-- Top-degree homogeneous part in the slope chart. -/
noncomputable def slopePoly (p : R[X][X]) (d : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (d+1), monomial j ((p.coeff j).coeff (d-j))

lemma slope_nonzero {p : R[X][X]} {d j : ℕ} (hj : j ≤ d)
    (hc : (p.coeff j).coeff (d-j) ≠ 0) : slopePoly p d ≠ 0 := by
  intro e
  have h := congrArg (fun r : R[X] ↦ r.coeff j) e
  apply hc
  simpa [slopePoly, finsetSum_coeff, coeff_monomial, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)] using h

lemma line_degree (p : R[X][X]) {d : ℕ} (hp : Bounded p d) (f : R →+* S) (m b : S) :
    let q := p.eval₂ (mapRingHom f) (C m * X + C b)
    q.natDegree ≤ d ∧ q.coeff d = (slopePoly p d).eval₂ f m := by
  let l := C m * X + C b
  have hl : l.natDegree ≤ 1 := natDegree_linear_le
  have hlp (j : ℕ) : (l^j).natDegree ≤ j := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j hl)
  have hq {j : ℕ} (hj : j ∈ Finset.range (d+1)) : ((p.coeff j).map f).natDegree ≤ d-j :=
    natDegree_map_le.trans (hp.2 j (by simpa using hj))
  change (p.eval₂ _ l).natDegree ≤ d ∧ (p.eval₂ _ l).coeff d = _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp.1)]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply natDegree_mul_le.trans
    exact (Nat.add_le_add (hq hj) (hlp j)).trans (Nat.sub_add_cancel (by simpa using hj)).le
  · rw [finsetSum_coeff, slopePoly, eval₂_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    have hsum : d-j+j = d := Nat.sub_add_cancel (by simpa using hj)
    have htop := coeff_mul_add_eq_of_natDegree_le (hq hj) (hlp j)
    rw [hsum] at htop
    change ((p.coeff j).map f * l^j).coeff d = _
    rw [htop, Polynomial.coeff_map, eval₂_monomial]
    have hlc : (l^j).coeff j = m^j := by
      simpa [l, coeff_C_mul_X] using (coeff_pow_of_natDegree_le (m := j) hl)
    rw [hlc]

end Degree
section Deploy
variable {k : Type*} [Field k] [Algebra k F]

omit [Differential F] in
lemma bounded_over (p : k[X][X]) {d : ℕ} (hp : Bounded p d) : Bounded (baseExtend F p) d := by
  refine ⟨natDegree_map_le.trans hp.1, fun j hj ↦ ?_⟩
  simp only [baseExtend, Polynomial.coeff_map]
  exact natDegree_map_le.trans (hp.2 j hj)

omit [Differential F] in
lemma degree_and_unit (p : k[X][X]) {d : ℕ} (hp : Bounded p d) (h : slopePoly p d ≠ 0)
    {m : F} (hm : Transcendental k m) (b : F) :
    (lineSection (baseExtend F p) m b).natDegree = d ∧
      IsUnit (pencil (baseExtend F p) m b).leadingCoeff := by
  let q := lineSection (baseExtend F p) m b
  let J := pencil (baseExtend F p) m b
  have eqQ : q = p.eval₂ (mapRingHom (algebraMap k F)) (C m * X + C b) := eval_map ..
  have hq := line_degree p hp (algebraMap k F) m b
  rw [← eqQ] at hq
  have hc : q.coeff d ≠ 0 := fun he ↦ hm ⟨_, h, hq.2.symm.trans he⟩
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hq.1 hc, ?_⟩
  have hJ : J.natDegree ≤ d := (line_degree (baseExtend F p) (bounded_over p hp)
    PowerSeries.C (PowerSeries.C m) (PowerSeries.C b + PowerSeries.X)).1
  have red : J.map PowerSeries.constantCoeff = q := pencil_reduce ..
  have hcv : PowerSeries.constantCoeff (J.coeff d) ≠ 0 := fun he ↦ hc <| by
    rw [←red, Polynomial.coeff_map, he]
  have hJC : J.coeff d ≠ 0 := fun he ↦ hcv <| by simp [he]
  have hJE := natDegree_eq_of_le_of_coeff_ne_zero hJ hJC
  change IsUnit J.leadingCoeff
  rw [leadingCoeff, hJE, PowerSeries.isUnit_iff_constantCoeff]
  exact isUnit_iff_ne_zero.mpr hcv

omit [Differential F] in
/-- A split degree-four secant with one ordinary double contact and no other
repeated point has exactly two distinct residual intersections. -/
lemma quartic_factor (q : F[X]) (hs : q.Splits) (hd : q.natDegree = 4) (x : F)
    (hx : q.eval x = 0) (h1 : q.derivative.eval x = 0) (h2 : q.derivative.derivative.eval x ≠ 0)
    (hsimp : ∀ u ≠ x, q.eval u = 0 → q.derivative.eval u ≠ 0) :
    ∃ a y z : F, a ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      q = C a * (X-C x)^2 * (X-C y) * (X-C z) := by
  classical
  have hq : q ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hx
  have hrx : r.eval x = 0 := by simpa [hr, derivative_mul] using h1
  obtain ⟨s, hsf⟩ := dvd_iff_isRoot.mpr hrx
  have hqs : q = (X-C x)^2*s := by rw [hr, hsf, pow_two, mul_assoc]
  have hs0 : s ≠ 0 := fun h ↦ hq <| by simp [hqs, h]
  have hd' := hd
  rw [hqs, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) hs0, natDegree_pow, natDegree_X_sub_C] at hd'
  have hss := hs.of_dvd hq (show s ∣ q from hqs ▸ dvd_mul_left ..)
  obtain ⟨y,z, hyz⟩ := Multiset.card_eq_two.mp (show s.roots.card = 2 by
    rw [← hss.natDegree_eq_card_roots]; omega)
  have eq := hss.eq_prod_roots
  rw [hyz] at eq
  simp at eq
  have e : q = C s.leadingCoeff * (X-C x)^2 * (X-C y) * (X-C z) := by
    calc q = (X-C x)^2*s := hqs
         _ = (X-C x)^2*(C s.leadingCoeff*((X-C y)*(X-C z))) := congrArg _ eq
         _ = _ := by ring
  have hxy : x ≠ y := by
    rintro rfl
    apply h2
    simp [e, derivative_mul, derivative_pow]
  have hxz : x ≠ z := by
    rintro rfl
    apply h2
    simp [e, derivative_mul, derivative_pow]
  refine ⟨s.leadingCoeff, y, z, leadingCoeff_ne_zero.mpr hs0, hxy, hxz, ?_, e⟩
  rintro rfl
  exact hsimp y hxy.symm (by simp [e]) (by simp [e, derivative_mul])

open PowerSeries LaurentSeries in
/-- Data of a generic simple tangent. In particular, both ordinary residual points
are generic over the ground field, not just different from the contact. -/
structure OrdinaryData (p : k[X][X]) (x : F) where
  m : F
  b : F
  y : F
  z : F
  a : F
  a_ne : a ≠ 0
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  factor : lineSection (baseExtend F p) m b = Polynomial.C a * (Polynomial.X-Polynomial.C x)^2 *
      (Polynomial.X-Polynomial.C y) * (Polynomial.X-Polynomial.C z)
  regular : ((baseExtend F p).map (evalRingHom x)).derivative.eval (m*x+b) ≠ 0
  m_trans : Transcendental k m
  y_trans : Transcendental k y
  z_trans : Transcendental k z
  lead_unit : IsUnit (pencil (baseExtend F p) m b).leadingCoeff

/-- A generic tangent of an irreducible plane quartic in characteristic zero has
ordinary contact and two more transverse generic points. The chosen coordinates
have positive `W`-degree at least two. A ground derivation with no extra constants
is enough; no irreducibility or simple-ramification result for a dual curve is assumed. -/
theorem ordinary [IsAlgClosed k] [IsAlgClosed F] [CharZero k] (p : k[X][X]) (hP : Irreducible p)
    (hd : 2 ≤ p.natDegree) (hB : Bounded p 4) (hT : slopePoly p 4 ≠ 0) (x : F)
    (hx : Transcendental k x) (hD : ∀ c : k, (algebraMap k F c)′ = 0)
    (hker : ∀ u : F, u′ = 0 → ∃ c : k, algebraMap k F c = u) : Nonempty (OrdinaryData p x) := by
  have hne : p.natDegree ≠ 0 := by omega
  let g := p.map (aeval x : k[X] →ₐ[k] F).toRingHom
  have hg : g.natDegree = p.natDegree := natDegree_map_eq_of_injective (transcendental_iff_injective.mp hx) _
  have hn : g.degree ≠ 0 := by
    intro he
    have hd0 : g.natDegree ≤ 0 := natDegree_le_of_degree_le (by simpa only [Nat.cast_zero] using he.le)
    omega
  obtain ⟨v, hv⟩ := (IsAlgClosed.splits g).exists_eval_eq_zero hn
  have hx' : x′ ≠ 0 := by
    intro h
    obtain ⟨c,rfl⟩ := hker x h
    exact hx (isAlgebraic_algebraMap c)
  let m : F := (v′) / (x′)
  let b := v-m*x
  have hb : b′ = -(m′*x) := intercept_deriv (show v′ = m*x′ from (div_mul_cancel₀ _ hx').symm)
  let q := lineSection (baseExtend F p) m b
  have hroot : q.eval x = 0 := by
    change (lineSection _ m b).eval x = 0
    rw [line_eval_fiber, show m*x+b = v from by dsimp [b]; ring]
    exact hv
  have hm := slope_moves p hP hd hker hx hb hroot
  have hmt : Transcendental k m := by
    intro h
    obtain ⟨c,hc⟩ := alg_is_ground h
    exact hm (hc ▸ hD c)
  have deg := degree_and_unit p hB hT hmt b
  have hs := over_const p hD
  have ht := pivot_tangent _ hs _ _ _ hb hx' hroot
  have hreg := vertical_regular p hP hne hx hroot
  have hord := pivot_ordinary _ hs _ _ _ hb hm ht hreg
  have htrans (u : F) (hu : q.eval u = 0) : Transcendental k u :=
    all_roots_transcendental p (hP.isPrimitive hne) hD hx hm hb hu
  have hother (u : F) (hu : u ≠ x) (hr : q.eval u = 0) (hrd : q.derivative.eval u = 0) : False :=
    vertical_regular p hP hne (htrans u hr) hr (dy_of_repeated _ hs _ _ _ _ hb hm hu hr hrd)
  obtain ⟨a,y,z, ha, hxy, hxz, hyz, hf⟩ := quartic_factor q (IsAlgClosed.splits q) deg.1 x hroot ht hord hother
  exact ⟨⟨m, b, y, z, a, ha, hxy, hxz, hyz, hf, (line_dy_eval (baseExtend F p) m b x) ▸ hreg, hmt,
    htrans y (by simp [hf]), htrans z (by simp [hf]), deg.2⟩⟩

omit [Differential F] in
/-- Version whose differential field is supplied as a derivation over `k`. -/
theorem ordinary_of_derivation [IsAlgClosed k] [IsAlgClosed F] [CharZero k] (D : Derivation k F F)
    (hker : ∀ u : F, D u = 0 → ∃ c : k, algebraMap k F c = u)
    (p : k[X][X]) (hP : Irreducible p) (hd : 2 ≤ p.natDegree)
    (hB : Bounded p 4) (hT : slopePoly p 4 ≠ 0) (x : F) (hx : Transcendental k x) :
    Nonempty (OrdinaryData p x) := by
  let _ : Differential F := ⟨D.restrictScalars ℤ⟩
  exact ordinary p hP hd hB hT x hx D.map_algebraMap hker

open LaurentSeries in
omit [Differential F] in
/-- Along the transverse pencil at this tangent, even the *Laurent* field has
only the two possible simple roots; it cannot contain a third distinct root. -/
theorem OrdinaryData.at_most_two {p : k[X][X]} {x : F} (g : OrdinaryData p x)
    (S : Finset F⸨X⸩) (hS : ∀ u ∈ S, aeval u (pencil (baseExtend F p) g.m g.b) = 0) : S.card ≤ 2 :=
  pencil_roots_le_two _ _ _ _ _ _ _ g.a_ne g.xy g.xz g.yz g.factor g.regular g.lead_unit S hS

end Deploy
end Erdos104.GenericSecant
