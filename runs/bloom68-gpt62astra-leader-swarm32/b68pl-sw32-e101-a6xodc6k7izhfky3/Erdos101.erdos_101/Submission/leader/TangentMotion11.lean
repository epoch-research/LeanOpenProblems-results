import FormalConjecturesUtil

/-!
# Local tangent obstruction for three moving points on a line through a fixed center

Affine coordinates are chosen with the center at (0,0).  A pencil member
is `(x,u*x)`. In a family `u` and `x` are functions regular at the time
under study. All local arguments use just their joint map to the dual
numbers and the fact that distinct moving abscissae are distinct in a
domain. They apply in particular in a uniformizing formal parameter.
-/
namespace Erdos101.TangentMotion

open MvPolynomial
open TrivSqZeroExt

abbrev Plane (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

/-- Plane evaluation on the line of slope `u` through (0,0). -/
noncomputable def atPoint {D : Type*} [CommRing D] [Algebra k D] (F : Plane k) (u x : D) : D :=
  MvPolynomial.aeval ![x,u*x] F

noncomputable def along (F : Plane k) (u x : k) : k :=
  atPoint (pderiv 0 F) u x + u * atPoint (pderiv 1 F) u x

/-- Restriction of the plane curve polynomial to one moving line. -/
noncomputable def sectionPoly {D : Type*} [CommRing D] [Algebra k D] (F : Plane k) (u : D) :
    Polynomial D := MvPolynomial.aeval ![Polynomial.X,Polynomial.C u * Polynomial.X] F

lemma eval_sectionPoly {D : Type*} [CommRing D] [Algebra k D] (F : Plane k) (u x : D) :
    (sectionPoly F u).eval x = atPoint F u x := by
  let φ := (Polynomial.aeval x : Polynomial D →ₐ[D] D).restrictScalars k
  have h := MvPolynomial.comp_aeval_apply ![Polynomial.X, Polynomial.C u * Polynomial.X] φ F
  have hφ : (fun i => φ (![Polynomial.X,Polynomial.C u * Polynomial.X] i)) = ![x,u*x] := by
    funext i; fin_cases i <;> simp [φ]
  rw [hφ] at h
  exact h

lemma map_sectionPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S) (F : Plane k) (u : R) :
    (sectionPoly F u).map φ.toRingHom = sectionPoly F (φ u) := by
  have h := MvPolynomial.comp_aeval_apply ![Polynomial.X, Polynomial.C u * Polynomial.X]
    (Polynomial.mapAlgHom φ) F
  have hφ : (fun i => Polynomial.mapAlgHom φ (![Polynomial.X, Polynomial.C u * Polynomial.X] i)) =
      ![Polynomial.X,Polynomial.C (φ u)*Polynomial.X] := by
    funext i; fin_cases i <;> simp [Polynomial.coe_mapAlgHom]
  rw [hφ] at h
  exact h

/-- The velocity of any plane polynomial evaluated on two first-order data. -/
lemma snd_eval₂ (F : Plane k) (v : Fin 2 → DualNumber k) :
    (MvPolynomial.aeval v F).snd =
      MvPolynomial.aeval (fun i => (v i).fst) (pderiv 0 F) * (v 0).snd +
      MvPolynomial.aeval (fun i => (v i).fst) (pderiv 1 F) * (v 1).snd := by
  have fstE (f : Plane k) : (MvPolynomial.aeval v f).fst =
      MvPolynomial.aeval (fun i => (v i).fst) f :=
    MvPolynomial.comp_aeval_apply v (fstHom k k k) f
  induction F using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq_inl k k]
  | add p q hp hq => simp only [map_add,snd_add,hp,hq]; ring
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X,DualNumber.snd_mul,fstE,hp,pderiv_mul,map_add]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

variable {R : Type*} [CommRing R] [Algebra k R]

private lemma map_atPoint {D S : Type*} [CommRing D] [CommRing S] [Algebra k D] [Algebra k S]
    (φ : D →ₐ[k] S) (F : Plane k) (u x : D) :
    φ (atPoint F u x) = atPoint F (φ u) (φ x) := by
  unfold atPoint; rw [MvPolynomial.comp_aeval_apply]; congr 1
  ext i; fin_cases i <;> simp

/-- Differentiate `F(x,u*x)=0` at a time encoded by a dual-number specialization.
The gradient component across the pencil is `x⋅F_y`. -/
lemma curve_velocity (J : R →ₐ[k] DualNumber k) (F : Plane k) (u x : R) (h : atPoint F u x = 0) :
    along F (J u).fst (J x).fst * (J x).snd +
    ((J x).fst * atPoint (pderiv 1 F) (J u).fst (J x).fst) * (J u).snd = 0 := by
  have hJ : atPoint F (J u) (J x) = 0 := by rw [← map_atPoint J F u x,h,map_zero]
  have he := congrArg snd hJ
  simp only [atPoint, snd_zero, snd_eval₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      DualNumber.snd_mul] at he
  have hv : (fun i => (![J x,J u*J x] i).fst) = ![(J x).fst, (J u).fst*(J x).fst] := by
    funext i; fin_cases i <;> rfl
  unfold along atPoint; rw [hv] at he; linear_combination he

lemma slope_stationary (J : R →ₐ[k] DualNumber k) (F : Plane k) (u x : R)
    (h : atPoint F u x = 0) (htan : along F (J u).fst (J x).fst = 0)
    (hx : (J x).fst ≠ 0) (hsmooth : atPoint (pderiv 1 F) (J u).fst (J x).fst ≠ 0) :
    (J u).snd = 0 := by
  have hh := curve_velocity J F u x h
  rw [htan,zero_mul,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hx hsmooth)

/-- When the line's slope is stationary, any curve branch crossed
transversely by the special line has zero first-order position velocity. -/
lemma stops_transverse (J : R →ₐ[k] DualNumber k) (F : Plane k) (u x : R)
    (h : atPoint F u x = 0) (du : (J u).snd = 0) (htr : along F (J u).fst (J x).fst ≠ 0) :
    (J x).snd = 0 ∧ (J (u*x)).snd = 0 := by
  have hh := curve_velocity J F u x h
  simp only [du,mul_zero,add_zero] at hh
  have dx := (mul_eq_zero.mp hh).resolve_left htr
  exact ⟨dx,by simp [du,dx]⟩

/-- Three distinct roots in a domain which specialize to one value force
a cubic factor in the specialized polynomial, without lifting roots or
assuming a Henselian valuation. -/
lemma specialize_three {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B) (P : Polynomial A) {x y z : A}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (rx : P.IsRoot x) (ry : P.IsRoot y) (rz : P.IsRoot z)
    {q : B} (sx : φ x = q) (sy : φ y = q) (sz : φ z = q) :
    (Polynomial.X - Polynomial.C q)^3 ∣ P.map φ := by
  obtain ⟨P',eP⟩ := Polynomial.dvd_iff_isRoot.mpr rx
  rw [Polynomial.IsRoot,eP,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C] at ry rz
  obtain ⟨P'',eP'⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ry).resolve_left (sub_ne_zero.mpr hxy.symm))
  have h := (mul_eq_zero.mp rz).resolve_left (sub_ne_zero.mpr hxz.symm)
  rw [eP',Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  obtain ⟨P''',eP''⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyz.symm))
  refine ⟨P'''.map φ,?_⟩
  rw [eP,eP',eP'']; simp [sx,sy,sz,pow_succ,mul_assoc]

/-- At a good time of three distinct immersed moving points on one curve,
the pencil through the origin cannot have just one ordinary contact of
order exactly two while being transverse elsewhere. The other dynamic
points may specialize to the center; that does not create a loophole. -/
theorem no_three_ordinary [IsDomain R] (J : R →ₐ[k] DualNumber k) (F : Plane k) (u : R)
    (x : Fin 3 → R) (hx : Function.Injective x) (inc : ∀ i, atPoint F u (x i) = 0)
    (imm : ∀ i, (J (x i)).snd ≠ 0 ∨ (J (u*x i)).snd ≠ 0)
    (hit : along F (J u).fst (J (x 0)).fst = 0)
    (hoff : (J (x 0)).fst ≠ 0)
    (hsm : atPoint (pderiv 1 F) (J u).fst (J (x 0)).fst ≠ 0)
    (unique : ∀ t : k, atPoint F (J u).fst t = 0 → along F (J u).fst t = 0 → t = (J (x 0)).fst)
    (hord : ¬ (Polynomial.X - Polynomial.C ((J (x 0)).fst)) ^ 3 ∣ sectionPoly F (J u).fst) : False := by
  let sp := (fstHom k k k).comp J
  have hred (z) : sp z = (J z).fst := rfl
  have du := slope_stationary J F u _ (inc 0) hit hoff hsm
  have same (i) : sp (x i) = (J (x 0)).fst := by
    apply unique
    · rw [← hred, ← map_atPoint sp F u (x i),inc,map_zero]
    · by_contra hh
      obtain ⟨h1,h2⟩ := stops_transverse J F u (x i) (inc i) du hh
      exact (imm i).elim (fun h => h h1) (fun h => h h2)
  have root (i) : (sectionPoly F u).IsRoot (x i) := (eval_sectionPoly F u (x i)).trans (inc i)
  have h := specialize_three sp.toRingHom (sectionPoly F u) (hx.ne (by decide : (0:Fin 3) ≠ 1))
    (hx.ne (by decide : (0:Fin 3) ≠ 2)) (hx.ne (by decide : (1:Fin 3) ≠ 2))
    (root 0) (root 1) (root 2) (same 0) (same 1) (same 2)
  rw [map_sectionPoly] at h
  exact hord h

/-- The canonical first-order specialization in one regular formal parameter. -/
noncomputable def seriesJet (k : Type*) [Field k] : PowerSeries k →ₐ[k] DualNumber k where
  toFun f := (PowerSeries.constantCoeff f, PowerSeries.coeff 1 f)
  map_one' := by
    apply TrivSqZeroExt.ext
    · change PowerSeries.constantCoeff (1 : PowerSeries k) = 1; simp
    · change PowerSeries.coeff 1 (1 : PowerSeries k) = 0; simp
  map_zero' := by
    apply TrivSqZeroExt.ext <;> change _ = 0 <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · exact map_add PowerSeries.constantCoeff f g
    · exact map_add (PowerSeries.coeff 1) f g
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul PowerSeries.constantCoeff f g
    · change PowerSeries.coeff 1 (f*g) = _ * _ + _ * _
      rw [PowerSeries.coeff_one_mul]; change _ = PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.constantCoeff g; ring
  commutes' a := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl k k])
    (by simp [algebraMap_eq_inl k k])

end Erdos101.TangentMotion
#print axioms Erdos101.TangentMotion.no_three_ordinary
#print axioms Erdos101.TangentMotion.stops_transverse
#print axioms Erdos101.TangentMotion.seriesJet
