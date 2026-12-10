import Submission.DerivationTaylor104
import Submission.FiberDeriv104
import Submission.ScalarDescent104

/-! # Isotropic scalar descent for radius-conic correspondences on product fibers -/

namespace Erdos104.MixedFiber
open PowerSeries

noncomputable section

universe u v w

abbrev Bi (E : Type*) := PowerSeries (PowerSeries E)

private lemma cm {E : Type*} [CommRing E] {R : Type*} [CommRing R]
    (f : E →+* R) (s : PowerSeries E) : constantCoeff (map f s) = f (constantCoeff s) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- If a nonzero split norm stays constant under independent first-order changes
of each endpoint, one of the two endpoint velocities must vanish. -/
private lemma formal_velocity {E : Type*} [Field E] [CharZero E] (a b c d : PowerSeries E)
    (r : E) (hr : r ≠ 0) (h : ((C a : Bi E) - map C c) * (C b - map C d) = C (C r)) :
    (coeff 1 a = 0 ∧ coeff 1 b = 0) ∨ (coeff 1 c = 0 ∧ coeff 1 d = 0) := by
  have H := congrArg (fun s : Bi E => constantCoeff (constantCoeff s)) h
  have H₁ := congrArg (fun s : Bi E => coeff 1 (constantCoeff s)) h
  have H₂ := congrArg (fun s : Bi E => constantCoeff (coeff 1 s)) h
  have H₃ := congrArg (fun s : Bi E => coeff 1 (coeff 1 s)) h
  simp only [map_mul, map_sub, map_add, coeff_one_mul, coeff_map, cm, constantCoeff_C, coeff_C,
    Nat.one_ne_zero, if_false, zero_sub, sub_zero, map_neg, map_zero, neg_mul, zero_mul, zero_add] at H H₁ H₂ H₃
  let p := constantCoeff a - constantCoeff c
  let q := constantCoeff b - constantCoeff d
  let x := coeff 1 a
  let y := coeff 1 b
  let u := coeff 1 c
  let v := coeff 1 d
  change p*q=r at H
  change x*q + y*p = 0 at H₁
  change -(u*q) + -(v*p) = 0 at H₂
  change -(y*u) + -(x*v) = 0 at H₃
  have hp : p ≠ 0 := fun H0 => hr (by simpa [H0] using H.symm)
  have hq : q ≠ 0 := fun H0 => hr (by simpa [H0] using H.symm)
  have hzero : 2 * (x*u) * q = 0 := by linear_combination u * H₁ - x * H₂ + p * H₃
  have hxu := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hq)).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hxu with hx|hu
  · left; refine ⟨hx, ?_⟩
    exact (mul_eq_zero.mp (show y*p=0 by simpa [hx] using H₁)).resolve_right hp
  · right; refine ⟨hu, ?_⟩
    simpa [hu, hp] using H₂


variable (F : Type v) {X : Type u} {Y : Type w} [Field F] [Field X] [Field Y]
  [Algebra F X] [Algebra F Y]

/-- Fibers with the prescribed original isotropic coordinate identified (the base `F`)
obey a three-way alternative away from equal values of the opposite coordinate. -/
def BranchLaw (s : X) (v : Y) (a b : X) (c d : Y) (r : F) : Prop :=
  ∀ (L : Type (max u w)) [Field L] [Algebra F L] (f : X →ₐ[F] L) (g : Y →ₐ[F] L),
    f s ≠ g v → f a = g c ∨ f b = g d ∨ (f a-g c)*(f b-g d) = algebraMap F L r

variable {F} [CharZero F]

private lemma perturbed_branch {s a b : X} {v c d : Y} {r : F} (hr : r ≠ 0)
    (h : BranchLaw F s v a b c d r) (D : Derivation F X X) (E : Derivation F Y Y) (hev : E v ≠ 0)
    (L : Type (max u w)) [Field L] [Algebra F L] (f : X →ₐ[F] L) (g : Y →ₐ[F] L) :
    (f a = g c ∧ D a = 0 ∧ E c = 0) ∨ (f b = g d ∧ D b = 0 ∧ E d = 0) ∨
    ((f a-g c)*(f b-g d) = algebraMap F L r ∧ ((D a=0 ∧ D b=0) ∨ (E c=0 ∧ E d=0)) ∧
      g (E c) * (f b-g d) + g (E d)*(f a-g c)=0) := by
  let := charZero_of_injective_algebraMap (algebraMap F X).injective
  let := charZero_of_injective_algebraMap (algebraMap F Y).injective
  let := charZero_of_injective_algebraMap (algebraMap F L).injective
  let R := Bi L
  let T := FractionRing R
  let tx := (mapAlgHom f).comp (MixedTaylor.taylorHom D)
  let ty := (mapAlgHom g).comp (MixedTaylor.taylorHom E)
  let A₀ : PowerSeries L →ₐ[F] R := ⟨C, fun c => (PowerSeries.algebraMap_apply (A := PowerSeries L) (r := c)).symm⟩
  let A := A₀.comp tx
  let B₀ : L →ₐ[F] PowerSeries L := ⟨C, fun c => (PowerSeries.algebraMap_apply (A := L) (r := c)).symm⟩
  let B := (mapAlgHom B₀).comp ty
  let I := IsScalarTower.toAlgHom F R T
  have ix : Function.Injective I := IsFractionRing.injective R T
  have Ax z : A z = C (tx z) := rfl
  have By z : B z = map C (ty z) := rfl
  have tx0 z : constantCoeff (tx z) = f z := by simp [tx, mapAlgHom_apply, cm]
  have tx1 z : coeff 1 (tx z) = f (D z) := by simp [tx, mapAlgHom_apply]
  have ty0 z : constantCoeff (ty z) = g z := by simp [ty, mapAlgHom_apply, cm]
  have ty1 z : coeff 1 (ty z) = g (E z) := by simp [ty, mapAlgHom_apply]
  have heq {x : X} {y : Y} (hxy : (I.comp A) x = (I.comp B) y) :
      f x = g y ∧ D x = 0 ∧ E y = 0 := by
    have H : A x = B y := ix hxy
    rw [Ax, By] at H
    have H₀ := congrArg (fun u : R => constantCoeff (constantCoeff u)) H
    have H₁ := congrArg (fun u : R => coeff 1 (constantCoeff u)) H
    have H₂ := congrArg (fun u : R => constantCoeff (coeff 1 u)) H
    exact ⟨by simpa only [constantCoeff_C, cm, tx0, ty0] using H₀,
      by simpa only [constantCoeff_C, cm, coeff_C, tx1, one_ne_zero, if_false, _root_.map_eq_zero] using H₁,
      by simpa only [coeff_C, one_ne_zero, if_false, coeff_map, map_zero, constantCoeff_C, ty1,
        _root_.map_eq_zero] using H₂.symm⟩
  rcases h T (I.comp A) (I.comp B) (fun hh => hev (heq hh).2.2) with hh|hh|hh
  · exact Or.inl (heq hh)
  · exact Or.inr (Or.inl (heq hh))
  right; right
  have H : (A a - B c)*(A b-B d) = algebraMap F R r := by
    apply ix
    simpa only [map_mul, map_sub, AlgHom.commutes, AlgHom.comp_apply] using hh
  have H' : (C (tx a)-map C (ty c))*(C (tx b)-map C (ty d)) = C (C (algebraMap F L r)) := by
    simpa only [R, Bi, Ax, By, PowerSeries.algebraMap_apply] using H
  constructor
  · simpa only [map_mul, map_sub, cm, constantCoeff_C, tx0, ty0] using
      congrArg (fun u : R => constantCoeff (constantCoeff u)) H'
  constructor
  · have hv := formal_velocity (tx a) (tx b) (ty c) (ty d) _ ((map_ne_zero (algebraMap F L)).2 hr) H'
    simpa only [tx1, ty1, _root_.map_eq_zero] using hv
  · have hh := congrArg (fun z : R => constantCoeff (coeff 1 z)) H'
    simp only [coeff_one_mul, map_sub, coeff_map, coeff_C, one_ne_zero, if_false, zero_sub,
      cm, map_mul, map_neg, constantCoeff_C, map_zero, map_add, ty1, tx0, ty0] at hh
    linear_combination -hh

/-- The two elements of the row and column fields are evaluations of the same scalar.
In the application `F = k(t)`, so this is a common *rational function*, not just an
algebraic coincidence on one choice of geometric fiber. -/
def Match (F : Type*) {X Y : Type*} [Field F] [Field X] [Field Y] [Algebra F X] [Algebra F Y]
    (a : X) (c : Y) : Prop := ∃ z : F, a = algebraMap F X z ∧ c = algebraMap F Y z

/-- If on a general fiber both primed endpoint images move, one of the two isotropic
coordinates agrees via a single rational function on the entire product of fibers. -/
theorem scalar_match {s a b : X} {v c d : Y} {r : F} (hr : r ≠ 0)
    (hv : Transcendental F v) (hx : Transcendental F a ∨ Transcendental F b)
    (hy : Transcendental F c ∨ Transcendental F d) (h : BranchLaw F s v a b c d r) :
    Match F a c ∨ Match F b d := by
  let := charZero_of_injective_algebraMap (algebraMap F X).injective
  let := charZero_of_injective_algebraMap (algebraMap F Y).injective
  obtain ⟨D,hD⟩ := FiberDeriv.exists_derivation_list F [a,b]
  obtain ⟨E,hE⟩ := FiberDeriv.exists_derivation_list F [v,c,d]
  have ha : D a ≠ 0 ∨ D b ≠ 0 := hx.imp (fun hx hh => hx (hD a (by simp) hh))
    (fun hx hh => hx (hD b (by simp) hh))
  have hc : E c ≠ 0 ∨ E d ≠ 0 := hy.imp (fun hy hh => hy (hE c (by simp) hh))
    (fun hy hh => hy (hE d (by simp) hh))
  have hev : E v ≠ 0 := fun hh => hv (hE v (by simp) hh)
  rcases ha with ha|hb
  · right; apply ScalarDescent.exists_scalar_of_forall
    intro L _ _ f g
    rcases perturbed_branch hr h D E hev L f g with h|h|h
    · exact (ha h.2.1).elim
    · exact h.1
    · tauto
  · left; apply ScalarDescent.exists_scalar_of_forall
    intro L _ _ f g
    rcases perturbed_branch hr h D E hev L f g with h|h|h
    · exact h.1
    · exact (hb h.2.1).elim
    · tauto

private lemma two_centers {L : Type*} [Field L] {z w : PowerSeries L} (hz : coeff 1 z ≠ 0)
    {r x y x' y' : L} (hr : r ≠ 0)
    (H : (C x - z)*(C y - w) = C r) (H' : (C x' - z)*(C y' - w) = C r) : x = x' ∧ y = y' := by
  let A := C x - z
  let B := C y - w
  let p := x' - x
  let q := y' - y
  change A*B=C r at H
  have H₁ : (A+C p)*(B+C q)=C r := by simpa [A, B, p, q] using H'
  have H₂ : C q * A^2 + (C p*C q)*A + C p*C r=0 := by
    linear_combination A*H₁ - (A+C p)*H
  let a := constantCoeff A
  have hA : coeff 1 A ≠ 0 := by simpa [A, coeff_C] using hz
  have H₀ : q*a^2+(p*q)*a+p*r=0 := by
    simpa only [map_add, map_mul, map_pow, constantCoeff_C, map_zero] using congrArg constantCoeff H₂
  have H₀' := congrArg (C (R := L)) H₀
  simp only [map_add, map_mul, map_pow, map_zero] at H₀'
  have H₃ : (A-C a)*(C q*(A+C a)+C p*C q)=0 := by linear_combination H₂ - H₀'
  have hh : A - C a ≠ 0 := by
    intro h
    have h' := congrArg (coeff 1) h
    simp [hA] at h'
  have H₄ := congrArg (coeff 1) ((mul_eq_zero.mp H₃).resolve_left hh)
  have hq : q=0 := by simpa [coeff_C_mul, coeff_C, hA] using H₄
  have hp : p=0 := by simpa [hq, hr] using H₀
  exact ⟨(sub_eq_zero.mp hp).symm,(sub_eq_zero.mp hq).symm⟩

/-- If *every* pair of images has the same nonzero split norm difference and the
column moves, the row is a single center over the base (not a multivalued center). -/
theorem scalar_center {a b : X} {c d : Y} {r : F} (hr : r ≠ 0) (hc : Transcendental F c)
    (h : ∀ (L : Type (max u w)) [Field L] [Algebra F L] (f : X →ₐ[F] L) (g : Y →ₐ[F] L),
      (f a-g c)*(f b-g d) = algebraMap F L r) :
    (∃ p : F, a = algebraMap F X p) ∧ (∃ q : F, b = algebraMap F X q) := by
  let := charZero_of_injective_algebraMap (algebraMap F Y).injective
  obtain ⟨E,hE⟩ := FiberDeriv.exists_derivation_eq_one F hc
  have hmatches (L : Type u) [Field L] [Algebra F L] (f f' : X →ₐ[F] L) : f a=f' a ∧ f b=f' b := by
    obtain ⟨M,_,_,⟨j⟩,⟨g⟩⟩ := ScalarDescent.exists_common_overfield F L Y
    let R := PowerSeries M
    let T := FractionRing R
    let I := IsScalarTower.toAlgHom F R T
    have hinj : Function.Injective I := IsFractionRing.injective R T
    let u := (mapAlgHom g).comp (MixedTaylor.taylorHom E)
    let A : M →ₐ[F] R := ⟨C, fun _ => PowerSeries.algebraMap_apply.symm⟩
    have HH (φ : X →ₐ[F] M) : (C (φ a)-u c)*(C (φ b)-u d)=C (algebraMap F M r) := by
      have hh := h T ((I.comp A).comp φ) (I.comp u)
      apply hinj
      change I ((A (φ a)-u c)*(A (φ b)-u d)) = I (C (algebraMap F M r))
      rw [show C (algebraMap F M r) = algebraMap F R r by exact PowerSeries.algebraMap_apply.symm,
        I.commutes, map_mul, map_sub, map_sub]
      exact hh
    have hz : coeff 1 (u c) ≠ 0 := by simp [u, mapAlgHom_apply, hE]
    have hcenter := two_centers hz ((map_ne_zero (algebraMap F M)).2 hr) (HH (j.comp f)) (HH (j.comp f'))
    exact ⟨j.injective hcenter.1, j.injective hcenter.2⟩
  exact ⟨(ScalarDescent.exists_scalar_of_forall F a a (fun L _ _ f g => (hmatches L f g).1)).imp
      fun _ h => h.1,
    (ScalarDescent.exists_scalar_of_forall F b b (fun L _ _ f g => (hmatches L f g).2)).imp
      fun _ h => h.1⟩

/-- The alternative in the mixed-dimensional case: a scalar match, or a *single pair*
of rational row coordinates inducing a constant-radius exchange on the whole fiber.
Only the right endpoint maps must move on their original scalar fiber. -/
theorem scalar_match_or_exchange {s a b : X} {v c d : Y} {r : F} (hr : r ≠ 0)
    (hv : Transcendental F v) (hy : Transcendental F c ∨ Transcendental F d)
    (h : BranchLaw F s v a b c d r) :
    Match F a c ∨ Match F b d ∨ ∃ p q : F, a = algebraMap F X p ∧ b = algebraMap F X q ∧
      (algebraMap F Y p - c)*(algebraMap F Y q - d) = algebraMap F Y r := by
  let := charZero_of_injective_algebraMap (algebraMap F Y).injective
  obtain ⟨E,hE⟩ := FiberDeriv.exists_derivation_list F [v,c,d]
  have hev : E v ≠ 0 := fun hh => hv (hE v (by simp) hh)
  have he : E c ≠ 0 ∨ E d ≠ 0 := hy.imp (fun hy hh => hy (hE c (by simp) hh))
    (fun hy hh => hy (hE d (by simp) hh))
  have H := perturbed_branch hr h (0 : Derivation F X X) E hev
  by_cases hc : E c = 0
  · have hd := he.resolve_left (not_not.mpr hc)
    left; apply ScalarDescent.exists_scalar_of_forall
    intro L _ _ f g
    rcases H L f g with h|h|⟨hh,_,hh'⟩
    · exact h.1
    · exact (hd h.2.2).elim
    · have hx : f a = g c := by simpa [hc,hd,sub_eq_zero] using hh'
      exact hx
  by_cases hd : E d = 0
  · right; left; apply ScalarDescent.exists_scalar_of_forall
    intro L _ _ f g
    rcases H L f g with h|h|⟨hh,_,hh'⟩
    · exact (hc h.2.2).elim
    · exact h.1
    · simpa [hd,hc,sub_eq_zero] using hh'
  have hall (L : Type (max u w)) [Field L] [Algebra F L] (f : X →ₐ[F] L) (g : Y →ₐ[F] L) :
      (f a-g c)*(f b-g d) = algebraMap F L r := by
    rcases H L f g with h|h|h
    · exact (hc h.2.2).elim
    · exact (hd h.2.2).elim
    · exact h.1
  right; right
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hy.elim (fun hy => scalar_center hr hy hall) (fun hy => scalar_center
    (a := b) (b := a) (d := c) hr hy (by intros; rw [mul_comm]; apply hall) |>.symm)
  refine ⟨p,q,hp,hq,?_⟩
  obtain ⟨L,_,_,⟨f⟩,⟨g⟩⟩ := ScalarDescent.exists_common_overfield F X Y
  apply_fun g using g.injective
  simpa only [hp, hq, map_mul, map_sub, AlgHom.commutes] using hall L f g

end
end Erdos104.MixedFiber
