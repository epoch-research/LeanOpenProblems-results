import Mathlib

/-! Real split coordinates in iterated ultraproducts. All maps commute with the
actual diagonal inclusions. In particular nonconstant points in a real plane
give *two* transcendental split coordinates, not just one. -/

namespace Erdos104.SplitGerms
noncomputable section
open Filter Polynomial

abbrev G {α : Type*} (u : Ultrafilter α) (T : Type*) := Germ (u : Filter α) T

/-- The actual diagonal, i.e. the constant germ, as a ring map. -/
def diag {α T : Type*} [Semiring T] (u : Ultrafilter α) : T →+* G u T where
  toFun := Germ.const
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Apply a ring map to representatives without choosing them. -/
def up {α R S : Type*} [Semiring R] [Semiring S] (u : Ultrafilter α) (f : R →+* S) :
    G u R →+* G u S where
  toFun := Germ.map f
  map_one' := congrArg Germ.const f.map_one
  map_zero' := congrArg Germ.const f.map_zero
  map_add' x y := Germ.inductionOn₂ x y fun x y => Germ.coe_eq.2 <|
    .of_forall fun i => f.map_add (x i) (y i)
  map_mul' x y := Germ.inductionOn₂ x y fun x y => Germ.coe_eq.2 <|
    .of_forall fun i => f.map_mul (x i) (y i)

@[simp] theorem up_diag {α R S : Type*} [Semiring R] [Semiring S] (u : Ultrafilter α)
    (f : R →+* S) (x : R) : up u f (diag u x) = diag u (f x) := rfl

/-- A field with genuine Cartesian complex coordinates. Kept unbundled from
`Algebra` instances, so the two different inclusions (reals and inner germs)
can be used without instance diamonds. -/
structure Plane (R C : Type*) [Field R] [Field C] where
  emb : R →+* C
  I : C
  sq_I : I^2 = -1
  conj : C →+* C
  re : C → R
  im : C → R
  leftRe : ∀ x y, re (emb x + emb y * I) = x
  leftIm : ∀ x y, im (emb x + emb y * I) = y
  rightInv : ∀ z, emb (re z) + emb (im z) * I = z
  conjEmb : ∀ x, conj (emb x) = emb x
  conjI : conj I = -I

/-- Ordinary complex numbers with their usual unit imaginary and conjugation. -/
def standard : Plane ℝ ℂ where
  emb := Complex.ofRealHom
  I := Complex.I
  sq_I := Complex.I_sq
  conj := starRingEnd ℂ
  re := Complex.re
  im := Complex.im
  leftRe x y := by simp
  leftIm x y := by simp
  rightInv := Complex.re_add_im
  conjEmb x := by simp
  conjI := Complex.conj_I

namespace Plane
variable {R C : Type*} [Field R] [Field C] (p : Plane R C)

def z (x y : R) : C := p.emb x + p.emb y*p.I
def w (x y : R) : C := p.emb x - p.emb y*p.I

@[simp] theorem re_z (x y : R) : p.re (p.z x y) = x := p.leftRe ..
@[simp] theorem im_z (x y : R) : p.im (p.z x y) = y := p.leftIm ..
@[simp] theorem z_re_im (t : C) : p.z (p.re t) (p.im t) = t := p.rightInv ..

theorem w_eq_z (x y : R) : p.w x y = p.z x (-y) := by simp [w,z,sub_eq_add_neg]
@[simp] theorem re_w (x y : R) : p.re (p.w x y) = x := by rw [w_eq_z,re_z]
@[simp] theorem im_w (x y : R) : p.im (p.w x y) = -y := by rw [w_eq_z,im_z]
@[simp] theorem conj_z (x y : R) : p.conj (p.z x y) = p.w x y := by
  simp [w,z,p.conjEmb,p.conjI,sub_eq_add_neg]
@[simp] theorem conj_w (x y : R) : p.conj (p.w x y) = p.z x y := by
  simp [w,z,p.conjEmb,p.conjI]

theorem involutive : Function.Involutive p.conj := by
  intro t
  obtain ⟨x,y,rfl⟩ : ∃ x y, p.z x y = t := ⟨_,_,p.z_re_im t⟩
  simp

/-- Conjugation really is a field automorphism. -/
def sigma : C ≃+* C := RingEquiv.ofBijective p.conj p.involutive.bijective

@[simp] theorem sigma_apply (x : C) : p.sigma x = p.conj x := rfl

theorem fixed_iff [CharZero R] (t : C) : p.conj t = t ↔ t ∈ Set.range p.emb := by
  refine ⟨fun h => ?_, fun ⟨x,hx⟩ => hx ▸ p.conjEmb x⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y, p.z x y = t := ⟨_,_,p.z_re_im t⟩
  have hn : -y = y := by simpa using congrArg p.im h
  obtain rfl : y = 0 := by linear_combination (norm := ring_nf) -hn / 2
  exact ⟨x, by simp [z]⟩

theorem z_inj {x y x' y' : R} : p.z x y = p.z x' y' ↔ x=x' ∧ y=y' :=
  ⟨fun h => ⟨by simpa using congrArg p.re h,by simpa using congrArg p.im h⟩,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem w_inj {x y x' y' : R} : p.w x y = p.w x' y' ↔ x=x' ∧ y=y' := by
  simp only [w_eq_z,z_inj,neg_inj]

/-- Exact squared-distance identity; includes coincident points. -/
theorem chord (x y a b : R) :
    (p.z x y-p.z a b)*(p.w x y-p.w a b) = p.emb ((x-a)^2+(y-b)^2) := by
  simp only [z,w,map_add,map_pow,map_sub]
  linear_combination (-(p.emb y-p.emb b)^2) * p.sq_I

/-- Ultrafilter extension of the full real/complex pair. -/
def germ {α : Type*} (u : Ultrafilter α) : Plane (G u R) (G u C) where
  emb := up u p.emb
  I := diag u p.I
  sq_I := by simpa only [map_pow,map_neg,map_one] using congrArg (diag u) p.sq_I
  conj := up u p.conj
  re := Germ.map p.re
  im := Germ.map p.im
  leftRe x y := Germ.inductionOn₂ x y fun x y => Germ.coe_eq.2 <|
    .of_forall fun i => p.leftRe (x i) (y i)
  leftIm x y := Germ.inductionOn₂ x y fun x y => Germ.coe_eq.2 <|
    .of_forall fun i => p.leftIm (x i) (y i)
  rightInv t := Germ.inductionOn t fun t => Germ.coe_eq.2 <|
    .of_forall fun i => p.rightInv (t i)
  conjEmb t := Germ.inductionOn t fun t => Germ.coe_eq.2 <|
    .of_forall fun i => p.conjEmb (t i)
  conjI := congrArg (diag u) p.conjI

variable {α : Type*} (u : Ultrafilter α)
@[simp] theorem germ_re_diag (t : C) : (p.germ u).re (diag u t) = diag u (p.re t) := rfl
@[simp] theorem germ_im_diag (t : C) : (p.germ u).im (diag u t) = diag u (p.im t) := rfl
@[simp] theorem germ_conj_diag (t : C) : (p.germ u).conj (diag u t) = diag u (p.conj t) := rfl
@[simp] theorem germ_z_diag (x y : R) : (p.germ u).z (diag u x) (diag u y) = diag u (p.z x y) := rfl
@[simp] theorem germ_w_diag (x y : R) : (p.germ u).w (diag u x) (diag u y) = diag u (p.w x y) := rfl
end Plane

section Fields
variable {α T : Type*} [Field T] (u : Ultrafilter α)

theorem field_charZero [CharZero T] : CharZero (G u T) :=
  (RingHom.charZero_iff ((diag (T:=T) u).injective)).mp inferInstance

/-- Algebraic closedness transfers without any cardinality hypothesis.
Lift the coefficients of an arbitrary monic irreducible polynomial and choose a
root on the set where its positive leading index still has coefficient one. -/
theorem field_isAlgClosed [IsAlgClosed T] : IsAlgClosed (G u T) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  let f := Germ.coeRingHom (α:=α) (R:=T) (u : Filter α)
  obtain ⟨q,hq⟩ := Polynomial.map_surjective f (fun x => Germ.inductionOn x fun y => ⟨y,rfl⟩) p
  let qj (j:α) := q.map (Pi.evalRingHom (fun _ : α => T) j)
  have hd : 0 < p.natDegree := by
    have hh := degree_pos_of_irreducible hi
    rw [degree_eq_natDegree hi.ne_zero] at hh
    exact_mod_cast hh
  have hcoeff : (q.coeff p.natDegree : G u T) = (1:T) := by
    change f (q.coeff p.natDegree) = 1
    rw [← coeff_map,hq,hm.coeff_natDegree]
  have hex : ∀ᶠ j in (u : Filter α), ∃ r, (qj j).eval r = 0 := by
    filter_upwards [Germ.coe_eq.mp hcoeff] with j hj
    have hn : (qj j).coeff p.natDegree ≠ 0 := by
      simp only [qj,coeff_map]
      change q.coeff p.natDegree j ≠ 0
      simpa only [show q.coeff p.natDegree j = 1 from hj] using (one_ne_zero : (1:T) ≠ 0)
    have hpos : 0 < (qj j).natDegree := hd.trans_le (le_natDegree_of_ne_zero hn)
    apply IsAlgClosed.exists_root
    rw [degree_eq_natDegree (by intro h; simp [h] at hpos)]
    exact_mod_cast hpos.ne'
  let x (j:α) := if h:∃r,(qj j).eval r=0 then h.choose else 0
  have hx : ∀ᶠ j in (u : Filter α), (qj j).eval (x j)=0 :=
    hex.mono fun j hj => by simpa only [x,dif_pos hj] using hj.choose_spec
  refine ⟨f x,?_⟩
  rw [← hq, eval_map, eval₂_hom]
  apply Germ.coe_eq.2
  filter_upwards [hx] with j hj
  change q.eval x j = 0
  change (q.map (Pi.evalRingHom (fun _ : α => T) j)).eval
    ((Pi.evalRingHom (fun _ : α => T) j) x) = 0 at hj
  rwa [eval_map,eval₂_hom] at hj

/-- In an extension of an algebraically closed field, transcendental is
exactly outside the base. -/
theorem transcendental_iff_outside {k L : Type*} [Field k] [IsAlgClosed k] [Field L]
    [Algebra k L] (x : L) : Transcendental k x ↔ x ∉ Set.range (algebraMap k L) := by
  refine ⟨fun ht ⟨s,hs⟩ => ht (hs ▸ isAlgebraic_algebraMap s), fun hh ha => hh ?_⟩
  have h := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L),IntermediateField.mem_bot] at h
  exact h
end Fields

namespace Plane
variable {α R C : Type*} [Field R] [Field C] (p : Plane R C) (u : Ultrafilter α)

/-- A split coordinate is diagonal if and only if the *whole* real point is. -/
theorem z_diagonal_iff (x y : G u R) :
    (p.germ u).z x y ∈ Set.range (diag u) ↔ x ∈ Set.range (diag u) ∧ y ∈ Set.range (diag u) := by
  refine ⟨fun ⟨t,ht⟩ => ?_,?_⟩
  · exact ⟨⟨p.re t,by simpa using congrArg (p.germ u).re ht⟩,
       ⟨p.im t,by simpa using congrArg (p.germ u).im ht⟩⟩
  · rintro ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩
    exact ⟨p.z s t,rfl⟩

theorem w_diagonal_iff (x y : G u R) :
    (p.germ u).w x y ∈ Set.range (diag u) ↔ x ∈ Set.range (diag u) ∧ y ∈ Set.range (diag u) := by
  refine ⟨fun ⟨t,ht⟩ => ?_,?_⟩
  · have : diag u (-p.im t) = y := by
      have h : diag u (p.im t) = -y := by simpa using congrArg (p.germ u).im ht
      simp only [map_neg,h,neg_neg]
    exact ⟨⟨p.re t,by simpa using congrArg (p.germ u).re ht⟩,⟨-p.im t,this⟩⟩
  · rintro ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩
    exact ⟨p.w s t,rfl⟩

/-- If at least one real coordinate is transcendental over the real diagonal,
then **both** split coordinates are transcendental over the complex diagonal.
Compatible with any algebra instances implementing the actual constant germs. -/
theorem moving [IsAlgClosed C] [Algebra R (G u R)] [Algebra C (G u C)]
    (hR : ∀ r : R, algebraMap R (G u R) r = diag u r)
    (hC : ∀ t : C, algebraMap C (G u C) t = diag u t)
    (x y : G u R) (hxy : Transcendental R x ∨ Transcendental R y) :
    Transcendental C ((p.germ u).z x y) ∧ Transcendental C ((p.germ u).w x y) := by
  have h : ¬(x ∈ Set.range (diag u) ∧ y ∈ Set.range (diag u)) := by
    rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    rw [← hR, ← hR] at hxy
    exact hxy.elim (· (isAlgebraic_algebraMap a)) (· (isAlgebraic_algebraMap b))
  rw [transcendental_iff_outside,transcendental_iff_outside]
  have he : (algebraMap C (G u C)) = diag u := RingHom.ext hC
  rw [he,p.z_diagonal_iff,p.w_diagonal_iff]
  exact ⟨h,h⟩
end Plane

end
end Erdos104.SplitGerms
