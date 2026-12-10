import Submission.PlaneRows31

/-! # One chart for a common trajectory curve and all (possibly external) competitors -/

namespace Erdos101.Trajectory31
open Polynomial TauCeti
open scoped Polynomial.Bivariate
variable {I k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The chosen chart normalizes just the named curve. The other equations remain honest exact
irreducible trajectory generators without requiring one direction to be regular for infinitely
many equations. -/
structure CommonChart (x y : I → F) (raw : I → k[X][Y]) (d : ℕ) (w : I) where
  c : k
  good : Shear31.GoodSlope c (raw w)
  model : ∀ i, Implicit (x i) (y i) d (raw i)
  free : ∀ i, NoLine k (x i) (y i)
  exactConst : IsIntegrallyClosedIn k F

variable {x y : I → F} {raw : I → k[X][Y]} {d : ℕ} {w : I}

noncomputable def commonChart [Infinite k] (hconst : IsIntegrallyClosedIn k F)
    (model : ∀ i, Implicit (x i) (y i) d (raw i)) (free : ∀ i, NoLine k (x i) (y i)) (w : I) :
    CommonChart x y raw d w :=
  let ec := Shear31.exists_goodSlope (model w).irred.ne_zero
  ⟨ec.choose, ec.choose_spec, model, free, hconst⟩

namespace CommonChart
variable (R : CommonChart x y raw d w)

noncomputable abbrev xcoord (i : I) := x i - algebraMap k F R.c*y i
noncomputable abbrev main := Shear31.monicShear R.c (raw w)
noncomputable abbrev other (i : I) := Shear31.shear R.c (raw i)

include R in
lemma raw_bound (i : I) : Shear31.totalDegree (raw i) ≤ 2*d :=
  (Shear31.totalDegree_le_two_mul_max _).trans (Nat.mul_le_mul_left _ (max_le (R.model i).deg_y (R.model i).deg_x))

lemma main_model [CharZero k] : Implicit (R.xcoord w) (y w) (2*d) R.main :=
  ((R.model w).normalized (R.free w) R.exactConst R.good).1

lemma main_degree : R.main.Monic ∧ 2 ≤ R.main.natDegree ∧ R.main.natDegree ≤ 2*d ∧
    R.main.natDegree = Shear31.totalDegree R.main :=
  ⟨R.good.isMonicOfDegree.monic,
    ((R.model w).nonlinear (R.free w)).trans R.good.isMonicOfDegree.natDegree_eq.ge,
    R.good.isMonicOfDegree.natDegree_eq.le.trans (R.raw_bound w),
    R.good.isMonicOfDegree.natDegree_eq.trans R.good.totalDegree_eq.symm⟩

lemma other_model (i : I) : Implicit (R.xcoord i) (y i) (2*d) (R.other i) := by
  have hi : Irreducible (R.other i) := (MulEquiv.irreducible_iff _).mpr (R.model i).irred
  have he : aevalAeval (R.xcoord i) (y i) (R.other i) = 0 :=
    (Shear31.aevalAeval_shear_sub ..).trans (R.model i).eval_zero
  have hdeg : Shear31.totalDegree (R.other i) ≤ 2*d := (Shear31.totalDegree_shear ..).le.trans (R.raw_bound i)
  exact ⟨hi,he,(Shear31.natDegree_le_totalDegree _).trans hdeg,
    (Shear31.natDegree_swap_le_totalDegree _).trans hdeg,
    relation_ideal (((R.free i).shear R.c).trans_x R.exactConst) hi he⟩

/-- The common equation after the coordinate change defines the original static visiting test. -/
lemma main_static {A : Type*} [CommRing A] [Algebra k A] (a b : A) :
    aevalAeval (a-algebraMap k A R.c*b) b R.main = 0 ↔ aevalAeval a b (raw w) = 0 :=
  Shear31.aevalAeval_monicShear_sub_eq_zero_iff _ _ R.good.eval_ne_zero

lemma other_static {A : Type*} [CommRing A] [Algebra k A] (a b : A) (i : I) :
    aevalAeval (a-algebraMap k A R.c*b) b (R.other i) = aevalAeval a b (raw i) :=
  Shear31.aevalAeval_shear_sub ..

lemma same_iff_dvd (i : I) : Associated (raw w) (raw i) ↔ R.main ∣ R.other i := by
  rw [← (R.model w).irred.dvd_irreducible_iff_associated (R.model i).irred]
  change raw w ∣ raw i ↔ Shear31.monicShear R.c (raw w) ∣ Shear31.shear R.c (raw i)
  rw [R.good.monicShear_eq]
  have hu : IsUnit (CC (↑R.good.unit⁻¹ : k) : k[X][Y]) :=
    (R.good.unit⁻¹.isUnit).map (algebraMap k k[X][Y])
  rw [hu.mul_left_dvd]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_, (congrArg (Shear31.shear R.c) hp).trans (map_mul ..)⟩
  · rintro ⟨p,hp⟩
    use (Shear31.shear R.c).symm p
    apply (Shear31.shear R.c).injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hp


lemma main_row (i : I) : aevalAeval (R.xcoord i) (y i) R.main = 0 ↔ Associated (raw w) (raw i) := by
  rw [R.main_static, ← (R.model i).assoc_test (R.model w).irred]
  exact ⟨Associated.symm,Associated.symm⟩

/-- The main equation generates the ideal at every row whose raw curve equals the common curve. -/
lemma main_generator (i : I) (h : Associated (raw w) (raw i)) (p : k[X][Y]) :
    aevalAeval (R.xcoord i) (y i) p = 0 ↔ R.main ∣ p :=
  relation_ideal (((R.free i).shear R.c).trans_x R.exactConst)
    (R.good.irreducible_iff.mpr (R.model w).irred) ((R.main_row i).mpr h) p

lemma other_natDegree_pos (i : I) : 0 < (R.other i).natDegree := by
  let H := R.other_model i
  have hx := ((R.free i).shear R.c).trans_x R.exactConst
  change Transcendental k (R.xcoord i) at hx
  apply Nat.pos_of_ne_zero
  intro hd
  have hc := eq_C_of_natDegree_eq_zero hd
  have hz := H.eval_zero
  rw [hc, aevalAeval_C] at hz
  have hc0 : (R.other i).coeff 0 = 0 := (transcendental_iff_injective.mp hx) (hz.trans (map_zero _).symm)
  exact H.irred.ne_zero (hc.trans (by rw [hc0, map_zero]))

lemma generic_irreducible (i : I) : Irreducible ((R.other i).map (algebraMap k[X] (RatFunc k))) :=
  (((R.other_model i).irred.isPrimitive (R.other_natDegree_pos i).ne').irreducible_iff_irreducible_map_fraction_map).mp (R.other_model i).irred

lemma other_separable [CharZero k] (i : I) : ((R.other i).map (algebraMap k[X] (RatFunc k))).Separable :=
  (R.generic_irreducible i).separable

/-- A nonmonic comparison equation still has nonzero fiber at each constant abscissa. -/
lemma other_fiber_ne_zero (i : I) (a : k) : (R.other i).map (aeval a).toRingHom ≠ 0 := by
  intro he
  have hprim := (R.other_model i).irred.isPrimitive (R.other_natDegree_pos i).ne'
  apply (irreducible_X_sub_C a).not_isUnit
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp hprim)
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro j
  apply dvd_iff_isRoot.mpr
  simpa only [Polynomial.IsRoot, coeff_map, coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_aeval_eq_eval] using congrArg (fun p : k[X] => p.coeff j) he

end CommonChart
end Erdos101.Trajectory31
#print axioms Erdos101.Trajectory31.CommonChart.main_model
#print axioms Erdos101.Trajectory31.CommonChart.main_generator
#print axioms Erdos101.Trajectory31.CommonChart.other_fiber_ne_zero
