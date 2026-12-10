import Submission.Tangent18

/-! A generic point and nonzero curvature for a nonlinear plane curve in characteristic zero.
The construction of the differential using Kähler bases and formally étale base change is
adapted from the Tau Ceti contributors, `FieldTheory/FunctionField/Differential/Kaehler.lean`
and `RingTheory/Kaehler/FormallyEtale.lean` (Apache 2.0). -/
namespace Erdos101.TangentField28
noncomputable section
open Module Polynomial KaehlerDifferential IntermediateField
open scoped Polynomial.Bivariate IntermediateField nonZeroDivisors
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

section Deriv
variable (D : Derivation k K K)

/-- Field of functions annihilated by a scalar-valued derivation. -/
def constField : IntermediateField k K where
  carrier := {y | D y = 0}
  algebraMap_mem' := D.map_algebraMap
  add_mem' {a b} ha hb := by change D (a+b)=0; simp [show D a=0 from ha,show D b=0 from hb]
  mul_mem' {a b} ha hb := by change D (a*b) = 0; simp [D.leibniz,show D a = 0 from ha,show D b = 0 from hb]
  inv_mem' {a} ha := by change D a⁻¹ = 0; simp [D.leibniz_inv,show D a = 0 from ha]

/-- All elements algebraic over any constant-field extension are constants, in char 0. -/
lemma kill_alg [CharZero k] {C : IntermediateField k K} (hC : C ≤ constField D)
    {y : K} (hy : IsAlgebraic C y) : D y = 0 := by
  let d : Derivation C K K := {
    toFun := D
    map_add' := map_add D
    map_smul' := fun c a => by
      have hc : D (algebraMap C K c) = 0 := hC c.2
      simp only [Algebra.smul_def,D.leibniz,Algebra.algebraMap_self,hc,mul_zero,add_zero, RingHom.id_apply]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have h := d.comp_aeval_eq y (minpoly C y)
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C y))

lemma algClosed_range [IsAlgClosed k] {z : K} (h : IsAlgebraic k z) :
    ∃ a : k, algebraMap k K a = z := by
  apply IntermediateField.mem_bot.mp
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)]
  exact mem_algebraicClosure_iff.mpr h

variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
/-- The generic affine abscissa. -/
noncomputable abbrev coordX (k K : Type*) [Field k] [Field K] [Algebra (RatFunc k) K] : K :=
  algebraMap (RatFunc k) K RatFunc.X

lemma coordX_tr : Transcendental k (coordX k K) :=
  (transcendental_algebraMap_iff (R := k) (algebraMap (RatFunc k) K).injective).mpr
    RatFunc.transcendental_X

variable [CharZero k] [Algebra.IsAlgebraic (RatFunc k) K]

lemma exact_constants [IsAlgClosed k] (hx : D (coordX k K) ≠ 0) {z : K} (hz : D z = 0) :
    ∃ c : k, algebraMap k K c = z := by
  apply algClosed_range
  by_contra h
  have hzx : IsAlgebraic k⟮(RatFunc.X : RatFunc k)⟯ z := by
    rw [RatFunc.adjoin_X]
    exact (isAlgebraic_ringHom_iff_of_comp_eq (IntermediateField.topEquiv (F := k) (E := RatFunc k))
      (RingHom.id K) Function.injective_id rfl).mp (Algebra.IsAlgebraic.isAlgebraic z)
  have hxz : IsAlgebraic k⟮z⟯ (coordX k K) :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton RatFunc.transcendental_X h
      (isAlgebraic_adjoin_iff.mp hzx))
  exact hx (kill_alg D (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz)) hxz)

private def etaleBasis (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (b : Basis Unit S Ω[S⁄R]) : Basis Unit T Ω[T⁄R] :=
  (b.baseChange T).map (tensorKaehlerEquivOfFormallyEtale R S T)
private lemma etaleBasis_apply (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (b : Basis Unit S Ω[S⁄R]) : etaleBasis R S T b () = KaehlerDifferential.map R R S T (b ()) := by
  simp [etaleBasis,KaehlerDifferential.mapBaseChange_tmul]

/-- Derivative exists on an arbitrary algebraic extension (including an algebraic closure)
of `k(X)`. No compatibility choices across separately constructed finite splitting fields. -/
theorem exists_deriv : ∃ D : Derivation k K K, D (coordX k K) = 1 := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (k[X])⁰
  let b := etaleBasis k k[X] (RatFunc k)
    ((Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm)
  have he : b () = KaehlerDifferential.D k (RatFunc k) RatFunc.X := by
    dsimp only [b]; rw [etaleBasis_apply]; simp [KaehlerDifferential.map_D,RatFunc.algebraMap_X]
  have : Algebra.FormallyEtale (RatFunc k) K := Algebra.FormallyEtale.of_isSeparable _ _
  let c := etaleBasis k (RatFunc k) K b
  have hf : c () = KaehlerDifferential.D k K (coordX k K) := by
    dsimp only [c]; rw [etaleBasis_apply,he,KaehlerDifferential.map_D]
  refine ⟨(c.coord ()).compDer (KaehlerDifferential.D k K),?_⟩
  change c.coord () (KaehlerDifferential.D k K (coordX k K)) = 1
  rw [←hf]; simp

/-- Nonzero curvature at a generic point not in the rational `x`-line. -/
lemma nonzero_curvature [IsAlgClosed k] (D : Derivation k K K) (hx : D (coordX k K) = 1)
    {y : K} (hy : y ∉ (algebraMap (RatFunc k) K).range) : D (D y) ≠ 0 := by
  intro h
  have hx' : D (coordX k K) ≠ 0 := hx ▸ one_ne_zero
  obtain ⟨a,ha⟩ := exact_constants D hx' h
  have hb : D (y-(algebraMap k K a)*(coordX k K)) = 0 := by
    rw [map_sub,D.leibniz,D.map_algebraMap,hx,smul_eq_mul,mul_one,smul_zero,add_zero,ha,sub_self]
  obtain ⟨b,hb⟩ := exact_constants D hx' hb
  apply hy
  refine ⟨(algebraMap k (RatFunc k) a)*RatFunc.X+(algebraMap k (RatFunc k) b),?_⟩
  simp only [map_add,map_mul, ← IsScalarTower.algebraMap_apply]
  change (algebraMap k K a)*coordX k K+(algebraMap k K b)=y
  rw [hb]; ring

end Deriv

/-- Top homogeneous part of `F` of total degree `d`, evaluated at `(1,M)`. -/
def topForm (F : k[X][Y]) (d : ℕ) : k[X] :=
  ∑ i ∈ Finset.range (d+1), monomial i ((F.coeff i).coeff (d-i))

lemma topForm_ne_zero (F : k[X][Y]) (d : ℕ) (hmo : F.Monic) (hd : F.natDegree = d) :
    topForm F d ≠ 0 := by
  have h : (topForm F d).coeff d = 1 := by
    simp only [topForm,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_eq_single d] <;> simp_all [← hd, coeff_natDegree]
  intro h0; simp [h0] at h

/-- Pullback to `Y=mX+b` has degree `d`, not merely at most `d`, for a transcendental slope.
This formulation is the actual `slice` used in `Tangent18`. -/
theorem slice_degree (F : k[X][Y]) (d : ℕ) (m b : K) (hm : Transcendental k m)
    (hmo : F.Monic) (hd : F.natDegree = d) (hxy : ∀ i ≤ d, (F.coeff i).natDegree ≤ d-i) :
    (F.eval₂ (mapRingHom (algebraMap k K)) (C m * X + C b)).natDegree = d := by
  have hlin : (C m * X + C b).natDegree ≤ 1 := (natDegree_add_le _ _).trans <|
    max_le (natDegree_mul_le.trans (by simp)) (by simp)
  have hpow (i : ℕ) : ((C m * X + C b)^i).natDegree ≤ i :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left i hlin)
  have hmap (i : ℕ) (hi : i ≤ d) : ((F.coeff i).map (algebraMap k K)).natDegree ≤ d-i :=
    natDegree_map_le.trans (hxy i hi)
  rw [eval₂_eq_sum_range, hd]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hil : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact natDegree_mul_le.trans ((Nat.add_le_add (hmap i hil) (hpow i)).trans
      (Nat.sub_add_cancel hil).le)
  · have htop : aeval m (topForm F d) ≠ 0 := fun h => hm ⟨_,topForm_ne_zero F d hmo hd,h⟩
    convert htop using 1
    simp only [topForm, map_sum, aeval_monomial, finsetSum_coeff, coe_mapRingHom]
    apply Finset.sum_congr rfl; intro i hi
    have hil : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hp : ((C m * X + C b)^i).coeff i = m^i := by
      simpa [coeff_add,coeff_C_mul] using coeff_pow_of_natDegree_le (m := i) hlin
    have h := coeff_mul_add_eq_of_natDegree_le (hmap i hil) (hpow i)
    rw [Nat.sub_add_cancel hil, hp, coeff_map] at h
    exact h

/-- The specialization of the generic polynomial at a root in the algebraic closure of k(X)
is exactly the usual affine bivariate point condition. -/
lemma at_genericX [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    (F : k[X][Y]) (y : K) :
    aeval y (F.map (algebraMap k[X] (RatFunc k))) =
      (F.map (aeval (coordX k K)).toRingHom).eval y := by
  rw [aeval_def,eval₂_eq_eval_map,Polynomial.map_map]
  congr 2; ext c <;> simp [coordX, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

/-- Algebraic closure of `k(X)`: generic ordinary tangent data required by `Tangent18`.
Choosing `K := AlgebraicClosure (RatFunc k)` supplies all field instances. -/
theorem generic_parameters [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] [IsAlgClosed K]
    (F : k[X][Y]) (hmo : F.Monic) (hir : Irreducible F) (d : ℕ) (hd : F.natDegree = d)
    (hd2 : 2 ≤ d) (hxy : ∀ i ≤ d, (F.coeff i).natDegree ≤ d-i) :
    let x := coordX k K
    ∃ (D : Derivation k K K) (y : K), D x = 1 ∧ D (D y) ≠ 0 ∧
      Transcendental k x ∧ Transcendental k (D y) ∧
      (F.map (aeval x).toRingHom).eval y = 0 ∧
      (F.eval₂ (mapRingHom (algebraMap k K)) (C (D y) * X + C (y-D y*x))).natDegree = d := by
  let p := F.map (algebraMap k[X] (RatFunc k))
  have hp : Irreducible p := hmo.irreducible_iff_irreducible_map_fraction_map.mp hir
  have hpd : p.natDegree = d := (hmo.natDegree_map _).trans hd
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K p (degree_pos_of_irreducible hp).ne'
  have hy' : y ∉ (algebraMap (RatFunc k) K).range := fun h =>
    hp.aeval_ne_zero_of_natDegree_ne_one (by omega) h hy
  obtain ⟨D,hD⟩ := exists_deriv (k := k) (K := K)
  have hcurv := nonzero_curvature D hD hy'
  have htr : Transcendental k (D y) := fun h => by
    obtain ⟨a,h⟩ := algClosed_range h
    exact hcurv (h ▸ D.map_algebraMap a)
  exact ⟨D,y,hD,hcurv,coordX_tr,htr,(at_genericX F y) ▸ hy,
    slice_degree F d (D y) _ htr hmo hd hxy⟩

#print axioms generic_parameters

open Erdos101.Tangent18

lemma coprime_generic {f g : Bi k} (hf : f.Monic) (hi : Irreducible f)
    (hg : g.Monic) (hj : Irreducible g) (hne : f ≠ g) : IsCoprime (genericFiber f) (genericFiber g) := by
  have h1 : Irreducible (genericFiber f) := hf.irreducible_iff_irreducible_map_fraction_map.mp hi
  have h2 : Irreducible (genericFiber g) := hg.irreducible_iff_irreducible_map_fraction_map.mp hj
  apply h1.coprime_iff_not_dvd.mpr
  intro h
  apply hne
  apply Polynomial.map_injective (algebraMap k[X] (FractionRing k[X])) (IsFractionRing.injective ..)
  exact eq_of_monic_of_associated (hf.map _) (hg.map _) (associated_of_dvd_dvd h (h1.dvd_symm h2 h))

/-- Over a single algebraic closure of `k(X)`, there is a tangent line through the
transcendental point `(r,m*r+b)` on the curve, with `r ≠ x`, ordinary contact at `x`,
transverse elsewhere, transverse to every OTHER irreducible monic plane curve and
containing NO constant point simultaneously. -/
theorem generic_tangent [CharZero k] [IsAlgClosed k] (f : Bi k) (hf : f.Monic) (hi : Irreducible f)
    (d : ℕ) (hd : f.natDegree = d) (hd3 : 3 ≤ d) (hxy : ∀ i ≤ d, (f.coeff i).natDegree ≤ d-i) :
    let K := AlgebraicClosure (RatFunc k)
    ∃ x m b r : K, let H := slice f m b
      Transcendental k x ∧ Transcendental k r ∧ Transcendental k m ∧ r ≠ x ∧
      H.natDegree = d ∧ H.eval r = 0 ∧ H.eval x = 0 ∧ H.derivative.eval x = 0 ∧
      H.derivative.derivative.eval x ≠ 0 ∧ (∀ u, H.eval u = 0 → H.derivative.eval u = 0 → u = x) ∧
      (∀ c e : k, m*algebraMap k K c + b ≠ algebraMap k K e) ∧
      ∀ g : Bi k, g.Monic → Irreducible g → f ≠ g → ∀ u : K,
        (slice g m b).eval u = 0 → (slice g m b).derivative.eval u ≠ 0 := by
  let K := AlgebraicClosure (RatFunc k)
  let x : K := coordX k K
  obtain ⟨D,y,hx,hcur,htx,htm,hfxy,hdeg⟩ := generic_parameters (K := K) f hf hi d hd (by omega) hxy
  let m := D y
  let b := y-m*x
  have hob : point f x y = 0 := hfxy
  have hs : Irreducible (genericFiber f) := hf.irreducible_iff_irreducible_map_fraction_map.mp hi
  obtain ⟨hit,hit',hit'',uniq⟩ := ordinary_at_generic D hx hcur hf hs.separable hob
  obtain ⟨r,hne,hr⟩ := residual_root (slice f m b) (hdeg ▸ hd3) x hit''
  have dx : D x ≠ 0 := (show D x = 1 from hx) ▸ one_ne_zero
  have hb : D b = -x*D m := by simp [b, m, Derivation.leibniz, show D x=1 from hx, smul_eq_mul]; ring
  exact ⟨x,m,b,r,htx,trans_of_tangent hcur hb dx hf hr,htm,hne,hdeg,hr,hit,hit',hit'',uniq,
    marked_not_concurrent hcur hb dx,fun g hg hj ne _ hu =>
      other_simple hcur hb dx hf hg (Irreducible.separable
        (hg.irreducible_iff_irreducible_map_fraction_map.mp hj)) (coprime_generic hf hi hg hj ne) hit hu⟩

#print axioms generic_tangent
end
end Erdos101.TangentField28
