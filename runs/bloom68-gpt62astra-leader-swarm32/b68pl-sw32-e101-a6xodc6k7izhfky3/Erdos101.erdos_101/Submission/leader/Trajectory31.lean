import FormalConjecturesUtil
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import Submission.Shear31

/-! # Uniform degree of affine plane trajectories in one bounded function space -/

namespace Erdos101.Trajectory31
open Polynomial IntermediateField TauCeti AlgebraicGeometry
open scoped Polynomial.Bivariate nonZeroDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem mem_poles (hF : IsFunctionField k F) (u : Fˣ) :
    (u : F) ∈ riemannRochSpace (Divisor.poles hF u) := by
  apply (mem_riemannRochSpace_units_iff hF).mpr
  rw [← Divisor.zeros_sub_poles, sub_add_cancel]
  exact WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF u)

/-- A single effective divisor bounds all linear combinations of trajectory-coordinate numerators. -/
theorem common_divisor (hF : IsFunctionField k F) (V : Submodule k F) (hV : V.FG) :
    ∃ D : Divisor k F, 0 ≤ D ∧ V ≤ riemannRochSpace D := by
  classical
  obtain ⟨T,h⟩ := hV
  let d (x : F) : Divisor k F := if h : x = 0 then 0 else Divisor.poles hF (Units.mk0 _ h)
  have hd (x : F) : 0 ≤ d x := by
    dsimp only [d]
    split_ifs with hx
    · exact le_rfl
    · exact WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF _)
  refine ⟨∑ x ∈ T, d x, Finset.sum_nonneg (fun x _ => hd x), ?_⟩
  rw [← h, Submodule.span_le]
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ (Submodule.zero_mem _)
  apply riemannRochSpace_mono (Finset.single_le_sum (fun x _ => hd x) hx)
  simpa [d, hx0] using mem_poles hF (Units.mk0 x hx0)

private theorem poles_le (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D)
    (u : Fˣ) (hu : (u : F) ∈ riemannRochSpace D) : Divisor.poles hF u ≤ D := by
  rw [WeilDivisor.le_iff] at hD ⊢
  intro P
  have h := (mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero u)).mp hu P
  simpa [Divisor.coeff_poles] using max_le (neg_le_of_neg_le h) (hD P)

/-- If `a,b ∈ L(D)` and `x=a/b` is nonconstant over the base field, the degree of the projection
`x` is at most `deg D` (not twice as large, since one subtracts the shared denominator divisor). -/
theorem finrank_ratio (hF : IsFunctionField k F) {D : Divisor k F} {a b : F}
    (ha : a ∈ riemannRochSpace D) (hb : b ∈ riemannRochSpace D)
    (hx : Transcendental k (a / b)) : (Module.finrank k⟮a/b⟯ F : ℤ) ≤ Divisor.degree D := by
  classical
  have hx0 : a / b ≠ 0 := by rintro hz; exact hx (hz ▸ isAlgebraic_zero)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx0
  let u := Units.mk0 b hb0
  let w := Units.mk0 (a / b) hx0
  have heff : 0 ≤ D + Divisor.principal hF u := by
    rw [add_comm]
    exact (mem_riemannRochSpace_units_iff hF (z := u)).mp hb
  have hmem : (w : F) ∈ riemannRochSpace (D + Divisor.principal hF u) := by
    have h := mul_mem_riemannRochSpace_sub_principal hF u⁻¹ ha
    simpa [u, w, div_eq_mul_inv, mul_comm, Divisor.principal_inv] using h
  change (Module.finrank k⟮(w : F)⟯ F : ℤ) ≤ Divisor.degree D
  rw [← Divisor.degree_poles hF w hx]
  simpa using Divisor.degree_le_of_le (poles_le hF heff w hmem)


/-- Use the actual rational subfield `k⟮x⟯` as coefficient fraction field when `x` is transcendental. -/
private noncomputable abbrev coeffAlgebra (x : F) : Algebra k[X] k⟮x⟯ :=
  (aeval (AdjoinSimple.gen k x)).toRingHom.toAlgebra

private theorem coe_coeff (x : F) (p : k[X]) : letI := coeffAlgebra (k := k) x
    (algebraMap k[X] k⟮x⟯ p : F) = aeval x p := by
  change ((aeval (AdjoinSimple.gen k x) p : k⟮x⟯) : F) = aeval x p
  exact (aeval_algHom_apply k⟮x⟯.val (AdjoinSimple.gen k x) p).symm

private theorem coeffFraction {x : F} (hx : Transcendental k x) :
    let := coeffAlgebra (k := k) x; IsFractionRing k[X] k⟮x⟯ := by
  let := coeffAlgebra (k := k) x
  have : FaithfulSMul k[X] k⟮x⟯ := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    intro a b h
    apply (transcendental_iff_injective.mp hx)
    simpa only [← coe_coeff] using congrArg ((↑) : k⟮x⟯ → F) h)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_simple_iff k _).mp z.2
  exact ⟨p,q,Subtype.ext (by simpa only [IntermediateField.coe_div, coe_coeff] using h)⟩

private theorem eval₂_aeval (x y : F) (f : k[X][Y]) :
    eval₂ (aeval x).toRingHom y f = aevalAeval x y f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval₂_add, map_add, hf, hg]
  | monomial n a => simp only [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow,
      eval₂_X, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]

/-- Fiber evaluation and bivariate evaluation commute with the canonical polynomial-to-rational
map `k[X] → k(x)`. -/
private theorem fiber_eval (x y : F) (p : k[X][Y]) : letI := coeffAlgebra (k := k) x
    aeval y (p.map (algebraMap k[X] k⟮x⟯)) = aevalAeval x y p := by
  let := coeffAlgebra (k := k) x
  have h : (algebraMap k⟮x⟯ F).comp (algebraMap k[X] k⟮x⟯) = (aeval x).toRingHom :=
    RingHom.ext (coe_coeff x)
  rw [aeval_def, eval₂_map, h, eval₂_aeval]

private theorem primitive {x y : F} {f : k[X][Y]} (hx : Transcendental k x)
    (hf : Irreducible f) (hr : aevalAeval x y f = 0) : f.IsPrimitive := by
  apply hf.isPrimitive
  intro hc
  have he := eq_C_of_natDegree_eq_zero hc
  rw [he, aevalAeval_C] at hr
  have hf0 : f.coeff 0 = 0 := (transcendental_iff_injective.mp hx) (hr.trans (map_zero _).symm)
  exact hf.ne_zero (he.trans (by rw [hf0, map_zero]))

/-- Any irreducible relation on nonconstant abscissa generates *every* vanishing equation;
no choice of monic normalization over `k[X]` is required. -/
theorem relation_ideal {x y : F} {f : k[X][Y]} (hx : Transcendental k x)
    (hf : Irreducible f) (hr : aevalAeval x y f = 0) (G : k[X][Y]) :
    aevalAeval x y G = 0 ↔ f ∣ G := by
  let := coeffAlgebra (k := k) x
  have := coeffFraction hx
  have hp := primitive hx hf hr
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K := k⟮x⟯)).mp hf
  rw [hp.dvd_iff_fraction_map_dvd_fraction_map k⟮x⟯, ← fiber_eval x y G]
  apply hi.dvd_iff_aeval_eq_zero
  rwa [fiber_eval]

/-- The `Y`-degree of any irreducible plane equation of `(x,y)` is at most `[F:k(x)]`. -/
theorem relation_natDegree {x y : F} {f : k[X][Y]} (hx : Transcendental k x)
    (hf : Irreducible f) (hr : aevalAeval x y f = 0) [FiniteDimensional k⟮x⟯ F] :
    f.natDegree ≤ Module.finrank k⟮x⟯ F := by
  let := coeffAlgebra (k := k) x
  have := coeffFraction hx
  have hp := primitive hx hf hr
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K := k⟮x⟯)).mp hf
  have hev : aeval y (f.map (algebraMap k[X] k⟮x⟯)) = 0 := (fiber_eval x y f).trans hr
  have hEq := minpoly.eq_of_irreducible hi hev
  have h' := congrArg Polynomial.natDegree hEq
  rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    natDegree_map_eq_of_injective (IsFractionRing.injective ..)] at h'
  exact h'.le.trans (minpoly.natDegree_le y)

private theorem irred_vanishing {A B : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    [CommRing B] [IsDomain B] (e : A →+* B) (a : A) (ha : a ≠ 0) (he : e a = 0) :
    ∃ f : A, Irreducible f ∧ e f = 0 := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ha rfl).elim
  | unit u hu => exact ((hu.map e).ne_zero he).elim
  | mul a i ha0 hi IH =>
    rw [map_mul, mul_eq_zero] at he
    exact he.elim (fun h => ⟨i, hi, h⟩) (fun h => IH ha0 h)

/-- Every dependent pair with transcendental abscissa has an irreducible implicit equation. -/
theorem exists_relation {x y : F} (hx : Transcendental k x) (hy : IsIntegral k⟮x⟯ y) :
    ∃ f : k[X][Y], Irreducible f ∧ aevalAeval x y f = 0 := by
  classical
  let := coeffAlgebra (k := k) x
  have := coeffFraction hx
  let p := minpoly k⟮x⟯ y
  let g := IsLocalization.integerNormalization k[X]⁰ p
  have hg : g ≠ 0 := fun hg0 => minpoly.ne_zero hy (IsFractionRing.integerNormalization_eq_zero_iff.mp hg0)
  apply irred_vanishing (aevalAeval x y).toRingHom g hg
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← fiber_eval x y]
  obtain ⟨b,hb,hb'⟩ := IsLocalization.integerNormalization_spec k[X]⁰ p
  change aeval y (g.map _) = 0
  change g.map _ = _ at hb'
  rw [hb', ← IsScalarTower.algebraMap_smul k⟮x⟯, map_smul, minpoly.aeval, smul_zero]


/-- Independence of the homogeneous coordinates implies transcendence of every coordinate ratio
when `k` is the exact field of constants of the function field. -/
theorem ratio_trans {I : Type*} {q : I → F} (hconst : IsIntegrallyClosedIn k F)
    (hli : LinearIndependent k q) {i j : I} (hij : i ≠ j) : Transcendental k (q i / q j) := by
  intro h
  obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp hconst).2 (isAlgebraic_iff_isIntegral.mp h)
  have hnj : q j ≠ 0 := hli.ne_zero j
  have hh := (linearIndepOn_pair_iff q hij.symm hnj).mp (hli.linearIndepOn _) a
  apply hh
  rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hnj]

/-- A bounded-degree generator for the full vanishing ideal of the point over its constants. -/
structure Implicit (x y : F) (D : ℕ) (f : k[X][Y]) : Prop where
  irred : Irreducible f
  eval_zero : aevalAeval x y f = 0
  deg_y : f.natDegree ≤ D
  deg_x : (Bivariate.swap f).natDegree ≤ D
  ideal : ∀ G : k[X][Y], aevalAeval x y G = 0 ↔ f ∣ G

/-- Uniform implicitization for an *arbitrary* (possibly infinite) family with entries in a shared
finite-dimensional function space. Neither the degree nor the curve field depends on the label. -/
theorem uniform_implicit (hF : IsFunctionField k F) (hconst : IsIntegrallyClosedIn k F)
    (V : Submodule k F) (hV : V.FG) : ∃ d : ℕ, ∀ q : Fin 3 → F,
      (∀ r, q r ∈ V) → LinearIndependent k q →
      ∃ f : k[X][Y], Implicit (q 1 / q 0) (q 2 / q 0) d f := by
  obtain ⟨D, hD, hL⟩ := common_divisor hF V hV
  refine ⟨(Divisor.degree D).toNat, fun q hq hli => ?_⟩
  have h1 := ratio_trans hconst hli (i := 1) (j := 0) (by decide)
  have h2 := ratio_trans hconst hli (i := 2) (j := 0) (by decide)
  have := hF.finiteDimensional_adjoin h1
  have := hF.finiteDimensional_adjoin h2
  obtain ⟨f, hf, hxy⟩ := exists_relation h1 (Algebra.IsIntegral.isIntegral (q 2 / q 0))
  have hs : Irreducible (Bivariate.swap f) := (MulEquiv.irreducible_iff Bivariate.swap).mpr hf
  have hyx : aevalAeval (q 2/q 0) (q 1/q 0) (Bivariate.swap f) = 0 := by rwa [Bivariate.aevalAeval_swap]
  have hb (i : Fin 3) (hi : i ≠ 0) : Module.finrank k⟮q i / q 0⟯ F ≤ (Divisor.degree D).toNat := by
    have h := finrank_ratio hF (hL (hq i)) (hL (hq 0)) (ratio_trans hconst hli hi)
    omega
  refine ⟨f, ⟨hf, hxy, ?_, ?_, relation_ideal h1 hf hxy⟩⟩
  · exact (relation_natDegree h1 hf hxy).trans (hb 1 (by decide))
  · exact (relation_natDegree h2 hs hyx).trans (hb 2 (by decide))


/-- Coefficients in a bounded rectangular box; `c i j` is the coefficient of `x^i y^j`. -/
noncomputable def boxPoly {d : ℕ} (c : Fin (d+1) → Fin (d+1) → k) : k[X][Y] := by
  classical
  exact ofFn _ (fun j => ofFn _ (fun i => c i j))

private theorem boxPoly_coeffs {d : ℕ} (f : k[X][Y]) (hx : (Bivariate.swap f).natDegree ≤ d)
    (hy : f.natDegree ≤ d) : boxPoly (d := d) (fun i j => (f.coeff j).coeff i) = f := by
  classical
  ext1 j
  by_cases hj : j < d+1
  · rw [boxPoly, ofFn_coeff_eq_val_of_lt _ hj]
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    change (f.coeff j).natDegree < d+1
    by_contra! h
    have hn : (f.coeff j) ≠ 0 := by rintro hh; simp [hh] at h
    have hne : (f.coeff j).coeff (f.coeff j).natDegree ≠ 0 := by simpa using hn
    rw [← Shear31.coeff_coeff_swap] at hne
    have hl : (f.coeff j).natDegree ≤ (Bivariate.swap f).natDegree :=
      le_natDegree_of_ne_zero fun h0 => hne (by rw [h0, coeff_zero])
    omega
  · rw [boxPoly, ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Taking any commutative algebra as the test target, vanishing on the trajectory's implicit
locus is equivalent to respecting the relations in the uniform `(d+1)^2`-monomial test space. -/
theorem Implicit.box_test {x y : F} {d : ℕ} {f : k[X][Y]} (H : Implicit x y d f)
    {A : Type*} [CommRing A] [Algebra k A] (u v : A) :
    aevalAeval u v f = 0 ↔ ∀ c : Fin (d+1) → Fin (d+1) → k,
      aevalAeval x y (boxPoly c) = 0 → aevalAeval u v (boxPoly c) = 0 := by
  constructor
  · intro hv c hc
    obtain ⟨Q,h⟩ := (H.ideal _).mp hc
    rw [h, map_mul, hv, zero_mul]
  · intro hc
    have h := boxPoly_coeffs f H.deg_x H.deg_y
    exact h ▸ hc _ (h.symm ▸ H.eval_zero)

/-- Evaluation is polynomial in the boxed coefficients and affine chart coordinates. -/
theorem boxPoly_eval {d : ℕ} (c : Fin (d+1) → Fin (d+1) → k)
    {A : Type*} [CommRing A] [Algebra k A] (x y : A) :
    aevalAeval x y (boxPoly c) =
      ∑ j, ∑ i, algebraMap k A (c i j) * x ^ (i:ℕ) * y ^ (j:ℕ) := by
  classical
  simp only [boxPoly, ofFn_eq_sum_monomial, map_sum, ← C_mul_X_pow_eq_monomial,
    aevalAeval_C, aevalAeval_Y, map_pow, map_mul, aeval_C, aeval_X]

/-- Evaluate the same array on the numerator coordinates WITHOUT division. This makes the test
polynomial in the motion parameters even where some unrelated marked denominators vanish. -/
noncomputable def homBox {A : Type*} [CommRing A] [Algebra k A]
    {d : ℕ} (c : Fin (d+1) → Fin (d+1) → k) (z x y : A) : A :=
  ∑ j, ∑ i, algebraMap k A (c i j) * x ^ (i:ℕ) * y ^ (j:ℕ) * z ^ (2*d-(i:ℕ)-(j:ℕ))

private theorem homBox_ratio {d : ℕ} (c : Fin (d+1) → Fin (d+1) → k)
    (z x y : F) (hz : z ≠ 0) : homBox c z x y = aevalAeval (x/z) (y/z) (boxPoly c) * z^(2*d) := by
  classical
  rw [boxPoly_eval, homBox, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hdeg : i.val+j.val+(2*d-i.val-j.val) = 2*d := by have := i.isLt; have := j.isLt; omega
  conv_rhs => rw [← hdeg, pow_add, pow_add]
  rw [div_pow, div_pow]
  field_simp

/-- Finite-matrix visiting test, independent of choices of irreducible defining forms. Both sets
of inputs here are homogeneous, and both denominators are known nonzero in the respective chart. -/
theorem Implicit.visits_iff {d : ℕ} {f : k[X][Y]} {z x y : F} (hz : z ≠ 0)
    (H : Implicit (x/z) (y/z) d f) {A : Type*} [Field A] [Algebra k A]
    (Z U V : A) (hZ : Z ≠ 0) :
    aevalAeval (U/Z) (V/Z) f = 0 ↔ ∀ c : Fin (d+1) → Fin (d+1) → k,
      homBox c z x y = 0 → homBox c Z U V = 0 := by
  rw [H.box_test]
  simp only [homBox_ratio _ Z U V hZ, homBox_ratio _ z x y hz, mul_eq_zero,
    pow_ne_zero _ hz, pow_ne_zero _ hZ, or_false]


/-- Affine nonlinearity expressed over the constant field, in the varying point's coordinate chart. -/
def NoLine (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (x y : F) : Prop :=
  ∀ a b c : k, algebraMap k F a + algebraMap k F b*x + algebraMap k F c*y = 0 →
    a = 0 ∧ b = 0 ∧ c = 0

theorem noLine_of_independent {q : Fin 3 → F} (hli : LinearIndependent k q) :
    NoLine k (q 1/q 0) (q 2/q 0) := by
  intro a b c h
  have hn := hli.ne_zero 0
  field_simp [hn] at h
  have hv : ∑ i, ![a,b,c] i • q i = 0 := by
    simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Algebra.smul_def] using h
  have h0 := (Fintype.linearIndependent_iff.mp hli) _ hv
  exact ⟨h0 0,h0 1,h0 2⟩

theorem NoLine.shear {x y : F} (h : NoLine k x y) (s : k) : NoLine k (x - algebraMap k F s * y) y := by
  intro a b c h'
  obtain ⟨h1,h2,h3⟩ := h a b (c - b*s) (by simpa only [map_sub, map_mul] using (by
    linear_combination h' : algebraMap k F a + algebraMap k F b*x +
      (algebraMap k F c - algebraMap k F b*algebraMap k F s)*y = 0))
  exact ⟨h1,h2,by simpa [h2] using h3⟩

theorem NoLine.trans_x {x y : F} (h : NoLine k x y) (hconst : IsIntegrallyClosedIn k F) :
    Transcendental k x := by
  intro ha
  obtain ⟨u,hu⟩ := (isIntegrallyClosedIn_iff.mp hconst).2 (isAlgebraic_iff_isIntegral.mp ha)
  exact one_ne_zero (h (-u) 1 0 (by simp [hu])).2.1

/-- The triangular Newton bound used by the monic tangent-line slice. Covers zero coefficients. -/
theorem triangular_bound (f : k[X][Y]) (j : ℕ) :
    (f.coeff j).natDegree ≤ Shear31.totalDegree f - j := by
  classical
  by_cases hh : f.coeff j = 0
  · simp [hh]
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j
  have hu0 : u 0 = (f.coeff j).natDegree := by simp [u]
  have hu1 : u 1 = j := by simp [u]
  have hm : u ∈ (Bivariate.equivMvPolynomial k f).support := by
    rw [MvPolynomial.mem_support_iff, Shear31.coeff_equivMvPolynomial, hu0, hu1,
      coeff_natDegree, leadingCoeff_ne_zero]
    exact hh
  have ht := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hu0, hu1] at ht
  exact Nat.le_sub_of_add_le ht

/-- An irreducible relation on a nonlinear trajectory cannot itself be a line. -/
theorem Implicit.nonlinear {x y : F} {d : ℕ} {f : k[X][Y]} (H : Implicit x y d f)
    (hNL : NoLine k x y) : 2 ≤ Shear31.totalDegree f := by
  by_contra! h
  have hY : f.natDegree ≤ 1 := (Shear31.natDegree_le_totalDegree _).trans (by omega)
  have hX : (f.coeff 0).natDegree ≤ 1 := (triangular_bound f 0).trans (by omega)
  have ht : (f.coeff 1).natDegree = 0 := by have := triangular_bound f 1; omega
  let a := (f.coeff 0).coeff 0
  let b := (f.coeff 0).coeff 1
  let c := (f.coeff 1).coeff 0
  have hform : f = CC c * Y + C (C b * X + C a) := by
    nth_rw 1 [eq_X_add_C_of_natDegree_le_one hY]
    rw [eq_C_of_natDegree_eq_zero ht, eq_X_add_C_of_natDegree_le_one hX]
  have h0 := H.eval_zero
  rw [hform] at h0
  simp only [map_add, map_mul, aevalAeval_C, aevalAeval_Y, CC, aeval_C, aeval_X] at h0
  obtain ⟨ha,hb,hc⟩ := hNL a b c (by linear_combination h0)
  apply H.irred.ne_zero
  simp [hform, ha, hb, hc, Polynomial.CC]

/-- Fiber evaluation in the `k[X][Y]` API with coordinate specialization. -/
theorem point_eq_aevalAeval (x y : F) (f : k[X][Y]) :
    (f.map (aeval x).toRingHom).eval y = aevalAeval x y f :=
  (eval_map ..).trans (eval₂_aeval ..)

/-- A regular shear produces *simultaneously* the monic implicit equation, separable generic
fiber in characteristic zero, and triangular degree bounds required in the tangent construction. -/
theorem Implicit.normalized [CharZero k] {x y : F} {d : ℕ} {f : k[X][Y]}
    (H : Implicit x y d f) (hNL : NoLine k x y) (hconst : IsIntegrallyClosedIn k F)
    {s : k} (hs : Shear31.GoodSlope s f) : let g := Shear31.monicShear s f
    let x' := x - algebraMap k F s*y
    Implicit x' y (2*d) g ∧ NoLine k x' y ∧ Transcendental k x' ∧
      g.Monic ∧ g.natDegree = Shear31.totalDegree g ∧ 2 ≤ g.natDegree ∧
      (g.map (algebraMap k[X] (RatFunc k))).Separable ∧
      ∀ j, (g.coeff j).natDegree ≤ g.natDegree - j := by
  let g := Shear31.monicShear s f
  let x' := x - algebraMap k F s*y
  have hi : Irreducible g := hs.irreducible_iff.mpr H.irred
  have hm : g.Monic := hs.isMonicOfDegree.monic
  have hr : aevalAeval x' y g = 0 := (Shear31.aevalAeval_monicShear_sub_eq_zero_iff x y hs.eval_ne_zero).mpr H.eval_zero
  have hNL' : NoLine k x' y := hNL.shear s
  have hx' := hNL'.trans_x hconst
  have hdt : g.natDegree = Shear31.totalDegree f := hs.isMonicOfDegree.natDegree_eq
  have hds : g.natDegree = Shear31.totalDegree g := hdt.trans hs.totalDegree_eq.symm
  have bound : Shear31.totalDegree f ≤ 2*d := (Shear31.totalDegree_le_two_mul_max _).trans
    (Nat.mul_le_mul_left _ (max_le H.deg_y H.deg_x))
  have H' : Implicit x' y (2*d) g := ⟨hi,hr,hdt.le.trans bound,
    (Shear31.natDegree_swap_le_totalDegree _).trans (hs.totalDegree_eq.le.trans bound), relation_ideal hx' hi hr⟩
  have Hgen : Irreducible (g.map (algebraMap k[X] (RatFunc k))) :=
    (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hi
  exact ⟨H',hNL',hx',hm,hds,(H.nonlinear hNL).trans hdt.ge,Hgen.separable,
    fun j => (triangular_bound g j).trans (by rw [hds])⟩


/-- Same implicit curve iff the other irreducible equation contains the generic trajectory. -/
theorem Implicit.assoc_test {x y : F} {d : ℕ} {f g : k[X][Y]} (H : Implicit x y d f)
    (hg : Irreducible g) : Associated f g ↔ aevalAeval x y g = 0 :=
  ⟨fun ha => (H.ideal _).mpr ha.dvd, fun hh => H.irred.associated_of_dvd hg ((H.ideal _).mp hh)⟩

/-- A palette fixed before seeing any trajectories suffices for any local list of at most `t`
curves AND up to `w` additionally excluded slopes (e.g. marked pair directions). No simultaneous
good shear over an infinite external family of irreducible equations is asserted or needed. -/
theorem finite_palette (k : Type*) [Field k] [Infinite k] (t d w : ℕ) :
    ∃ P : Finset k, P.card = t*d+w+1 ∧ ∀ (f : Fin t → k[X][Y]),
      (∀ i, f i ≠ 0) → (∀ i, Shear31.totalDegree (f i) ≤ d) → ∀ B : Finset k, B.card ≤ w →
      ∃ s ∈ P, s ∉ B ∧ ∀ i, Shear31.GoodSlope s (f i) := by
  classical
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq k (t*d+w+1)
  refine ⟨P,hP,fun f hf hd B hB => ?_⟩
  let T := Finset.univ.biUnion (fun i => Shear31.badSlopes (f i))
  have hT : T.card ≤ t*d := Finset.card_biUnion_le.trans (calc
      ∑ i : Fin t, (Shear31.badSlopes (f i)).card ≤ ∑ _i : Fin t, d :=
        Finset.sum_le_sum (fun i _ => (Shear31.card_badSlopes_le _).trans (hd i))
      _ = _ := by simp)
  have hnot : ¬ P ⊆ T ∪ B := by
    intro h
    have h1 := Finset.card_le_card h
    have h2 := Finset.card_union_le T B
    omega
  obtain ⟨s,hs,hs'⟩ := Finset.not_subset.mp hnot
  have hout : s ∉ T ∧ s ∉ B := by simpa using hs'
  refine ⟨s,hs,hout.2,fun i => Shear31.goodSlope_of_notMem_badSlopes (hf i) ?_⟩
  intro he
  exact hout.1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)

end Erdos101.Trajectory31
