import FormalConjecturesUtil

/-!
# Exact upper bound on Hilbert functions by a norm-and-jets argument

Finite-dimensional subspaces of a finite extension of a rational function field
admit a sharp rank bound if their field norms are polynomials of bounded total degree.
-/

noncomputable section

open MvPolynomial Module Finset
open scoped nonZeroDivisors
namespace Erdos1083.Chardin

private abbrev Pol (σ K : Type*) [Field K] := MvPolynomial σ K
variable {σ K : Type*} [Field K]

/-- Polynomial shift `X ↦ X + a`. -/
def shift (a : σ → K) : Pol σ K →ₐ[K] Pol σ K :=
  aeval fun i => X i + C (a i)

@[simp] theorem shift_X (a : σ → K) (i : σ) : shift a (X i) = X i + C (a i) := by
  simp [shift]

@[simp] theorem shift_C (a : σ → K) (k : K) : shift a (C k) = C k := by
  simp [shift]

theorem shift_inverse (a : σ → K) (p : Pol σ K) : shift (-a) (shift a p) = p := by
  have h : (shift (-a)).comp (shift a) = AlgHom.id K _ := by ext; simp
  exact DFunLike.congr_fun h p

theorem shift_ne_zero (a : σ → K) {p : Pol σ K} (hp : p ≠ 0) : shift a p ≠ 0 := by
  intro h; apply hp; rw [← shift_inverse a p, h, map_zero]

theorem shift_eval_zero (a : σ → K) (p : Pol σ K) : (shift a p).coeff 0 = eval a p := by
  have h : (eval 0).comp (shift a).toRingHom = eval a := by
    apply ringHom_ext
    · intro r; simp
    · intro i; simp
  rw [← DFunLike.congr_fun h p, RingHom.comp_apply, eval_zero, constantCoeff_eq]
  rfl

theorem shift_deg_le (a : σ → K) (p : Pol σ K) : (shift a p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [shift, aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ((sum_le_sum fun i _ ↦ ?_).trans (le_totalDegree hm))
  calc
    _ ≤ m i * _ := totalDegree_pow ..
    _ ≤ m i * 1 := Nat.mul_le_mul_left _ <| (totalDegree_add ..).trans (by simp)
    _ = _ := mul_one _

/-- Substitute `a+T` and regard the result as a formal power series in `T`. -/
def germs (a : σ → K) : Pol σ K →+* MvPowerSeries σ K :=
  coeToMvPowerSeries.ringHom.comp (shift a).toRingHom

private theorem order_germs_le (a : σ → K) {p : Pol σ K} (hp : p ≠ 0) :
    (germs a p).order ≤ ↑p.totalDegree := by
  obtain ⟨i, hi⟩ := support_nonempty.mpr (shift_ne_zero a hp)
  apply (MvPowerSeries.order_le (d := i) ?_).trans
  · exact_mod_cast (show i.degree ≤ (shift a p).totalDegree from le_totalDegree hi).trans (shift_deg_le a p)
  · exact mem_support_iff.mp hi

private theorem order_germs_zero (a : σ → K) {p : Pol σ K} (hp : eval a p ≠ 0) :
    (germs a p).order = 0 := by
  apply le_antisymm _ (bot_le)
  have h0 : (germs a p).coeff 0 ≠ 0 := by
    change (shift a p).coeff 0 ≠ 0
    rwa [shift_eval_zero]
  simpa using MvPowerSeries.order_le h0

private theorem le_order_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K)
    (n : ℕ∞) (hf : ∀ i ∈ s, n ≤ (f i).order) : n ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]; exact (le_min (hf i (mem_insert_self ..)) <|
      ih fun j hj => hf j (mem_insert_of_mem hj)).trans MvPowerSeries.min_order_le_add

private theorem le_order_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (M : Matrix ι ι (MvPowerSeries σ K)) (h : ∀ i j, n ≤ (M i j).order) :
    (Fintype.card ι * n : ℕ) ≤ M.det.order := by
  classical
  rw [Matrix.det_apply]
  refine le_order_sum _ _ _ fun p _ ↦ ?_
  have hn : (Fintype.card ι * n : ℕ) ≤ (∏ i, M (p i) i).order := calc
    _ = ∑ _ : ι, (n : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, (M (p i) i).order := sum_le_sum fun i _ ↦ h _ _
    _ ≤ _ := MvPowerSeries.le_order_prod ..
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h1|h1
  · simpa [h1] using hn
  · rw [h1, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, ← neg_one_mul, MvPowerSeries.order_mul]
    exact hn.trans (le_add_self)


/-- Monomial multi-indices up to total degree `D`. -/
abbrev Mono (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

noncomputable instance monoFintype [Finite σ] (D : ℕ) : Fintype (Mono σ D) :=
  (Finsupp.finite_of_degree_le D).fintype

private theorem degreeSome [Fintype σ] (m : Option σ →₀ ℕ) :
    m.degree = m none + m.some.degree := by simp [Finsupp.degree_eq_sum, Fintype.sum_option]

/-- Add the missing homogenization exponent to count all monomials. -/
def monoEquiv [Fintype σ] (D : ℕ) : Mono σ D ≃ Sym (Option σ) D := by
  classical
  refine Equiv.trans ?_ (Sym.equivNatSum (Option σ) D).symm
  exact {
    toFun := fun m => ⟨m.val.optionElim (D - m.val.degree), by
      change (m.val.optionElim _).degree = _
      simp [degreeSome, Nat.sub_add_cancel m.property]⟩
    invFun := fun m => ⟨m.val.some, by have := degreeSome m.val; have hd : m.val.degree = D := m.property; omega⟩
    left_inv := by intro m; ext i; simp
    right_inv := by
      intro m; apply Subtype.ext
      have h := degreeSome m.val
      have h' : m.val.degree = D := m.property
      change _ = _ at h'
      dsimp only
      rw [show D - m.val.some.degree = m.val none by omega, Finsupp.optionElim_some]
  }

theorem card_mono [Fintype σ] (D : ℕ) :
    Fintype.card (Mono σ D) = (Fintype.card σ + D).choose D := by
  classical
  rw [Fintype.card_congr (monoEquiv D), Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1; omega

/-- The exact dimension of the space of multivariate polynomials of total degree at most `D`. -/
theorem finrank_restrictTotalDegree [Fintype σ] (D : ℕ) :
    finrank K (restrictTotalDegree σ K D) = (Fintype.card σ + D).choose D := by
  let b : Basis (Mono σ D) K (restrictTotalDegree σ K D) := basisRestrictSupport _ _
  exact (Module.finrank_eq_card_basis b).trans (card_mono D)


section NormBound
variable [Fintype σ] [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A general form of the jet bound with a determinant represented by clearing
coordinate and multiplication denominators. -/
theorem finrank_le_of_determinants {e D : ℕ} (he : 0 < e)
    (num : Fin e → V →ₗ[K] Pol σ K) (U : Fin e → Matrix (Fin e) (Fin e) (Pol σ K))
    {h : Pol σ K} (hh : h ≠ 0)
    (hm : ∀ v ≠ (0 : V), ∃ p : Pol σ K, p ≠ 0 ∧ p.totalDegree ≤ e * D ∧
      (∑ j, (num j v) • U j).det = h * p) :
    finrank K V ≤ e * (Fintype.card σ + D).choose D := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : σ → K, eval a h ≠ 0 := by
    by_contra! hc; exact hh (MvPolynomial.funext fun x ↦ by simp [hc])
  let jets : V →ₗ[K] (Fin e → Mono σ D → K) := LinearMap.pi fun j => LinearMap.pi fun m =>
    (lcoeff K m.val).comp ((shift a).toLinearMap.comp (num j))
  have hj : Function.Injective jets := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv; by_contra hnv
    obtain ⟨p,hp,hd,hm'⟩ := hm v hnv
    have ho (j : Fin e) : (D+1:ℕ) ≤ (germs a (num j v)).order := by
      apply MvPowerSeries.nat_le_order
      intro m hm
      exact congrFun (congrFun hv j) (⟨m,by omega⟩ : Mono σ D)
    let M : Matrix (Fin e) (Fin e) (Pol σ K) := ∑ j, (num j v) • U j
    have hM (i k : Fin e) : (D+1:ℕ) ≤ ((germs a).mapMatrix M i k).order := by
      change _ ≤ ((germs a) (M i k)).order
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
      apply le_order_sum; intro j _
      rw [MvPowerSeries.order_mul]
      exact (ho j).trans le_self_add
    have hcontr := le_order_det (D+1) _ hM
    rw [← RingHom.map_det, show M.det = h * p from hm', map_mul, MvPowerSeries.order_mul,
      order_germs_zero a ha, zero_add, Fintype.card_fin] at hcontr
    have hir : e * (D + 1) ≤ e * D := by
      exact_mod_cast (hcontr.trans (order_germs_le a hp)).trans (Nat.cast_le.mpr hd)
    exact (Nat.not_le_of_lt <| Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self D) he) hir
  simpa [Module.finrank_pi_fintype, card_mono, Nat.mul_comm] using
    (LinearMap.finrank_le_finrank_of_injective hj)

end NormBound

private theorem clearDenominators {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {ι : Type*} [Finite ι] (s : ι → F) :
    ∃ h : R, h ≠ 0 ∧ ∃ q : ι → R, ∀ i, algebraMap R F (q i) = algebraMap R F h * s i := by
  obtain ⟨h, hh⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ s
  choose q hq using hh
  exact ⟨h, nonZeroDivisors.coe_ne_zero h, q, fun i => by simpa only [Algebra.smul_def] using hq i⟩

section Extension
variable {F L : Type*} [Field F] [Field L] [Infinite K] [Fintype σ]
variable [Algebra K F] [Algebra (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]
variable [IsScalarTower K (MvPolynomial σ K) F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
variable [FiniteDimensional F L] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Let `F` be a purely transcendental extension of `K`, and `L` finite of degree `e` over `F`.
Suppose a finite-dimensional `K`-subspace `V` of `L` consists of elements whose field norms are
polynomials in the transcendence variables, of total degree at most `e D`. Then its dimension is
at most `e * choose(k+D,D)` where `k` is the number of transcendence variables. -/
theorem finrank_le_of_fieldNorm {D : ℕ} (φ : V →ₗ[K] L) (hinj : Function.Injective φ)
    (h : ∀ v, ∃ p : MvPolynomial σ K, algebraMap _ F p = Algebra.norm F (φ v) ∧
      p.totalDegree ≤ finrank F L * D) :
    finrank K V ≤ finrank F L * (Fintype.card σ + D).choose D := by
  classical
  let e := finrank F L
  let ι := Fin e
  let J := Fin (finrank K V)
  let b : Basis ι F L := Module.finBasis F L
  let c : Basis J K V := Module.finBasis K V
  let cF := algebraMap (MvPolynomial σ K) F
  let coord (i : ι) := ((b.coord i).restrictScalars K).comp φ
  obtain ⟨h1,hh1,g,hg⟩ := clearDenominators (R := MvPolynomial σ K)
    (fun ik : ι × J => coord ik.1 (c ik.2))
  let num : ι → V →ₗ[K] MvPolynomial σ K := fun i => c.constr K fun j => g (i,j)
  have hnum : ∀ i v, cF (num i v) = cF h1 * (b.repr (φ v)) i := by
    intro i
    let f := (IsScalarTower.toAlgHom K (MvPolynomial σ K) F).toLinearMap.comp (num i)
    have hf : f = cF h1 • coord i := c.ext fun j => by
      change cF (num i (c j)) = cF h1 * coord i (c j)
      simpa only [num, Basis.constr_basis] using hg (i,j)
    intro v; exact DFunLike.congr_fun hf v
  let μ := Algebra.leftMulMatrix b
  obtain ⟨h2,hh2,g',hg'⟩ := clearDenominators (R := MvPolynomial σ K)
    (fun ijk : ι × ι × ι => μ (b ijk.1) ijk.2.1 ijk.2.2)
  let U (i : ι) : Matrix ι ι (MvPolynomial σ K) := fun j k => g' (i,j,k)
  have hU (i j k : ι) : cF (U i j k) = cF h2 * μ (b i) j k := hg' (i,j,k)
  apply finrank_le_of_determinants Module.finrank_pos num U (h := (h1*h2)^e)
    (pow_ne_zero _ (mul_ne_zero hh1 hh2))
  intro v hv
  obtain ⟨p,hp,hd⟩ := h v
  have hφ : φ v ≠ 0 := by simpa [← hinj.eq_iff] using hv
  refine ⟨p, ?_, hd, ?_⟩
  · intro hh; have hn : Algebra.norm F (φ v) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hφ
    simp_all
  let M : Matrix ι ι (MvPolynomial σ K) := ∑ j, (num j v) • U j
  have heq : cF.mapMatrix M = (cF (h1*h2)) • μ (φ v) := by
    have hμ : (∑ i, b.repr (φ v) i • μ (b i)) = μ (φ v) := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    ext j k
    change cF (M j k) = cF (h1*h2) * μ (φ v) j k
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, hnum, hU]
    rw [← hμ, Matrix.sum_apply, Finset.mul_sum]
    apply sum_congr rfl; intro i _
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  apply (IsFractionRing.injective (MvPolynomial σ K) F)
  change cF M.det = cF ((h1*h2)^e*p)
  rw [RingHom.map_det, heq, Matrix.det_smul]
  rw [cF.map_mul _ p, cF.map_pow]
  change _ = _ * algebraMap _ F p
  rw [hp, Algebra.norm_eq_matrix_det b]
  simp only [ι, μ, Fintype.card_fin]

end Extension

section DegreeRing

variable (σ K) (F : Type*) [Field F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F]

/-- The valuation subring at infinity in the rational function field: fractions of total
degree (numerator degree minus denominator degree) at most zero. -/
def degreeRing : ValuationSubring F := by
  let f := algebraMap (MvPolynomial σ K) F
  have hn {p : MvPolynomial σ K} (hp : p ≠ 0) : f p ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ F)).mpr hp
  exact {
    carrier := { x : F | ∃ p q : MvPolynomial σ K, q ≠ 0 ∧ p.totalDegree ≤ q.totalDegree ∧ f p / f q = x }
    zero_mem' := ⟨0,1,one_ne_zero, by simp, by simp⟩
    one_mem' := ⟨1,1,one_ne_zero, le_rfl, by simp⟩
    neg_mem' := by
      rintro _ ⟨p,q,hq,hd,rfl⟩; exact ⟨-p,q,hq,by simpa,by simp [neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨p,q,hq,hd,rfl⟩ ⟨r,s,hs,hd',rfl⟩
      refine ⟨p*r,q*s,mul_ne_zero hq hs, ?_, by simp [div_mul_div_comm]⟩
      rw [totalDegree_mul_of_isDomain hq hs]
      exact (totalDegree_mul ..).trans (Nat.add_le_add hd hd')
    add_mem' := by
      rintro _ _ ⟨p,q,hq,hd,rfl⟩ ⟨r,s,hs,hd',rfl⟩
      refine ⟨p*s+r*q,q*s,mul_ne_zero hq hs, ?_, ?_⟩
      · rw [totalDegree_mul_of_isDomain hq hs]
        apply (totalDegree_add ..).trans (max_le ?_ ?_)
        · exact (totalDegree_mul ..).trans (Nat.add_le_add_right hd _)
        · exact (totalDegree_mul ..).trans (by omega)
      · simp [div_add_div, hn hq, hn hs, mul_comm]
    mem_or_inv_mem' := by
      intro x
      obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) x
      rcases le_total p.totalDegree q.totalDegree with h|h
      · exact Or.inl ⟨p,q,nonZeroDivisors.ne_zero hq,h,rfl⟩
      · by_cases hp : p=0
        · subst p; exact Or.inl ⟨0,q,nonZeroDivisors.ne_zero hq,by simp,rfl⟩
        · exact Or.inr ⟨q,p,hp,h,by simp [f]⟩
  }

variable {σ K F}

theorem fraction_mem_degreeRing {p q : Pol σ K} (hq : q ≠ 0) :
    algebraMap _ F p / algebraMap _ F q ∈ degreeRing σ K F ↔ p.totalDegree ≤ q.totalDegree := by
  constructor
  · rintro ⟨u,v,hv,hd,hu⟩
    by_cases hp : p=0
    · subst p; simp
    have hq' : algebraMap _ F q ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hq
    have hv' : algebraMap _ F v ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hv
    have heq : u*q = p*v := (IsFractionRing.injective (MvPolynomial σ K) F) <| by
      simpa only [map_mul] using (div_eq_div_iff hv' hq').mp hu
    have hu' : u ≠ 0 := by intro hz; simp [hz, hp, hv] at heq
    have h := congrArg MvPolynomial.totalDegree heq
    rw [totalDegree_mul_of_isDomain hu' hq, totalDegree_mul_of_isDomain hp hv] at h
    omega
  · exact fun hd => ⟨p,q,hq,hd,rfl⟩

theorem inv_X_mem_degreeRing (i : σ) :
    ((algebraMap (Pol σ K) F (X i))⁻¹ : F) ∈ degreeRing σ K F := by
  simpa using (fraction_mem_degreeRing (F := F) (p := (1 : Pol σ K)) (q := X i) (X_ne_zero _)).mpr (by simp)

theorem X_div_X_mem_degreeRing (i j : σ) :
    algebraMap (Pol σ K) F (X j) / algebraMap (Pol σ K) F (X i) ∈ degreeRing σ K F :=
  (fraction_mem_degreeRing (X_ne_zero _)).mpr (by simp)

end DegreeRing

/-- Evaluating an inhomogeneous polynomial after homogenizing by `u` preserves
integrality. Here no algebra relations among the base `S`, the coefficients `K`
and the evaluation ring `B` are needed beyond integral images of the constants. -/
theorem isIntegral_scaled_aeval {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra K B] {τ : Type*} {u : B} (hu : IsIntegral S u)
    (hK : ∀ c : K, IsIntegral S (algebraMap K B c)) (x : τ → B)
    (hx : ∀ j, IsIntegral S (u * x j)) {D : ℕ} {q : MvPolynomial τ K}
    (hq : q.totalDegree ≤ D) : IsIntegral S (u ^ D * aeval x q) := by
  classical
  rw [q.as_sum, map_sum, Finset.mul_sum]
  apply IsIntegral.sum
  intro m hm
  have hd : m.degree ≤ D := (le_totalDegree hm).trans hq
  rw [aeval_monomial, Finsupp.prod]
  have heq : u^(D-m.degree) * (∏ i ∈ m.support, (u*x i)^m i) = u^D * (∏ i ∈ m.support, x i^m i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
      ← Finsupp.degree_apply, Nat.sub_add_cancel hd]
  convert ((hK (coeff m q)).mul ((hu.pow (D-m.degree)).mul (IsIntegral.prod (s := m.support) (fun i ↦ (u*x i)^m i) fun i _ ↦ (hx i).pow _))) using 1
  rw [heq]; ring

section Charts
variable {F L : Type*} [Field F] [Field L] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] [Algebra F L] [FiniteDimensional F L]
    [Algebra (MvPolynomial σ K) L] [IsScalarTower (MvPolynomial σ K) F L]
    [Algebra (degreeRing σ K F) L] [IsScalarTower (degreeRing σ K F) F L]

/-- Integrality on the affine chart and after scaling by `X_i⁻¹` on the chart at infinity
gives the polynomial and its exact degree bound for the field norm. -/
theorem exists_norm_polynomial_of_integral {v : L} {D : ℕ} (i : σ)
    (ha : IsIntegral (MvPolynomial σ K) v)
    (hi : IsIntegral (degreeRing σ K F) ((algebraMap (MvPolynomial σ K) L (X i))⁻¹ ^ D * v)) :
    ∃ p : MvPolynomial σ K, algebraMap _ F p = Algebra.norm F v ∧
      p.totalDegree ≤ finrank F L * D := by
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F ha)
  refine ⟨p,hp,?_⟩
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F hi)
  have hval : Algebra.norm F ((algebraMap (Pol σ K) L (X i))⁻¹^D*v) ∈ degreeRing σ K F := by
    rw [← hy]; exact y.property
  simp only [map_mul, map_pow, Algebra.norm_inv, ← hp] at hval
  have heq : Algebra.norm F (algebraMap (Pol σ K) L (X i)) = algebraMap (Pol σ K) F (X i)^finrank F L := by
    rw [IsScalarTower.algebraMap_apply (Pol σ K) F L, Algebra.norm_algebraMap]
  have hfrac : algebraMap (Pol σ K) F p / algebraMap (Pol σ K) F ((X i) ^ (finrank F L * D)) ∈
      degreeRing σ K F := by
    simpa only [map_pow, div_eq_inv_mul, ← pow_mul, inv_pow, heq] using hval
  have hd := (fraction_mem_degreeRing (pow_ne_zero _ (X_ne_zero i))).mp hfrac
  rwa [totalDegree_X_pow] at hd

end Charts

/-- A homogeneous integral normalization, expressed only via a universally scaled
integrality transfer condition. A filtered linear normalization constructed by taking
generic degree-one combinations of the `x_j` has this property. -/
def Transfers {L : Type*} [CommRing L] [Algebra K L] {τ σ : Type*} (x : τ → L) (y : σ → L) :=
  ∀ (S : Subalgebra K L) (u : L), u ∈ S → (∀ i, IsIntegral S (u * y i)) →
    ∀ j, IsIntegral S (u * x j)

private theorem Transfers.integral {L : Type*} [CommRing L] [Algebra K L] {τ σ : Type*}
    {x : τ → L} {y : σ → L} (T : Transfers (K := K) x y) (R : Type*) [CommRing R]
    [Algebra R L] [Algebra K R] [IsScalarTower K R L] {u : L} (hu : IsIntegral R u)
    (hy : ∀ i, IsIntegral R (u * y i)) (j : τ) : IsIntegral R (u * x j) := by
  let S := (integralClosure R L).restrictScalars K
  have hUy (i : σ) : IsIntegral S (u * y i) := by
    exact isIntegral_algebraMap (x := (⟨u * y i, hy i⟩ : S))
  have H : IsIntegral (integralClosure R L) (u * x j) := T S u hu hUy j
  exact isIntegral_trans (R := R) (A := integralClosure R L) _ H

private theorem mem_degreeRing_algebraMap {F : Type*} [Field F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] [Algebra K F] [IsScalarTower K (MvPolynomial σ K) F]
    (c : K) : algebraMap K F c ∈ degreeRing σ K F := by
  refine ⟨C c,1,one_ne_zero,by simp,?_⟩
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K) F, MvPolynomial.algebraMap_eq]
  simp

section Normalization
variable {F L : Type*} [Field F] [Field L] [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] [IsScalarTower K (MvPolynomial σ K) F]
    [Algebra F L] [FiniteDimensional F L] [Algebra K L] [IsScalarTower K F L]
    [Algebra (MvPolynomial σ K) L] [IsScalarTower (MvPolynomial σ K) F L] [Infinite K] [Fintype σ]

/-- **Sharp affine Hilbert-function bound** from a homogeneous linear normalization.
If `x` are the ambient coordinates in the function field `L`, and a linear projection
onto the coordinates of `F=K(y₁,...,yₖ)` defines a homogeneous finite normalization
(`Transfers`), then the dimension of the degree `≤ D` polynomial functions in the `x`
is at most `[L:F] * choose(k+D,D)`. -/
theorem hilbert_le_of_transfers {τ : Type*} [Finite τ] (x : τ → L)
    (T : Transfers (K := K) x fun i : σ => algebraMap (MvPolynomial σ K) L (X i)) (D : ℕ) :
    finrank K ((restrictTotalDegree τ K D).map (aeval x).toLinearMap) ≤
      finrank F L * (Fintype.card σ + D).choose D := by
  classical
  let : IsScalarTower K (MvPolynomial σ K) L := IsScalarTower.of_algebraMap_eq' <| by
    ext c
    rw [IsScalarTower.algebraMap_apply K F L, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) F]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial σ K) F L _).symm
  let V := (restrictTotalDegree τ K D).map (aeval x).toLinearMap
  apply finrank_le_of_fieldNorm V.subtype Subtype.val_injective
  rintro ⟨v,p,hp,rfl⟩
  have hd : p.totalDegree ≤ D := (mem_restrictTotalDegree _ _ _).mp hp
  have ha : IsIntegral (Pol σ K) (aeval x p) := by
    have hconst (c : K) : IsIntegral (Pol σ K) (algebraMap K L c) := by
      rw [IsScalarTower.algebraMap_apply K (Pol σ K) L]; exact isIntegral_algebraMap
    simpa using isIntegral_scaled_aeval (isIntegral_one (R := Pol σ K)) hconst x
      (T.integral (Pol σ K) isIntegral_one (fun _ => by simpa using isIntegral_algebraMap)) hd
  cases isEmpty_or_nonempty σ with
  | inl hempty =>
    obtain ⟨q,hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F ha)
    refine ⟨q,hq,?_⟩
    have hq0 : q = C (coeff 0 q) := by
      ext m; have : m = 0 := Subsingleton.elim _ _; simp [this]
    rw [hq0, totalDegree_C]; omega
  | inr hn =>
    let i : σ := hn.some
    let R := degreeRing σ K F
    let : Algebra K R := ((algebraMap K F).codRestrict R.toSubring mem_degreeRing_algebraMap).toAlgebra
    let : IsScalarTower K R F := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra R L := RingHom.toAlgebra ((algebraMap F L).comp (algebraMap R F))
    let : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq' <| by
      ext c; rw [IsScalarTower.algebraMap_apply K F L]; rfl
    let root (j : σ) := algebraMap (Pol σ K) L (X j)
    have hmem {z : F} (hz : z ∈ R) : IsIntegral R (algebraMap F L z) :=
      @isIntegral_algebraMap R L _ _ _ (⟨z,hz⟩ : R)
    have hu : IsIntegral R (root i)⁻¹ := by
      simpa only [root, map_inv₀, ← IsScalarTower.algebraMap_apply (Pol σ K) F L] using
        hmem (inv_X_mem_degreeRing (K := K) i)
    have hconst (c : K) : IsIntegral R (algebraMap K L c) := by
      rw [IsScalarTower.algebraMap_apply K F L]; apply hmem; exact mem_degreeRing_algebraMap c
    have hy (j : σ) : IsIntegral R ((root i)⁻¹ * root j) := by
      simpa only [root, map_div₀, div_eq_inv_mul, map_inv₀, map_mul, ← IsScalarTower.algebraMap_apply (Pol σ K) F L]
        using hmem (X_div_X_mem_degreeRing (K := K) i j)
    exact exists_norm_polynomial_of_integral i ha <| isIntegral_scaled_aeval hu hconst x
      (T.integral R hu hy) hd

end Normalization
end Erdos1083.Chardin
