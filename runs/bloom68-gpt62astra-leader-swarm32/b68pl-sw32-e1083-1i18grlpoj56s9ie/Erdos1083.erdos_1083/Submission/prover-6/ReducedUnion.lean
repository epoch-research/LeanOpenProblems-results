import Submission.DistanceEstimateImports
import Submission.SimultaneousNormalization
import Submission.KummerFrameCut

/-! # Reduced Union and its supporting estimates -/

section File_Chardin
/-  # Exact upper bound on Hilbert functions by a norm-and-jets argument -/
noncomputable section
open MvPolynomial Module Finset
open scoped nonZeroDivisors
namespace Erdos1083.Chardin
private abbrev Pol (σ K : Type*) [Field K] := MvPolynomial σ K
variable {σ K : Type*} [Field K]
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
abbrev Mono (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}
noncomputable instance monoFintype [Finite σ] (D : ℕ) : Fintype (Mono σ D) :=
  (Finsupp.finite_of_degree_le D).fintype
private theorem degreeSome [Fintype σ] (m : Option σ →₀ ℕ) :
    m.degree = m none + m.some.degree := by simp [Finsupp.degree_eq_sum, Fintype.sum_option]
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
theorem finrank_restrictTotalDegree [Fintype σ] (D : ℕ) :
    finrank K (restrictTotalDegree σ K D) = (Fintype.card σ + D).choose D := by
  let b : Basis (Mono σ D) K (restrictTotalDegree σ K D) := basisRestrictSupport _ _
  exact (Module.finrank_eq_card_basis b).trans (card_mono D)
section NormBound
variable [Fintype σ] [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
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
end
end File_Chardin

section File_BezoutCut
/-  # A filtered, finite-family version of the hypersurface Bézout inequality -/
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
namespace Erdos1083.BezoutCut
open MvPolynomial Module
variable {σ k ι : Type*} [Fintype σ] [Field k] [Fintype ι]
local notation "R" => MvPolynomial σ k
noncomputable def slice (I : Ideal R) (d : ℕ) : Submodule k (R ⧸ I) :=
  (restrictTotalDegree σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap
instance sliceFinite (I : Ideal R) (d : ℕ) : Module.Finite k (slice I d) := by
  unfold slice
  infer_instance
noncomputable abbrev hilb (I : Ideal R) (d : ℕ) : ℕ := finrank k (slice I d)
private theorem lift_slice (J : Ideal R) (D : ℕ) :
    ∃ L : slice J D →ₗ[k] R, ∀ v, (L v).totalDegree ≤ D ∧
      Ideal.Quotient.mk J (L v) = v.val := by
  let W := restrictTotalDegree σ k D
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap.domRestrict W
  let q' : W →ₗ[k] slice J D := q.codRestrict _ (fun v => ⟨v, v.property, rfl⟩)
  have hq' : Function.Surjective q' := by
    intro v
    obtain ⟨x, hx, hx'⟩ := v.property
    exact ⟨⟨x, hx⟩, Subtype.ext hx'⟩
  obtain ⟨S, hS⟩ := q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq')
  refine ⟨W.subtype.comp S, fun v => ⟨(mem_restrictTotalDegree _ _ _).mp (S v).property, ?_⟩⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hS v)
theorem hilb_step (I : Ideal R) [I.IsPrime] (J : ι → Ideal R) [∀ i, (J i).IsPrime]
    (hIJ : ∀ i, I ≤ J i) (f : R) (hf : f ∉ I) (hJf : ∀ i, f ∈ J i)
    (q : ι → R) (hsep : ∀ i, q i ∉ J i) (hside : ∀ i j, i ≠ j → q i ∈ J j)
    {e D d : ℕ} (he : f.totalDegree ≤ e)
    (hdeg : ∀ i, (q i).totalDegree + D ≤ d + e) :
    hilb I d + (∑ i, hilb (J i) D) ≤ hilb I (d+e) := by
  classical
  choose L hL using fun i => lift_slice (J i) D
  let V := (i : ι) → slice (J i) D
  let π := (Ideal.Quotient.mkₐ k I)
  let F : slice I d × V →ₗ[k] R ⧸ I :=
    ((LinearMap.mul k _ (π f)).comp ((slice I d).subtype.comp (LinearMap.fst _ _ _))) +
      ∑ i, (LinearMap.mul k _ (π (q i))).comp
        (π.toLinearMap.comp ((L i).comp ((LinearMap.proj i).comp (LinearMap.snd _ _ _))))
  have hF (x : slice I d × V) : F x = π f * x.1.val + ∑ i, π (q i) * π (L i (x.2 i)) := by
    simp [F, LinearMap.sum_apply]
  have hin : ∀ x, F x ∈ slice I (d+e) := by
    intro x
    rw [hF]
    apply Submodule.add_mem
    · obtain ⟨p, hp, hpx⟩ := x.1.property
      refine ⟨p * f, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans
        (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) he)), ?_⟩
      change π (p*f) = _
      rw [map_mul, mul_comm]
      exact congrArg (_ * ·) hpx
    · apply Submodule.sum_mem
      intro i _
      exact ⟨q i * L i (x.2 i), (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add_left (hL i (x.2 i)).1 _).trans (hdeg i))), map_mul π _ _⟩
  let F' : slice I d × V →ₗ[k] slice I (d+e) := F.codRestrict _ hin
  have hzero (x) (hx' : F' x = 0) : x = 0 := by
    have hx := congrArg Subtype.val hx'
    change F x = 0 at hx
    rw [hF] at hx
    have hV : x.2 = 0 := by
      funext i
      have hmod := congrArg (Ideal.Quotient.factorₐ k (hIJ i)) hx
      have hπ (p : R) : Ideal.Quotient.factorₐ k (hIJ i) (π p) = Ideal.Quotient.mk (J i) p := rfl
      simp only [map_add, map_mul, map_sum, map_zero, hπ,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hJf i), zero_mul, zero_add] at hmod
      rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hside j i hji), zero_mul]) (by simp)] at hmod
      have hv := (mul_eq_zero.mp hmod).resolve_left (by simpa only [Ideal.Quotient.eq_zero_iff_mem] using hsep i)
      rw [(hL i (x.2 i)).2] at hv
      exact Subtype.ext hv
    have hq0 (i) : L i (x.2 i) = 0 := by rw [hV, Pi.zero_apply, map_zero]
    simp only [hq0, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hx
    have hfπ : π f ≠ 0 := fun H => hf (Ideal.Quotient.eq_zero_iff_mem.mp H)
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp hx).resolve_left hfπ)) hV
  have hinj : Function.Injective F' := by
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    exact (map_sub F' x y).trans (sub_eq_zero.mpr h)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [V] at h
  have hfrees (i) : Module.Free k (slice (J i) D) := by infer_instance
  have hfreeV : Module.Free k ((i : ι) → slice (J i) D) := by infer_instance
  rw [@Module.finrank_prod k (slice I d) ((i : ι) → slice (J i) D) _ _ _ _ _ _ _ _ _,
    Module.finrank_pi_fintype k (M := fun i => slice (J i) D)] at h
  exact h
omit [Fintype σ] in
private theorem exists_separators (J : ι → Ideal R) [∀ i, (J i).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ J i ≤ J j) :
    ∃ q : ι → R, (∀ i, q i ∉ J i) ∧ ∀ i j, i ≠ j → q i ∈ J j := by
  classical
  have h (i j : ι) : ∃ p : R, p ∉ J i ∧ (i ≠ j → p ∈ J j) := by
    by_cases hij : i = j
    · refine ⟨1, (inferInstance : (J i).IsPrime).one_notMem, ?_⟩
      exact fun h' => (h' hij).elim
    · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (hincomp j i (Ne.symm hij))
      exact ⟨x, hx', fun _ => hx⟩
  choose p hn hm using h
  refine ⟨fun i => ∏ j, p i j, fun i hp => ?_, fun i j hij => ?_⟩
  · exact (Ideal.IsPrime.prod_mem_iff.mp hp).elim (fun j h => hn i j h.2)
  · exact (J j).prod_mem (Finset.mem_univ j) (hm i j hij)
theorem leading_choose {A B C k : ℕ}
    (h : ∀ n, A * n.choose k ≤ B * (n+C).choose k) : A ≤ B := by
  have hpow (n : ℕ) : A*n^k ≤ B*(n+k+C)^k := by
    have hnf : n^k ≤ (n+k).descFactorial k :=
      (Nat.pow_le_pow_left (show n ≤ n+k+1-k by omega) k).trans
        (Nat.pow_sub_le_descFactorial _ _)
    calc
      _ ≤ A*(n+k).descFactorial k := Nat.mul_le_mul_left _ hnf
      _ ≤ B*(n+k+C).descFactorial k := by
        simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm] using
          Nat.mul_le_mul_left (k.factorial) (h (n+k))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hlim := (((tendsto_const_div_atTop_nhds_zero_nat ((k+C:ℕ) : ℝ)).const_add 1).pow k).const_mul
    (B : ℝ)
  have eqlim : (A:ℝ) ≤ (B:ℝ) := by
    apply ge_of_tendsto (f := fun n : ℕ => (B:ℝ)*(1 + (k+C:ℕ)/(n:ℝ))^k) (by simpa using hlim)
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hnat := hpow n
    have hreal : (A:ℝ) * (n:ℝ)^k ≤ (B:ℝ) * ((n:ℝ)+(k+C:ℕ))^k := by
      exact_mod_cast (by simpa only [Nat.add_assoc] using hnat : A*n^k ≤ B*(n+(k+C))^k)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh : (1:ℝ) + (k+C:ℕ)/(n:ℝ) = ((n:ℝ)+(k+C:ℕ))/(n:ℝ) := by
      field_simp
    change (A:ℝ) ≤ B*(1 + (k+C:ℕ)/(n:ℝ))^k
    rw [hh, div_pow, ←mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hn' _)).mpr hreal
  exact_mod_cast eqlim
theorem degree_section_le (I : Ideal R) [I.IsPrime] (J : ι → Ideal R)
    [∀ i, (J i).IsPrime] (hIJ : ∀ i, I ≤ J i) (hincomp : ∀ i j, i ≠ j → ¬ J i ≤ J j)
    (f : R) (hf : f ∉ I) (hJf : ∀ i, f ∈ J i) {e r parentDegree : ℕ} (he : f.totalDegree ≤ e)
    (childDegree offset : ι → ℕ)
    (hparent : ∀ n, hilb I n ≤ parentDegree * (n+(r+1)).choose (r+1))
    (hchild : ∀ i n, childDegree i * (n+r).choose r ≤ hilb (J i) (n+offset i)) :
    (∑ i, childDegree i) ≤ e * parentDegree := by
  classical
  obtain ⟨q, hsep, hside⟩ := exists_separators J hincomp
  let T := ∑ i, offset i
  let C := T + ∑ i, (q i).totalDegree
  let A := ∑ i, childDegree i
  let W (n : ℕ) := ∑ k ∈ Finset.range e, hilb I (n+C+k)
  have step (n : ℕ) : hilb I (n+C) + A * (n+r).choose r ≤ hilb I (n+C+e) := by
    apply le_trans _ (hilb_step I J hIJ f hf hJf q hsep hside he (D := n+T) (d := n+C) ?_)
    · apply Nat.add_le_add_left
      dsimp only [A]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hoff : offset i ≤ T := Finset.single_le_sum (fun j _ => Nat.zero_le (offset j))
        (Finset.mem_univ i)
      refine (hchild i n).trans (Submodule.finrank_mono (Submodule.map_mono ?_))
      intro p hp
      exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans
        (Nat.add_le_add_left hoff n))
    · intro i
      have hq : (q i).totalDegree ≤ ∑ i, (q i).totalDegree := Finset.single_le_sum
        (fun j _ => Nat.zero_le (q j).totalDegree) (Finset.mem_univ i)
      dsimp only [C]; omega
  have ws (n : ℕ) : W n + A*(n+r).choose r ≤ W (n+1) := by
    have window : W n + hilb I (n+C+e) = W (n+1) + hilb I (n+C) := by
      have h := (Finset.sum_range_succ (fun j => hilb I (n+C+j)) e).symm.trans
        (Finset.sum_range_succ' (fun j => hilb I (n+C+j)) e)
      simpa only [W, Nat.add_zero, Nat.add_right_comm n 1 C, Nat.add_assoc,
        Nat.add_comm 1] using h
    grind only [step n]
  have hw (n : ℕ) : A*(n+r).choose (r+1) ≤ W n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step' := ws n
      rw [show n+1+r = (n+r)+1 by omega, Nat.choose_succ_succ, Nat.mul_add, add_comm]
      exact (Nat.add_le_add_right ih _).trans step'
  have h := @leading_choose A (e*parentDegree) (C+e+(r+1)) (r+1)
  apply h
  intro n
  calc
    A * n.choose (r+1) ≤ A * (n+r).choose (r+1) := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ W n := hw n
    _ ≤ ∑ _j ∈ Finset.range e, parentDegree * (n+(C+e+(r+1))).choose (r+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hje := Finset.mem_range.mp hj
      exact (hparent (n+C+j)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
    _ = _ := by simp [Nat.mul_assoc]
end Erdos1083.BezoutCut
end File_BezoutCut

section File_CurveZeros
/-  # Finite zero samples on an affine curve (including after scalar extension) -/
set_option synthInstance.maxHeartbeats 100000
namespace Erdos1083.BezoutCut
open Module MvPolynomial
variable {k σ A : Type*} [Field k] [Fintype σ] [CommRing A] [Algebra k A]
local notation "Pols" => MvPolynomial σ k
omit [Fintype σ] in
theorem hilb_ker_eq (φ : Pols →ₐ[k] A) (d : ℕ) :
    hilb (RingHom.ker φ) d = finrank k ((restrictTotalDegree σ k d).map φ.toLinearMap) := by
  let I := RingHom.ker φ
  let F : Pols ⧸ I →ₐ[k] A := Ideal.Quotient.liftₐ I φ (fun _ h => h)
  have hi : Function.Injective F := φ.toRingHom.kerLift_injective
  have h := ((slice I d).equivMapOfInjective F.toLinearMap hi).finrank_eq
  rw [slice, ← Submodule.map_comp] at h
  exact h
theorem card_curve_zeros [IsDomain A] (φ : Pols →ₐ[k] A) (W : Finset (σ → k))
    (hW : ∀ w ∈ W, RingHom.ker φ ≤ RingHom.ker (aeval w))
    {curveDegree : ℕ} (hcurve : ∀ n, finrank k ((restrictTotalDegree σ k n).map φ.toLinearMap) ≤
      curveDegree * (n+1)) (F : Pols) (hF : φ F ≠ 0) (hzero : ∀ w ∈ W, aeval w F = 0) :
    W.card ≤ F.totalDegree * curveDegree := by
  classical
  let J (w : W) : Ideal Pols := RingHom.ker (aeval w.val)
  have hp (w : W) : (J w).IsPrime := RingHom.ker_isPrime (aeval w.val)
  have hI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hinc (i j : W) (hne : i ≠ j) : ¬ J i ≤ J j := by
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hne'
    intro h
    have hc : X s - C (i.val s) ∈ J i := by change aeval _ _ = _; simp
    have hc' := h hc
    change aeval j.val (X s - C (i.val s)) = 0 at hc'
    simp at hc'
    exact hs (sub_eq_zero.mp hc').symm
  have hchild (w : W) (n : ℕ) : 1 ≤ hilb (J w) n := by
    have ho : (1 : Pols ⧸ J w) ∈ slice (J w) n :=
      ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one (Ideal.Quotient.mkₐ k _)⟩
    have hfree : Module.Free k (slice (J w) n) := by infer_instance
    apply (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := slice (J w) n)).mpr
    exact ⟨⟨1,ho⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have h := degree_section_le (RingHom.ker φ) J (fun i => hW i.val i.property) hinc F hF
    (fun i => hzero i.val i.property) (r := 0) (e := F.totalDegree) le_rfl
    (fun _ => 1) (fun _ => 0) (fun n => by simpa [hilb_ker_eq] using hcurve n)
    (fun w n => by simpa using hchild w n)
  simpa using h
end Erdos1083.BezoutCut
end File_CurveZeros

section File_MetricCurveMass
/-  # Distance palette bounds for marked points on a curve -/
namespace Erdos1083.MetricCurveMass
open Finset MvPolynomial Module
open scoped RealInnerProductSpace EuclideanGeometry
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] [IsDomain A] [Fintype σ]
abbrev HilbBound (φ : MvPolynomial σ k →ₐ[k] A) (e : ℕ) : Prop :=
  ∀ n, finrank k ((restrictTotalDegree σ k n).map φ.toLinearMap) ≤ e * (n+1)
abbrev On (φ : MvPolynomial σ k →ₐ[k] A) (w : σ → k) : Prop :=
  RingHom.ker φ ≤ RingHom.ker (aeval w)
private theorem card_of_tests {e d : ℕ} (φ : MvPolynomial σ k →ₐ[k] A)
    (hcurve : HilbBound φ e) {W : Finset (σ → k)} (hon : ∀w ∈ W, On φ w)
    {w₀ : σ → k} (hbase : w₀ ∈ W) {α : Type*} (D : Finset α) (F : α → MvPolynomial σ k)
    (hproper : ∀t ∈ D, aeval w₀ (F t) ≠ 0) (hdeg : ∀t ∈ D, (F t).totalDegree ≤ d)
    (hcover : ∀w ∈ W, w ≠ w₀ → ∃ t∈D, aeval w (F t) = 0) :
    W.card ≤ d*D.card*e+1 := by
  classical
  let G := ∏ t∈D, F t
  have hG : φ G ≠ 0 := by
    intro hg
    have hh : aeval w₀ G = 0 := hon _ hbase (RingHom.mem_ker.mpr hg)
    rw [show aeval w₀ G = _ from map_prod _ F D] at hh
    exact (prod_ne_zero_iff.mpr hproper) hh
  have hh := BezoutCut.card_curve_zeros φ (W.erase w₀) (fun _ hw => hon _ (mem_of_mem_erase hw))
    hcurve G hG (fun w hw => by
      obtain ⟨t,ht,hvan⟩ := hcover w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
      exact (map_prod _ F D).trans (prod_eq_zero ht hvan))
  have hd : G.totalDegree ≤ d*D.card := (totalDegree_finsetProd D F).trans
    ((sum_le_sum hdeg).trans_eq (by simp [mul_comm]))
  exact (card_erase_add_one hbase).symm.trans_le (Nat.add_le_add_right
    (hh.trans (Nat.mul_le_mul_right _ hd)) _)
private lemma dist_mem {E : Type*} [MetricSpace E] {x y : E} {P : Finset E}
    (hx : x∈P) (hy : y∈P) (hne : x≠y) : dist x y∈distanceSet P :=
  mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩
private lemma ne_zero_of_dist_mem {E : Type*} [MetricSpace E] {P : Finset E} {t : ℝ}
    (ht : t∈distanceSet P) : t ≠ 0 := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ht
  exact dist_ne_zero.mpr (mem_offDiag.mp hx).2.2
section Euclidean
variable {d : ℕ}
private noncomputable def euTest (p : ℝ^d) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, (X i-C (p i))^2 - C (t^2)
private lemma eval_euTest (p x : ℝ^d) (t : ℝ) :
    eval (x : Fin d → ℝ) (euTest p t) = dist p x ^ 2 - t^2 := by
  rw [dist_comm, EuclideanSpace.dist_sq_eq]
  simp [euTest, Real.dist_eq, sq_abs]
private lemma degree_euTest (p : ℝ^d) (t : ℝ) : (euTest p t).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
  apply totalDegree_finsetSum_le
  intro i _
  have h : (X i-C (p i)).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow _ _).trans (by omega)
def coordK (k : Type*) [Field k] [Algebra ℝ k] (p : ℝ^d) : Fin d → k :=
  algebraMap ℝ k ∘ (p : Fin d → ℝ)
theorem euclidean_mass [Algebra ℝ k] (φ : MvPolynomial (Fin d) k →ₐ[k] A)
    {e : ℕ} (hcurve : HilbBound φ e) (P : Finset (ℝ^d)) (W : Finset (Fin d → k))
    (hW : ∀w∈W, ∃ x∈P, w=coordK k x) (hon : ∀w∈W, On φ w) :
    W.card ≤ 2*distinctDistances P*e+1 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · simp
  obtain ⟨p,hp,rfl⟩ := hW _ hw
  let c := algebraMap ℝ k
  exact card_of_tests φ hcurve hon hw (distanceSet P) (fun t => MvPolynomial.map c (euTest p t))
    (fun t ht => by
      change eval (c ∘ (p : Fin d → ℝ)) (MvPolynomial.map c _) ≠ 0
      rw [← map_eval,eval_euTest,dist_self]
      simpa [c] using pow_ne_zero 2 (ne_zero_of_dist_mem ht))
    (fun t _ => (Finset.sup_mono (support_map_subset c _)).trans (degree_euTest p t))
    (fun w hwm hne => by
      obtain ⟨x,hx,rfl⟩ := hW _ hwm
      refine ⟨dist p x,dist_mem hp hx (fun h => hne (by rw [h])),?_⟩
      change eval (c ∘ (x : Fin d → ℝ)) (MvPolynomial.map c _) = 0
      rw [← map_eval,eval_euTest,sub_self,map_zero])
end Euclidean
section Gnomonic
variable {d : ℕ}
noncomputable def site (x : ℝ^(d+1)) : Fin d → ℝ := fun i => x i.succ / x 0
noncomputable def siteK (k : Type*) [Field k] [Algebra ℝ k] (x : ℝ^(d+1)) : Fin d → k :=
  algebraMap ℝ k ∘ site x
@[simp] lemma site_neg (x : ℝ^(d+1)) : site (-x) = site x := by
  funext i; simp [site]
private noncomputable def lin (p : ℝ^(d+1)) : MvPolynomial (Fin d) ℝ :=
  C (p 0) + ∑ i, C (p i.succ) * X i
private noncomputable def den (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  1 + ∑ i, X i ^ 2
noncomputable def cosine (t : ℝ) := 1 - t^2/2
private noncomputable def sphereTest (p : ℝ^(d+1)) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  lin p ^ 2 - C ((cosine t)^2) * den d
private lemma scaled_lin (p x : ℝ^(d+1)) (h : x 0 ≠ 0) :
    x 0 * eval (site x) (lin p) = inner ℝ p x := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [lin,map_add,map_sum,map_mul,eval_C,eval_X,site,Real.inner_apply,mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro i _; field_simp
private lemma scaled_den (x : ℝ^(d+1)) (h : x 0 ≠ 0) :
    (x 0)^2 * eval (site x) (den d) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp only [den,map_add,map_one,map_sum,map_pow,eval_X,site,mul_add,Finset.mul_sum,mul_one]
  congr 1
  apply Finset.sum_congr rfl; intro i _; field_simp
private lemma sphereTest_scaled (p x : ℝ^(d+1)) (h : x 0 ≠ 0) (t : ℝ) :
    (x 0)^2 * eval (site x) (sphereTest p t) = (inner ℝ p x)^2 - (cosine t)^2*‖x‖^2 := by
  simp only [sphereTest,map_sub,map_mul,map_pow,eval_C]
  calc _ = (x 0 * eval (site x) (lin p))^2 - (cosine t)^2*((x 0)^2*eval (site x) (den d)) := by ring
       _ = _ := by rw [scaled_lin _ _ h,scaled_den _ h]
private lemma degree_sphereTest (p : ℝ^(d+1)) (t : ℝ) : (sphereTest p t).totalDegree ≤ 2 := by
  have hd : (den d).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le (fun i _ => ?_)))
    exact (totalDegree_pow _ _).trans (by simp)
  have hl : (lin p).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le (fun i _ => ?_)))
    exact (totalDegree_mul _ _).trans (by simp)
  apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hd)
private lemma cosine_eq {p x : ℝ^(d+1)} (hp : ‖p‖=1) (hx : ‖x‖=1) :
    cosine (dist p x) = inner ℝ p x := by
  rw [cosine,dist_eq_norm,norm_sub_sq_real,hp,hx]; ring
private lemma eq_or_neg_of_inner_sq {p x : ℝ^(d+1)} (hp : ‖p‖=1) (hx : ‖x‖=1)
    (he : (inner ℝ p x)^2 = 1) : x=p ∨ x= -p := by
  rcases sq_eq_one_iff.mp he with hh|hh
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real p x, norm_sub_rev p x]
  · right
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    rw [add_comm x p]; nlinarith [norm_add_sq_real p x]
theorem gnomonic_mass [Algebra ℝ k] {E : Type*} [MetricSpace E] (R : E → ℝ^(d+1)) (hR : Isometry R)
    (φ : MvPolynomial (Fin d) k →ₐ[k] A) {e : ℕ} (hcurve : HilbBound φ e)
    (P : Finset E) (hunit : ∀p∈P, ‖R p‖ = 1) (W : Finset (Fin d → k))
    (hW : ∀w∈W, ∃ p∈P, (R p) 0 ≠ 0 ∧ w = siteK k (R p)) (hon : ∀w∈W, On φ w) :
    W.card ≤ 2*distinctDistances P*e+1 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl|⟨w₀,hw₀⟩
  · simp
  obtain ⟨p,hp,hp₀,rfl⟩ := hW _ hw₀
  let D := (distanceSet P).filter fun t => (cosine t)^2 ≠ 1
  let c := algebraMap ℝ k
  let F := fun t => MvPolynomial.map c (sphereTest (R p) t)
  have hu := hunit _ hp
  have hd : D.card ≤ distinctDistances P := card_filter_le ..
  apply (card_of_tests φ hcurve hon hw₀ D F (d:=2) ?_ ?_ ?_).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) _
  · intro t ht
    change eval (c ∘ site (R p)) (MvPolynomial.map c _) ≠ 0
    rw [← map_eval,map_ne_zero_iff _ c.injective]
    intro he
    have hh := sphereTest_scaled (R p) (R p) hp₀ t
    rw [he, mul_zero,real_inner_self_eq_norm_sq,hu] at hh
    exact (mem_filter.mp ht).2 (by linarith)
  · intro t _; exact (Finset.sup_mono (support_map_subset c _)).trans (degree_sphereTest ..)
  · intro w hwm hne; obtain ⟨x,hx,hx₀,rfl⟩ := hW _ hwm
    have hu' := hunit _ hx
    have hh : cosine (dist p x) = inner ℝ (R p) (R x) := by rw [← hR.dist_eq]; exact cosine_eq hu hu'
    have hne' : p ≠ x := fun he => hne (by rw [he])
    refine ⟨dist p x,mem_filter.mpr ⟨dist_mem hp hx hne',fun hq => ?_⟩,?_⟩
    · rw [hh] at hq
      rcases eq_or_neg_of_inner_sq hu hu' hq with hr | hr
      · exact hne (by rw [hr])
      · exact hne (by simp [siteK,hr])
    · change eval (c ∘ site (R x)) (MvPolynomial.map c _) = 0
      rw [← map_eval,map_eq_zero_iff _ c.injective]
      have he := sphereTest_scaled (R p) (R x) hx₀ (dist p x)
      rw [hh,hu'] at he
      simpa [hx₀] using he
end Gnomonic
section Ideals
variable [Algebra ℝ k] {d : ℕ}
end Ideals
end Erdos1083.MetricCurveMass
end File_MetricCurveMass

section File_HypersurfacePurity
/-  # Dimension purity for hypersurfaces in a finite integral normalization -/
namespace Erdos1083.Purity
open MvPolynomial Algebra Function
variable {k σ B : Type*} [Field k]
theorem coord_basis_of_principal (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    {g : MvPolynomial σ k} (hp : p = Ideal.span {g}) {i : σ} (hi : i ∈ g.vars) :
    IsTranscendenceBasis k (fun j : {j // j ≠ i} => Ideal.Quotient.mk p (X (R:=k) j.val)) := by
  classical
  let q := Ideal.Quotient.mkₐ k p
  let x (j : σ) := q (X j)
  let v (j : {j // j ≠ i}) := x j.val
  have heq : aeval x = q := by ext j; simp [x]
  have hvr : aeval v = q.comp (rename Subtype.val) := by ext j; simp [v,x]
  have hgz : g ≠ 0 := by intro hz; simp [hz] at hi
  have hx : ¬ AlgebraicIndependent k x := by
    intro H
    have hg : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hp ▸ Ideal.subset_span (by simp))
    exact hgz (H.eq_zero_of_aeval_eq_zero _ (heq.symm ▸ hg))
  have hv : AlgebraicIndependent k v := by
    rw [algebraicIndependent_iff_injective_aeval, hvr]
    apply (injective_iff_map_eq_zero _).mpr
    intro h hz
    by_contra hne
    let h' := rename (R:=k) (Subtype.val : {j // j ≠ i} → σ) h
    have hh' : h' ≠ 0 := by simpa only [h', map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)] using hne
    have hdiv : g ∣ h' := Ideal.mem_span_singleton.mp (hp ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨b,hb⟩ := hdiv
    have hb0 : b ≠ 0 := by intro ho; simp [hb, ho] at hh'
    have hd0 : degreeOf i h' = 0 := by
      by_contra h'
      have hxmem := vars_rename _ h (mem_vars_iff_degreeOf_ne_zero.mpr h')
      rcases Finset.mem_image.mp hxmem with ⟨j,_, hji⟩
      exact j.property hji
    rw [hb, degreeOf_mul_eq hgz hb0] at hd0
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (by omega)
  have hxm : IsAlgebraic (adjoin k (Set.range v)) (x i) := by
    by_contra! hm
    have hopt := (hv.option_iff_transcendental _).mpr hm
    have hall : AlgebraicIndependent k (x ∘ Equiv.optionSubtypeNe i) := by
      convert hopt using 1
      funext j; cases j <;> rfl
    have hall' := hall.comp (Equiv.optionSubtypeNe i).symm (Equiv.optionSubtypeNe i).symm.injective
    exact hx (by simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hall')
  apply hv.isTranscendenceBasis_iff_isAlgebraic.mpr
  have ht : adjoin k (Set.range x) = ⊤ := by
    rw [adjoin_range_eq_range_aeval, heq]
    exact (AlgHom.range_eq_top q).2 (Ideal.Quotient.mkₐ_surjective _ _)
  refine ⟨fun a => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x) ?_ ?_⟩
  · rintro z ⟨⟨j,rfl⟩, hj⟩
    by_cases H : j = i
    · simpa only [H] using hxm
    · exact (hj ⟨⟨j,H⟩,rfl⟩).elim
  · have ha : a ∈ adjoin k (Set.range x) := by rw [ht]; trivial
    exact isAlgebraic_algebraMap (R := adjoin k (Set.range x)) (A := MvPolynomial σ k ⧸ p) ⟨a,ha⟩
section Normalized
local notation "R" => MvPolynomial σ k
variable [Finite σ] [CommRing B] [IsDomain B] [Algebra k B] [Algebra (MvPolynomial σ k) B]
  [IsScalarTower k (MvPolynomial σ k) B] [FaithfulSMul (MvPolynomial σ k) B] [Algebra.IsIntegral (MvPolynomial σ k) B] [IsNoetherianRing B]
theorem basis_of_height_le_one (Q : Ideal B) [Q.IsPrime] (hq : Q.height ≤ 1) (hq0 : Q ≠ ⊥) :
    ∃ i : σ, IsTranscendenceBasis k (fun j : {j // j ≠ i} =>
      Ideal.Quotient.mk Q (algebraMap R B (X j.val))) := by
  classical
  let p := Q.under R
  have hpb : p ≠ ⊥ := Q.under_ne_bot R hq0
  have hhp : p.height = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr fun h => hpb (Ideal.height_eq_zero_iff_eq_bot.mp h))
    exact (le_iff_exists_add.mpr ⟨_, (Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q)⟩).trans hq
  obtain ⟨g, hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hhp
  have hg0 : g ≠ 0 := fun h => hpb (by simpa [h] using hg)
  have hnonemp : g.vars.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hsc : g.coeff 0 ≠ 0 := fun h => hg0 (hc.trans (by simp [h]))
    have hu : IsUnit g := hc ▸ (hsc.isUnit.map C)
    exact Ideal.IsPrime.ne_top' (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  obtain ⟨i,hi⟩ := hnonemp
  have hqi : Algebra.IsIntegral (R ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebra_isIntegral_of_liesOver Q p
  have ha : Algebra.IsAlgebraic (R ⧸ p) (B ⧸ Q) := ⟨fun x => (hqi.1 x).isAlgebraic⟩
  exact ⟨i, (coord_basis_of_principal p hg hi).algebraMap_comp (A := B ⧸ Q)⟩
end Normalized
section Ambient
variable {S : Type*} [CommRing S] [Algebra k S] [IsNoetherianRing S] [Finite σ]
theorem exists_basis_on_component (I : Ideal S) [I.IsPrime]
    [Algebra (MvPolynomial σ k) (S ⧸ I)] [IsScalarTower k (MvPolynomial σ k) (S ⧸ I)]
    [FaithfulSMul (MvPolynomial σ k) (S ⧸ I)] [Algebra.IsIntegral (MvPolynomial σ k) (S ⧸ I)]
    (Q : Ideal S) {f : S} (hf : f ∉ I) (hm : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    ∃ i : σ, ∃ x : {j // j ≠ i} → S ⧸ Q, IsTranscendenceBasis k x := by
  let q := Q.map (Ideal.Quotient.mk I)
  have : Q.IsPrime := hm.isPrime
  have hIQ : I ≤ Q := le_sup_left.trans hm.le
  have hq : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans_le hIQ)
  have hq0 : q ≠ ⊥ := by
    intro h
    have hmem : Ideal.Quotient.mk I f ∈ q := Ideal.mem_map_of_mem _
      ((le_sup_right.trans hm.le : Ideal.span {f} ≤ Q) (Ideal.subset_span (Set.mem_singleton f)))
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mp (h ▸ hmem : Ideal.Quotient.mk I f ∈ (⊥ : Ideal (S ⧸ I))))
  obtain ⟨i, hi⟩ := basis_of_height_le_one (k := k) (σ := σ) q
    (Ideal.map_height_le_one_of_mem_minimalPrimes hm) hq0
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ k hIQ
  exact ⟨i, _, e.isTranscendenceBasis_iff.mpr hi⟩
end Ambient
end Erdos1083.Purity
end File_HypersurfacePurity

section File_AffineDim
/-  # Dimension and purity of finite-type affine coordinate domains -/
namespace Erdos1083.Affine
open Algebra MvPolynomial Function
variable (k : Type*) {S : Type*} [Field k] [CommRing S] [Algebra k S]
noncomputable def dim (I : Ideal S) : ℕ := (trdeg k (S ⧸ I)).toNat
theorem dim_of_basis (I : Ideal S) [I.IsPrime] {τ : Type*} [Fintype τ] {x : τ → S ⧸ I}
    (hx : IsTranscendenceBasis k x) : dim k I = Fintype.card τ := by
  have h := congrArg Cardinal.toNat hx.lift_cardinalMk_eq_trdeg
  exact (by simpa [dim] using h.symm)
theorem dim_antitone [Algebra.FiniteType k S] {I J : Ideal S} (hIJ : I ≤ J) : dim k J ≤ dim k I :=
  Cardinal.toNat_le_toNat (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hIJ)
    (Ideal.Quotient.factor_surjective hIJ)) (trdeg_lt_aleph0_of_finiteType (R := k) (S := S ⧸ I))
variable [Algebra.FiniteType k S]
theorem dim_section_add_one (I Q : Ideal S) [I.IsPrime] {f : S} (hf : f ∉ I)
    (hm : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) : dim k Q + 1 = dim k I := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨r,φ,hφ,hi⟩ := exists_integral_inj_algHom_of_fg k (S ⧸ I)
  let R := MvPolynomial (Fin r) k
  let : Algebra R (S ⧸ I) := φ.toRingHom.toAlgebra
  have hT : IsScalarTower k R (S ⧸ I) := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hfd : FaithfulSMul R (S ⧸ I) := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have hint : Algebra.IsIntegral R (S ⧸ I) := algebraMap_isIntegral_iff.mp hi
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin r) k).algebraMap_comp (A := S ⧸ I)
  have hparent : dim k I = r := by simpa using dim_of_basis k I hb
  obtain ⟨i,x,hx⟩ := Purity.exists_basis_on_component (σ := Fin r) (k := k) I Q hf hm
  have := hm.isPrime
  rw [dim_of_basis k Q hx, hparent]
  simpa using (Fintype.card_congr (Equiv.optionSubtypeNe i))
theorem dim_strictAnti {I J : Ideal S} [I.IsPrime] [J.IsPrime] (hIJ : I < J) : dim k J < dim k I := by
  obtain ⟨f,hfJ,hfI⟩ := SetLike.exists_of_lt hIJ
  obtain ⟨Q,hm,hQJ⟩ := Ideal.exists_minimalPrimes_le (I := I ⊔ Ideal.span {f})
    (sup_le hIJ.le (J.span_singleton_le_iff_mem.mpr hfJ))
  have h := dim_section_add_one k I Q hfI hm
  have h' := dim_antitone k hQJ
  omega
end Erdos1083.Affine
end File_AffineDim

section File_AffineDegree
/-  # Projection-independent affine degree from Hilbert coefficient witnesses -/
namespace Erdos1083.Affine
open MvPolynomial Module BezoutCut
variable {k σ : Type*} [Field k]
local notation "Pols" => MvPolynomial σ k
def Upper (I : Ideal Pols) (e : ℕ) : Prop :=
  ∀ n, hilb I n ≤ e * (n + dim k I).choose (dim k I)
def Lower (I : Ideal Pols) (e : ℕ) : Prop :=
  ∃ t, ∀ n, e * (n + dim k I).choose (dim k I) ≤ hilb I (n+t)
structure HasDegree (I : Ideal Pols) (e : ℕ) : Prop where
  upper : Upper I e
  lower : Lower I e
noncomputable def degree (I : Ideal Pols) : ℕ := sInf {e | Upper I e}
theorem Lower.le_upper {I : Ideal Pols} {e e' : ℕ} (h : Lower I e) (h' : Upper I e') : e ≤ e' := by
  obtain ⟨t,h⟩ := h
  apply BezoutCut.leading_choose (C := t + dim k I) (k := dim k I)
  intro n
  calc
    e * n.choose (dim k I) ≤ e * (n+dim k I).choose (dim k I) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ hilb I (n+t) := h n
    _ ≤ _ := by simpa only [Nat.add_assoc] using h' (n+t)
theorem degree_eq_of_bounds {I : Ideal Pols} {e : ℕ} (he : HasDegree I e) : degree I = e := by
  have hu : degree I ∈ {d | Upper I d} := Nat.sInf_mem (s := {d | Upper I d}) ⟨e,he.upper⟩
  exact le_antisymm (Nat.sInf_le (s := {d | Upper I d}) he.upper) (he.lower.le_upper hu)
theorem hasDegree_degree {I : Ideal Pols} (hw : ∃ b, HasDegree I b) : HasDegree I (degree I) := by
  obtain ⟨e,he⟩ := hw
  simpa only [degree_eq_of_bounds he] using he
noncomputable def components {S : Type*} [CommRing S] [IsNoetherianRing S] (H : Ideal S) :
    Finset (Ideal S) := (H.finite_minimalPrimes_of_isNoetherianRing S).toFinset
@[simp]
lemma mem_components {S : Type*} [CommRing S] [IsNoetherianRing S] {H Q : Ideal S} :
    Q ∈ components H ↔ Q ∈ H.minimalPrimes := Set.Finite.mem_toFinset _
theorem sum_degree_components [Fintype σ] (I : Ideal Pols) [I.IsPrime] (F : Pols) (hF : F ∉ I)
    (J : Finset (Ideal Pols)) (hJ : ∀ p ∈ J, p ∈ (I ⊔ Ideal.span {F}).minimalPrimes)
    (hp : ∃ e, HasDegree I e) (hc : ∀ p ∈ J, ∃ e, HasDegree p e) :
    (∑ p ∈ J, degree p) ≤ F.totalDegree * degree I := by
  classical
  by_cases h : J.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨p0,h0⟩ := h
  let r := dim k p0
  have hparent : r+1 = dim k I := dim_section_add_one k I p0 hF (hJ p0 h0)
  have hdim (p : J) : dim k p.val = r := by
    have h := dim_section_add_one k I p.val hF (hJ p.val p.property)
    omega
  have hprime (p : J) : p.val.IsPrime := (hJ p.val p.property).isPrime
  have incomp (p q : J) (h : p ≠ q) : ¬ p.val ≤ q.val := by
    intro hpq
    have he := (hJ q.val q.property).2 (hJ p.val p.property).1 hpq
    exact h (Subtype.ext (hpq.antisymm he))
  choose t ht using fun p : J => (hasDegree_degree (hc p.val p.property)).lower
  have h := BezoutCut.degree_section_le I (fun p : J => p.val)
    (fun i => le_sup_left.trans (hJ _ i.property).le) incomp F hF
    (fun i => (le_sup_right.trans (hJ _ i.property).le : Ideal.span {F} ≤ i.val)
        (Ideal.subset_span (Set.mem_singleton F))) (e := F.totalDegree) le_rfl
    (fun p => degree p.val) t (r := r)
    (fun n => by simpa only [hparent] using (hasDegree_degree hp).upper n)
    (fun i n => by simpa only [hdim i] using ht i n)
  rw [Finset.sum_subtype J (fun _ => Iff.rfl) degree]
  exact h
end Erdos1083.Affine
end File_AffineDegree

section File_ProjectionUpper
/-  # Sharp upper Hilbert bound for a finite linear projection -/
noncomputable section
namespace Erdos1083.NormField
open Module MvPolynomial LinearNormalization
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d r : ℕ}
theorem FiniteProjection.transfers {c : Fin r → Fin d → K} {x : Fin d → L}
    (hp : FiniteProjection c x) : Chardin.Transfers (K := K) x (linParam c x) := by
  intro S u hu hy i
  let A := scaledAdjoin (K := K) u (linParam c x)
  let B := (integralClosure S L).restrictScalars K
  have hle : A ≤ B := by
    apply Algebra.adjoin_le; intro a ha; rcases ha with ha | ⟨j,rfl⟩
    · subst a; exact isIntegral_algebraMap (x := (⟨u,hu⟩ : S))
    · exact hy j
  have h : IsIntegral (integralClosure S L) (u*x i) :=
    (hp.scaled u i).map_of_comp_eq (T := B) (Subalgebra.inclusion hle) (RingHom.id _) rfl
  exact isIntegral_trans (A := integralClosure S L) _ h
theorem FiniteProjection.hilbert_upper [Infinite K] {c : Fin r → Fin d → K} {x : Fin d → L}
    (hp : FiniteProjection c x) (D : ℕ) :
    finrank K ((restrictTotalDegree (Fin d) K D).map (aeval x).toLinearMap) ≤
      finrank (base K (linParam c x)) L * (D+r).choose r := by
  let y := linParam c x
  let F := base K y
  have : IsFractionRing (MvPolynomial (Fin r) K) F := fractionBase K y hp.basis.1
  have : FiniteDimensional F L := hp.finite
  let : Algebra (MvPolynomial (Fin r) K) L := (aeval y).toRingHom.toAlgebra
  let : IsScalarTower (MvPolynomial (Fin r) K) F L := .of_algebraMap_eq fun p => (coe_polyMap K y p).symm
  have hT : Chardin.Transfers (K := K) x fun i : Fin r => algebraMap (MvPolynomial (Fin r) K) L (X i) := by
    change Chardin.Transfers x fun i : Fin r => aeval y (X i : MvPolynomial (Fin r) K)
    simpa only [aeval_X] using hp.transfers
  rw [Nat.add_comm D r, Nat.choose_symm_add]
  simpa only [Fintype.card_fin] using Chardin.hilbert_le_of_transfers (F := F) x hT D
theorem FiniteProjection.quotient_hilbert_upper [Infinite K] {c : Fin r → Fin d → K}
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hp : FiniteProjection c (fracCoord K I)) (D : ℕ) :
    finrank K ((restrictTotalDegree (Fin d) K D).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      finrank (base K (linParam c (fracCoord K I))) (funcField K I) * (D+r).choose r := by
  let V := (restrictTotalDegree (Fin d) K D).map (Ideal.Quotient.mkₐ K I).toLinearMap
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin d) K ⧸ I) (funcField K I)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have h := (V.equivMapOfInjective φ.toLinearMap hφ).finrank_eq
  rw [show V.map φ.toLinearMap = (restrictTotalDegree (Fin d) K D).map (aeval (fracCoord K I)).toLinearMap by
    dsimp only [V]; rw [← Submodule.map_comp]; congr 1; apply LinearMap.ext; intro p; exact (fracCoord_eval K I p).symm] at h
  exact h.trans_le (hp.hilbert_upper D)
private theorem scaledIntegral {c : Fin r → Fin d → K} {x : Fin d → L}
    (hp : FiniteProjection c x) (R : Type*) [CommRing R] [Algebra K R] [Algebra R L]
    [IsScalarTower K R L] {u : L} (hu : IsIntegral R u)
    (hy : ∀ j, IsIntegral R (u * linParam c x j))
    (p : MvPolynomial (Fin d) K) : IsIntegral R (u^p.totalDegree * aeval x p) := by
  let B := (integralClosure R L).restrictScalars K
  have hx (i) : IsIntegral R (u * x i) := by
    have h : IsIntegral (integralClosure R L) (u*x i) :=
      hp.transfers B u hu (fun j => isIntegral_algebraMap (x := (⟨_,hy j⟩ : B))) i
    exact isIntegral_trans (R := R) (A := integralClosure R L) _ h
  have hK (c : K) : IsIntegral R (algebraMap K L c) := by
    rw [IsScalarTower.algebraMap_apply K R L]; exact isIntegral_algebraMap
  exact Chardin.isIntegral_scaled_aeval hu hK x hx le_rfl
theorem FiniteProjection.exists_norm_polynomial {c : Fin r → Fin d → K} {x : Fin d → L}
    (hp : FiniteProjection c x) (p : MvPolynomial (Fin d) K) : ∃ q : MvPolynomial (Fin r) K,
      polyHom K (linParam c x) q = Algebra.norm (base K (linParam c x)) (aeval x p) ∧
      q.totalDegree ≤ finrank (base K (linParam c x)) L * p.totalDegree := by
  classical
  let y := linParam c x
  let F := base K y
  let A := MvPolynomial (Fin r) K
  have : IsFractionRing A F := fractionBase K y hp.basis.1
  have : FiniteDimensional F L := hp.finite
  let : Algebra A L := (aeval y).toRingHom.toAlgebra
  let : IsScalarTower K A L := .of_algebraMap_eq fun s => ((aeval y).commutes s).symm
  let : IsScalarTower A F L := .of_algebraMap_eq fun q => (coe_polyMap K y q).symm
  have hY (i : Fin r) : algebraMap A L (X i) = y i := aeval_X y i
  have hplain : IsIntegral A (aeval x p) := by
    simpa only [one_pow, one_mul] using scaledIntegral hp A (u := 1) isIntegral_one
      (fun j => by rw [one_mul, show linParam c x j = _ from (hY j).symm]; exact isIntegral_algebraMap) p
  cases isEmpty_or_nonempty (Fin r) with
  | inl h =>
    obtain ⟨q,hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm F hplain)
    refine ⟨q,hq,?_⟩
    have hq0 : q = C (coeff 0 q) := by ext m; have : m = 0 := Subsingleton.elim _ _; simp [this]
    rw [hq0, totalDegree_C]; omega
  | inr h =>
    let i := h.some
    let R := Chardin.degreeRing (Fin r) K F
    have hc (a : K) : algebraMap K F a ∈ R := by
      refine ⟨C a,1,one_ne_zero,by simp,?_⟩
      rw [IsScalarTower.algebraMap_apply K A F, MvPolynomial.algebraMap_eq]; simp; rfl
    let : Algebra K R := ((algebraMap K F).codRestrict R.toSubring hc).toAlgebra
    let : Algebra R L := RingHom.toAlgebra ((algebraMap F L).comp (algebraMap R F))
    let : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq' (by ext a; rw [IsScalarTower.algebraMap_apply K F L]; rfl)
    have hmem {z : F} (hz : z ∈ R) : IsIntegral R (algebraMap F L z) :=
      @isIntegral_algebraMap R L _ _ _ (⟨z,hz⟩ : R)
    have he (j : Fin r) : algebraMap F L (algebraMap A F (X j)) = y j :=
      (IsScalarTower.algebraMap_apply A F L (X j)).symm.trans (hY j)
    have hu : IsIntegral R (y i)⁻¹ := by
      rw [← he]; simpa only [map_inv₀] using hmem (Chardin.inv_X_mem_degreeRing (K := K) i)
    have hy (j : Fin r) : IsIntegral R ((y i)⁻¹ * y j) := by
      rw [← he i, ← he j]; simpa only [map_div₀, div_eq_inv_mul, map_inv₀, map_mul] using
        hmem (Chardin.X_div_X_mem_degreeRing (K := K) i j)
    have hz := scaledIntegral hp R hu hy p
    rw [← hY] at hz
    exact Chardin.exists_norm_polynomial_of_integral i hplain hz
end Erdos1083.NormField
end
end File_ProjectionUpper

section File_ProjectionLower
/-  # A monomial basis of an affine function field over a finite linear projection -/
namespace Erdos1083.NormField
open Module MvPolynomial Function Set IntermediateField Submodule
variable {σ : Type*} (K F : Type*) {L : Type*} [Field K] [Field F] [Field L]
variable [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
theorem span_monomials [Algebra.IsAlgebraic F L] (x : σ → L) (hg : base K x = ⊤) :
    span F (Set.range fun m : σ →₀ ℕ => aeval x (monomial m (1 : K))) = ⊤ := by
  have ht : Algebra.adjoin F (Set.range x) = ⊤ := IntermediateField.adjoin_eq_top_iff.mp
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hg)
  have hsurj : Function.Surjective (aeval x : MvPolynomial σ F →ₐ[F] L) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  let g := (aeval x : MvPolynomial σ F →ₐ[F] L).toLinearMap
  have H := congrArg (Submodule.map g) (basisMonomials σ F).span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at H
  simpa only [g, coe_basisMonomials, LinearMap.coe_coe, AlgHom.toLinearMap_apply,
    Function.comp_def, aeval_monomial, map_one, one_mul] using H
theorem exists_monomial_basis [FiniteDimensional F L] (x : σ → L) (hg : base K x = ⊤) :
    ∃ m : Fin (finrank F L) → (σ →₀ ℕ),
      LinearIndependent F (fun i => aeval x (monomial (m i) (1 : K))) ∧
      span F (Set.range fun i => aeval x (monomial (m i) (1 : K))) = ⊤ := by
  classical
  let S := Set.range fun m : σ →₀ ℕ => aeval x (monomial m (1 : K))
  have hs : span F S = ⊤ := span_monomials K F x hg
  have h := Submodule.exists_fun_fin_finrank_span_eq F S
  rw [hs, finrank_top] at h
  obtain ⟨f, hf, hspan, hli⟩ := h
  choose m hm using hf
  exact ⟨m, by simpa only [hm] using hli, by simpa only [hm] using hspan⟩
theorem FiniteProjection.shifted_lower {d r : ℕ} {c : Fin r → Fin d → K}
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (h : FiniteProjection c (fracCoord K I)) :
    ∃ s : ℕ, ∀ n, finrank (base K (linParam c (fracCoord K I))) (funcField K I) *
      (n+r).choose r ≤ finrank K ((restrictTotalDegree (Fin d) K (n+s)).map
        (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  classical
  let A := MvPolynomial (Fin d) K ⧸ I
  let T := funcField K I
  let x := fracCoord K I
  let y := linParam c x
  let B := base K y
  have : FiniteDimensional B T := h.finite
  let φ := Ideal.Quotient.mkₐ K I
  let J := IsScalarTower.toAlgHom K A T
  let b : Fin r → MvPolynomial (Fin d) K := linParam c (X (R := K))
  let u (j : Fin r) : B := ⟨y j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp B.val h.basis.1
  have hφ (p : MvPolynomial (Fin d) K) : J (φ p) = aeval x p := (fracCoord_eval K I p).symm
  have hb (j) : (b j).totalDegree ≤ 1 := by
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le _)
    intro i _
    exact (totalDegree_smul_le _ _).trans (le_of_eq (totalDegree_X i))
  have hcomm (j : Fin r) (a : A) : J.toLinearMap (φ (b j) * a) = u j • J.toLinearMap a := by
    change J (φ (b j) * a) = y j * J a
    rw [map_mul, hφ]
    simp [b, y, linParam]
  obtain ⟨m, hli, _⟩ := exists_monomial_basis K B x (fracCoord_gen K I)
  let v (i : Fin (finrank B T)) : MvPolynomial (Fin d) K := monomial (m i) 1
  let s := Finset.univ.sup fun i => (v i).totalDegree
  have hv i : (v i).totalDegree ≤ s := Finset.le_sup (f := fun i => (v i).totalDegree) (Finset.mem_univ i)
  have hi : LinearIndependent B (fun i => J.toLinearMap (φ (v i))) := by
    simpa only [AlgHom.toLinearMap_apply, hφ, v] using hli
  refine ⟨s, fun n => ?_⟩
  have H := FiberRank.choose_slice_lower φ J.toLinearMap b hb u hu hcomm v s n hv hi
  rw [Fintype.card_fin, Fintype.card_fin, Nat.add_comm r n, Nat.choose_symm_add, Nat.add_comm s n] at H
  exact H
end Erdos1083.NormField
end File_ProjectionLower

section File_CommonDegree
/-  # Existence of canonical degree witnesses for affine prime ideals -/
namespace Erdos1083
open MvPolynomial Module
namespace NormField
variable {K : Type*} [Field K] {d r : ℕ} {c : Fin r → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
theorem FiniteProjection.quot_dim (h : FiniteProjection c (fracCoord K I)) : Affine.dim K I = r := by
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin d) K ⧸ I) (funcField K I)
  let y := linParam c (quotCoord K I)
  have hφ : φ ∘ y = linParam c (fracCoord K I) := by
    ext i
    change φ (∑ j, c i j • quotCoord K I j) = ∑ j, c i j • φ (quotCoord K I j)
    simp
  have hy : IsTranscendenceBasis K y := IsTranscendenceBasis.of_comp φ
    (IsFractionRing.injective _ _) (hφ ▸ h.basis)
  simpa using Affine.dim_of_basis K I hy
theorem FiniteProjection.hasDegree [Infinite K] (h : FiniteProjection c (fracCoord K I)) :
    Affine.HasDegree I (finrank (base K (linParam c (fracCoord K I))) (funcField K I)) := by
  have hd := h.quot_dim I
  refine ⟨fun n => ?_, ?_⟩
  · rw [hd]
    exact h.quotient_hilbert_upper I n
  · unfold Affine.Lower
    rw [hd]
    exact h.shifted_lower K I
theorem FiniteProjection.degree_eq [Infinite K] (h : FiniteProjection c (fracCoord K I)) :
    Affine.degree I = finrank (base K (linParam c (fracCoord K I))) (funcField K I) :=
  Affine.degree_eq_of_bounds (h.hasDegree I)
theorem exists_projection [Infinite K] : ∃ r ≤ d, ∃ c : Fin r → Fin d → K,
    FiniteProjection c (fracCoord K I) := by
  obtain ⟨r, hr, c, hc⟩ := exists_simultaneous (K := K) (J := Unit)
    (fun _ => fracCoord K I) (fun _ => fracCoord_gen K I) (fun _ _ => rfl)
  exact ⟨r, hr, c, hc ()⟩
end NormField
namespace Affine
open BezoutCut NormField
variable {K σ τ : Type*} [Field K]
theorem hilb_eq_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    hilb I n = hilb (I.map e.toRingEquiv) n := by
  let J := I.map e.toRingEquiv
  let g := Ideal.quotientEquivAlg I J e rfl
  let W := slice I n
  have hm : W.map g.toLinearEquiv.toLinearMap = slice J n := by
    ext a
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p, (mem_restrictTotalDegree ..).mpr ((he p) ▸ (mem_restrictTotalDegree ..).mp hp),
        (Ideal.quotientEquivAlg_mk J e (I := I) rfl p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := e.surjective p
      exact ⟨Ideal.Quotient.mk I q, ⟨q, (mem_restrictTotalDegree ..).mpr
        ((he q) ▸ (mem_restrictTotalDegree ..).mp hp), rfl⟩,
        Ideal.quotientEquivAlg_mk J e (I := I) rfl q⟩
  exact (W.equivMapOfInjective g.toLinearEquiv.toLinearMap g.injective).finrank_eq.trans
    (congrArg (fun V : Submodule K _ => finrank K V) hm)
theorem dim_eq_of_equiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (I : Ideal (MvPolynomial σ K)) : dim K I = dim K (I.map e.toRingEquiv) := by
  have h := (Ideal.quotientEquivAlg I (I.map e.toRingEquiv) e rfl).lift_trdeg_eq
  simpa only [dim, Cardinal.toNat_lift] using congrArg Cardinal.toNat h
theorem hasDegree_iff_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) {q : ℕ} :
    HasDegree I q ↔ HasDegree (I.map e.toRingEquiv) q := by
  have hd := dim_eq_of_equiv e I
  have H := hilb_eq_of_filteredEquiv e he I
  constructor <;> intro h
  · exact ⟨by simpa only [Upper, ← hd, ← H] using h.upper,
      by simpa only [Lower, ← hd, ← H] using h.lower⟩
  · exact ⟨by simpa only [Upper, hd, H] using h.upper,
      by simpa only [Lower, hd, H] using h.lower⟩
theorem exists_hasDegree_of_prime [Infinite K] [Finite σ] (I : Ideal (MvPolynomial σ K))
    [I.IsPrime] : ∃ e, HasDegree I e := by
  classical
  let := Fintype.ofFinite σ
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let J := I.map e.toRingEquiv
  have : J.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  obtain ⟨r, _, c, hc⟩ := exists_projection J
  exact ⟨_, (hasDegree_iff_of_filteredEquiv e (totalDegree_renameEquiv E) I).mpr (hc.hasDegree J)⟩
theorem hasDegree_of_prime [Infinite K] [Finite σ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    HasDegree I (degree I) := hasDegree_degree (exists_hasDegree_of_prime I)
end Affine
end Erdos1083
end File_CommonDegree

section File_ReducedUnion
/-  # Finite reduced unions and the ordinary filtered Hilbert function -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace Erdos1083.Affine
open MvPolynomial Module BezoutCut
variable {k σ ι : Type*} [Field k] [Fintype σ] [Fintype ι]
local notation "Pols" => MvPolynomial σ k
theorem hilb_iInf_le_sum (J : ι → Ideal Pols) (D : ℕ) :
    hilb (⨅ i, J i) D ≤ ∑ i, hilb (J i) D := by
  classical
  let I := ⨅ i, J i
  let g i : (Pols ⧸ I) →ₐ[k] (Pols ⧸ J i) := Ideal.Quotient.factorₐ k (iInf_le J i)
  let l i := (g i).toLinearMap.comp (slice I D).subtype
  have hmem i (x : slice I D) : l i x ∈ slice (J i) D := by
    obtain ⟨p,hp,hpx⟩ := x.property
    refine ⟨p,hp,?_⟩
    change Ideal.Quotient.mk (J i) p = g i x.val
    rw [← hpx]; rfl
  let L : slice I D →ₗ[k] ((i : ι) → slice (J i) D) :=
    LinearMap.pi (fun i => (l i).codRestrict _ (hmem i))
  have hin : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply Ideal.quotientInfToPiQuotient_inj J
    funext i
    have hh := congrArg Subtype.val (congrFun h i)
    change g i x.val = g i y.val at hh
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective x.val
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective y.val
    rw [← ha,← hb] at hh ⊢
    exact hh
  have h := LinearMap.finrank_le_finrank_of_injective hin
  have hfrees (i : ι) : Module.Free k (slice (J i) D) := by infer_instance
  rw [Module.finrank_pi_fintype k (M := fun i => slice (J i) D)] at h
  exact h
theorem hilb_radical_le_sum_components (I : Ideal Pols) (D : ℕ) :
    hilb I.radical D ≤ ∑ Q ∈ components I, hilb Q D := by
  classical
  have he : (⨅ Q : components I, Q.val) = I.radical := by
    rw [← I.sInf_minimalPrimes]
    apply le_antisymm
    · exact le_sInf fun Q hQ => iInf_le _ (⟨Q,mem_components.mpr hQ⟩ : components I)
    · exact le_iInf fun Q => sInf_le (mem_components.mp Q.property)
  rw [← he, Finset.sum_subtype (components I) (fun _ => Iff.rfl)]
  exact hilb_iInf_le_sum (fun Q : components I => Q.val) D
end Erdos1083.Affine
end File_ReducedUnion

