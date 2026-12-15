import FormalConjecturesUtil

/-!
# Zero-Riemann-Roch Bombieri Plane Curve Lower Bound

This file proves an effective lower bound on the number of `𝔽_{p^2}`-rational affine points of an
absolutely irreducible plane curve `F(X, Y) = 0` over `𝔽_{p^2}` using an elementary
zero-Riemann-Roch variant of Bombieri's method (via the splitting field over `K̄(X)`, a valuation at
infinity, a linear system on polynomial spaces, and a Vandermonde matrix multiplicity bound).
-/

namespace Erdos571

namespace CurveBound

/- ### Section 1: Finite Field Frobenius and Rational Function Automorphisms -/

/-- If a finite field `K` has cardinality `p ^ 2` with `p` prime, then `K` has characteristic `p`. -/
lemma charP_of_card_sq {K : Type} [Field K] [Fintype K] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card K = p ^ 2) : CharP K p := by
  obtain ⟨r, hr⟩ := CharP.exists K
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0] at hr
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hr_prime : r.Prime := (CharP.char_is_prime_or_zero K r).resolve_right hr_ne
  have : Fact r.Prime := ⟨hr_prime⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card K r
  rw [hcard] at hn
  have hr_dvd : r ∣ p ^ 2 := by
    rw [hn]
    exact dvd_pow_self r n.pos.ne'
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow hr_dvd)
  rwa [← hr_eq]

/-- Over an algebraically closed field of prime characteristic `p`, the Frobenius map `x ↦ x ^ p`
is a ring automorphism. -/
noncomputable def frobPEquiv (Kbar : Type*) [Field Kbar] [IsAlgClosed Kbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] : Kbar ≃+* Kbar :=
  RingEquiv.ofBijective (frobenius Kbar p)
    ⟨(frobenius Kbar p).injective, fun y => by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      let f : Polynomial Kbar := Polynomial.X ^ p - Polynomial.C y
      have hdeg : f.degree ≠ 0 := by
        have hnat : f.natDegree = p := by
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
        rw [Polynomial.degree_eq_natDegree (by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hnat
          omega), hnat]
        exact_mod_cast hp_pos.ne'
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg
      refine ⟨x, ?_⟩
      change x ^ p = y
      have h0 : x ^ p - y = 0 := by
        simpa [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] using hx
      exact sub_eq_zero.mp h0⟩

@[simp]
lemma frobPEquiv_apply {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] (x : Kbar) :
    frobPEquiv Kbar p x = x ^ p := rfl

/-- The `p ^ 2`-Frobenius ring automorphism `x ↦ x ^ (p ^ 2)` on an algebraically closed field
of characteristic `p`. -/
noncomputable def frobQEquiv (Kbar : Type*) [Field Kbar] [IsAlgClosed Kbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] : Kbar ≃+* Kbar :=
  (frobPEquiv Kbar p).trans (frobPEquiv Kbar p)

@[simp]
lemma frobQEquiv_apply {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] (x : Kbar) :
    frobQEquiv Kbar p x = x ^ (p ^ 2) := by
  simp [frobQEquiv, ← pow_mul, sq]

/-- `frobQEquiv` fixes the image of `K` when `Fintype.card K = p ^ 2`. -/
lemma frobQEquiv_algebraMap {K Kbar : Type*} [Field K] [Fintype K] [Field Kbar] [Algebra K Kbar]
    [IsAlgClosed Kbar] {p : ℕ} [Fact p.Prime] [CharP Kbar p]
    (hcard : Fintype.card K = p ^ 2) (a : K) :
    frobQEquiv Kbar p (algebraMap K Kbar a) = algebraMap K Kbar a := by
  rw [frobQEquiv_apply, ← map_pow, ← hcard, FiniteField.pow_card]

/-- Elements of `Kbar` fixed by `y ↦ y ^ (p ^ 2)` lie in the image of `K` when `|K| = p ^ 2`. -/
lemma mem_range_algebraMap_of_pow_sq_eq {K Kbar : Type*} [Field K] [Fintype K] [Field Kbar]
    [Algebra K Kbar] {p : ℕ} (hp : p.Prime) (hcard : Fintype.card K = p ^ 2)
    {y : Kbar} (hy : y ^ (p ^ 2) = y) :
    ∃ a : K, algebraMap K Kbar a = y := by
  classical
  let g : Polynomial Kbar := Polynomial.X ^ (p ^ 2) - Polynomial.X
  have hp2 : 2 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hg_deg : g.natDegree = p ^ 2 := by
    have h1 : (Polynomial.X : Polynomial Kbar).natDegree <
        ((Polynomial.X : Polynomial Kbar) ^ (p ^ 2)).natDegree := by
      simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hg_deg
    omega
  let S : Finset Kbar := Finset.univ.image (algebraMap K Kbar)
  have hS_card : S.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ (algebraMap K Kbar).injective, Finset.card_univ, hcard]
  have hS_sub : S ⊆ g.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    simp only [g, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, ← hcard, FiniteField.pow_card, sub_self]
  have hroots_card : g.roots.toFinset.card ≤ p ^ 2 := by
    calc g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le g.roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ = p ^ 2 := hg_deg
  have hEq : S = g.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hy_mem : y ∈ S := by
    rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
    simp [g, Polynomial.IsRoot, hy]
  rcases Finset.mem_image.mp hy_mem with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Lift a ring automorphism `e : Kbar ≃+* Kbar` to `RatFunc Kbar ≃+* RatFunc Kbar` fixing `X`. -/
noncomputable def mapRatFuncEquiv {Kbar : Type*} [Field Kbar] (e : Kbar ≃+* Kbar) :
    RatFunc Kbar ≃+* RatFunc Kbar :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (Polynomial Kbar))
    (T := nonZeroDivisors (Polynomial Kbar)) (RatFunc Kbar) (RatFunc Kbar)
    (Polynomial.mapEquiv e) (by
      ext f
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (map_ne_zero_iff (Polynomial.mapEquiv e) (Polynomial.mapEquiv e).injective).mpr hg
      · intro hf
        refine ⟨(Polynomial.mapEquiv e).symm f, ?_, (Polynomial.mapEquiv e).apply_symm_apply f⟩
        exact (map_ne_zero_iff (Polynomial.mapEquiv e).symm
          (Polynomial.mapEquiv e).symm.injective).mpr hf)

lemma mapRatFuncEquiv_algebraMap {Kbar : Type*} [Field Kbar] (e : Kbar ≃+* Kbar)
    (g : Polynomial Kbar) :
    mapRatFuncEquiv e (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) =
      algebraMap (Polynomial Kbar) (RatFunc Kbar) (g.map e.toRingHom) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors (Polynomial Kbar))
    (T := nonZeroDivisors (Polynomial Kbar))
    (S := RatFunc Kbar) (Q := RatFunc Kbar) (j := Polynomial.mapEquiv e) _ g

@[simp]
lemma mapRatFuncEquiv_X {Kbar : Type*} [Field Kbar] (e : Kbar ≃+* Kbar) :
    mapRatFuncEquiv e (RatFunc.X : RatFunc Kbar) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, mapRatFuncEquiv_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

@[simp]
lemma mapRatFuncEquiv_C {Kbar : Type*} [Field Kbar] (e : Kbar ≃+* Kbar) (c : Kbar) :
    mapRatFuncEquiv e (RatFunc.C c) = RatFunc.C (e c) := by
  rw [← RatFunc.algebraMap_C, mapRatFuncEquiv_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]
  rfl

/-- Evaluation of `Polynomial Kbar` at `RatFunc.X⁻¹` inside `RatFunc Kbar` is injective. -/
lemma aeval_inv_X_injective (Kbar : Type*) [Field Kbar] :
    Function.Injective (Polynomial.aeval (R := Kbar) (RatFunc.X⁻¹ : RatFunc Kbar)) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg0
  set n := g.natDegree
  have hXne : (RatFunc.X : RatFunc Kbar) ≠ 0 := RatFunc.X_ne_zero
  have hsum : (RatFunc.X : RatFunc Kbar) ^ n *
      Polynomial.aeval (R := Kbar) (RatFunc.X⁻¹ : RatFunc Kbar) g =
      algebraMap (Polynomial Kbar) (RatFunc Kbar)
        (∑ i ∈ Finset.range (n + 1), Polynomial.C (g.coeff i) * Polynomial.X ^ (n - i)) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self n), Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Algebra.smul_def,
      mul_left_comm, inv_pow, ← pow_sub₀ _ hXne hin]
    rfl
  rw [hg, mul_zero] at hsum
  have hpoly0 : (∑ i ∈ Finset.range (n + 1), Polynomial.C (g.coeff i) * Polynomial.X ^ (n - i)) = 0 :=
    (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar)) (hsum.symm.trans (map_zero _).symm)
  have hcoeff0 := congrArg (fun p : Polynomial Kbar => p.coeff 0) hpoly0
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff0
  rw [Finset.sum_eq_single n] at hcoeff0
  · simp only [Nat.sub_self, ↓reduceIte, mul_one] at hcoeff0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hg0) hcoeff0
  · intro i hi hne
    have hin : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hpos : (0 : ℕ) ≠ n - i := by omega
    simp [hpos]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- The `Kbar`-algebra involution on `RatFunc Kbar` sending `X ↦ X⁻¹`. -/
noncomputable def invXAlgHom (Kbar : Type*) [Field Kbar] :
    RatFunc Kbar →ₐ[Kbar] RatFunc Kbar :=
  IsFractionRing.liftAlgHom (g := Polynomial.aeval (R := Kbar) (RatFunc.X⁻¹ : RatFunc Kbar))
    (aeval_inv_X_injective Kbar)

lemma invXAlgHom_algebraMap (Kbar : Type*) [Field Kbar] (g : Polynomial Kbar) :
    invXAlgHom Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) =
      Polynomial.aeval (R := Kbar) (RatFunc.X⁻¹ : RatFunc Kbar) g := by
  change IsLocalization.liftAlgHom _ (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

@[simp]
lemma invXAlgHom_X (Kbar : Type*) [Field Kbar] :
    invXAlgHom Kbar (RatFunc.X : RatFunc Kbar) = (RatFunc.X : RatFunc Kbar)⁻¹ := by
  rw [← RatFunc.algebraMap_X, invXAlgHom_algebraMap, Polynomial.aeval_X, RatFunc.algebraMap_X]

lemma invXAlgHom_comp_self (Kbar : Type*) [Field Kbar] :
    (invXAlgHom Kbar).comp (invXAlgHom Kbar) = AlgHom.id Kbar (RatFunc Kbar) := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := Polynomial Kbar)
  intro g
  change invXAlgHom Kbar (invXAlgHom Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
    algebraMap (Polynomial Kbar) (RatFunc Kbar) g
  rw [invXAlgHom_algebraMap, ← Polynomial.aeval_algHom_apply, map_inv₀, invXAlgHom_X, inv_inv]
  simp

/-- The `Kbar`-algebra automorphism `X ↦ X⁻¹` of `RatFunc Kbar`. -/
noncomputable def invXEquiv (Kbar : Type*) [Field Kbar] :
    RatFunc Kbar ≃ₐ[Kbar] RatFunc Kbar :=
  AlgEquiv.ofAlgHom (invXAlgHom Kbar) (invXAlgHom Kbar)
    (invXAlgHom_comp_self Kbar) (invXAlgHom_comp_self Kbar)

lemma invXEquiv_algebraMap (Kbar : Type*) [Field Kbar] (g : Polynomial Kbar) :
    invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) =
      Polynomial.aeval (R := Kbar) (RatFunc.X⁻¹ : RatFunc Kbar) g :=
  invXAlgHom_algebraMap Kbar g

@[simp]
lemma invXEquiv_X (Kbar : Type*) [Field Kbar] :
    invXEquiv Kbar (RatFunc.X : RatFunc Kbar) = (RatFunc.X : RatFunc Kbar)⁻¹ :=
  invXAlgHom_X Kbar

/-- Any polynomial `g : Polynomial Kbar` of degree `n` satisfies
`g(X) = X ^ n * invXEquiv (g_rev)` where `g_rev` has constant term `g.leadingCoeff`. -/
lemma poly_eq_X_pow_mul_invXEquiv_rev {Kbar : Type*} [Field Kbar] (g : Polynomial Kbar) :
    let n := g.natDegree
    let g_rev : Polynomial Kbar :=
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (g.coeff i) * Polynomial.X ^ (n - i)
    algebraMap (Polynomial Kbar) (RatFunc Kbar) g =
      (RatFunc.X : RatFunc Kbar) ^ n *
        invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g_rev) ∧
    g_rev.coeff 0 = g.leadingCoeff := by
  intro n g_rev
  have hXne : (RatFunc.X : RatFunc Kbar) ≠ 0 := RatFunc.X_ne_zero
  constructor
  · rw [invXEquiv_algebraMap]
    conv_lhs => rw [Polynomial.as_sum_range' g (n + 1) (Nat.lt_succ_self n)]
    rw [map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    change RatFunc.C (g.coeff i) * RatFunc.X ^ i =
      RatFunc.X ^ n * (RatFunc.C (g.coeff i) * (RatFunc.X⁻¹) ^ (n - i))
    rw [mul_left_comm, inv_pow, ← pow_sub₀ _ hXne (Nat.sub_le n i),
      Nat.sub_sub_self hin]
  · simp only [g_rev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single n]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one]
      rfl
    · intro i hi hne
      have hin : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hpos : (0 : ℕ) ≠ n - i := by omega
      simp [hpos]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/- ### Section 2: Matrix Multiplicity Lemma -/

/-- Multiplication matrix of `A` modulo a monic polynomial `P` of degree `m`,
with respect to the power basis `1, Z, ..., Z^(m-1)`. -/
noncomputable def mulMatrix {Kbar : Type*} [Field Kbar]
    (P : Polynomial (Polynomial Kbar)) (m : ℕ) (A : Polynomial (Polynomial Kbar)) :
    Matrix (Fin m) (Fin m) (Polynomial Kbar) :=
  Matrix.of fun i j => ((A * Polynomial.X ^ (j : ℕ)) %ₘ P).coeff (i : ℕ)

/-- Reconstruction of the remainder `(A * Z ^ j) %ₘ P` from column `j` of `mulMatrix P m A`. -/
lemma modByMonic_eq_sum_mulMatrix {Kbar : Type*} [Field Kbar]
    {P : Polynomial (Polynomial Kbar)} (hP : P.Monic) {m : ℕ} (hm : P.natDegree = m)
    (A : Polynomial (Polynomial Kbar)) (j : Fin m) :
    (A * Polynomial.X ^ (j : ℕ)) %ₘ P =
      ∑ i : Fin m, Polynomial.C (mulMatrix P m A i j) * Polynomial.X ^ (i : ℕ) := by
  set r := (A * Polynomial.X ^ (j : ℕ)) %ₘ P
  have hr_deg : r.degree < (m : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt (A * Polynomial.X ^ (j : ℕ)) hP
    rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hm] at hlt
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp [mulMatrix, r]
    · intro i _ hne
      have hne' : k ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin m)) h
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hr_deg (by exact_mod_cast le_of_not_gt hk))
    · intro i _
      have hne : k ≠ (i : ℕ) := by omega
      simp [hne]

/-- The determinant of `mulMatrix P pb.dim A` maps to `Algebra.norm (RatFunc Kbar) (A(X, pb.gen))`. -/
lemma algebraMap_mulMatrix_det_eq_norm {Kbar Lbar : Type*} [Field Kbar] [Field Lbar]
    [Algebra (RatFunc Kbar) Lbar]
    {P : Polynomial (Polynomial Kbar)} (hP : P.Monic)
    (pb : PowerBasis (RatFunc Kbar) Lbar) (hm : P.natDegree = pb.dim)
    (hPz : Polynomial.aeval pb.gen (P.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0)
    (A : Polynomial (Polynomial Kbar)) :
    algebraMap (Polynomial Kbar) (RatFunc Kbar) (mulMatrix P pb.dim A).det =
      Algebra.norm (RatFunc Kbar)
        (Polynomial.aeval pb.gen (A.map (algebraMap (Polynomial Kbar) (RatFunc Kbar)))) := by
  set φ := algebraMap (Polynomial Kbar) (RatFunc Kbar)
  set ψ : Lbar := Polynomial.aeval pb.gen (A.map φ)
  rw [Algebra.norm_apply]
  rw [← LinearMap.det_toMatrix pb.basis (Algebra.lmul (RatFunc Kbar) Lbar ψ)]
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hdiv := Polynomial.modByMonic_add_div (A * Polynomial.X ^ (j : ℕ)) P
  have hrem := modByMonic_eq_sum_mulMatrix hP hm A j
  have hrel : ψ * pb.basis j =
      ∑ k : Fin pb.dim, (φ (mulMatrix P pb.dim A k j)) • pb.basis k := by
    have hmap := congrArg (fun p : Polynomial (Polynomial Kbar) =>
      Polynomial.aeval pb.gen (p.map φ)) hdiv.symm
    simp only [Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_add, map_pow,
      Polynomial.aeval_X, hPz, zero_mul, add_zero] at hmap
    rw [hrem] at hmap
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X] at hmap
    simpa [ψ, pb.basis_eq_pow, Algebra.smul_def] using hmap
  rw [LinearMap.toMatrix_apply]
  change φ (mulMatrix P pb.dim A i j) = pb.basis.repr (ψ * pb.basis j) i
  rw [hrel, map_sum]
  simp only [map_smul, pb.basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Vandermonde divisibility: if `P(x₀, Z)` has `m` distinct roots `z 0, ..., z (m-1)` in `Kbar`
and `A(x₀, Z)` vanishes on `k` of them, then `(X - C x₀) ^ k ∣ (mulMatrix P m A).det`. -/
lemma X_sub_C_pow_dvd_mulMatrix_det {Kbar : Type*} [Field Kbar] [DecidableEq Kbar]
    {P : Polynomial (Polynomial Kbar)} (hP : P.Monic) {m : ℕ} (hm : P.natDegree = m)
    (A : Polynomial (Polynomial Kbar)) (x₀ : Kbar)
    (z : Fin m → Kbar) (hz_inj : Function.Injective z)
    (hz_root : ∀ r : Fin m, (P.map (Polynomial.evalRingHom x₀)).eval (z r) = 0) :
    (Polynomial.X - Polynomial.C x₀) ^
      (Finset.univ.filter (fun r : Fin m =>
        (A.map (Polynomial.evalRingHom x₀)).eval (z r) = 0)).card ∣
      (mulMatrix P m A).det := by
  let Z0 : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m => (A.map (Polynomial.evalRingHom x₀)).eval (z r) = 0)
  let V : Matrix (Fin m) (Fin m) (Polynomial Kbar) :=
    Matrix.vandermonde (fun r => Polynomial.C (z r))
  let W : Matrix (Fin m) (Fin m) (Polynomial Kbar) := V * mulMatrix P m A
  have hW_eval : ∀ r j : Fin m,
      (W r j).eval x₀ = (A.map (Polynomial.evalRingHom x₀)).eval (z r) * (z r) ^ (j : ℕ) := by
    intro r j
    simp only [W, Matrix.mul_apply, V, Matrix.vandermonde_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    have hrem := modByMonic_eq_sum_mulMatrix hP hm A j
    have hdiv := Polynomial.modByMonic_add_div (A * Polynomial.X ^ (j : ℕ)) P
    have hev := congrArg (fun p : Polynomial (Polynomial Kbar) =>
      (p.map (Polynomial.evalRingHom x₀)).eval (z r)) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hz_root r, zero_mul,
      add_zero] at hev
    rw [hrem] at hev
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
    rw [← hev]
    apply Finset.sum_congr rfl
    intro i _
    change z r ^ (i : ℕ) * (mulMatrix P m A i j).eval x₀ =
      (mulMatrix P m A i j).eval x₀ * z r ^ (i : ℕ)
    ring
  have hW_dvd : ∀ r ∈ Z0, ∀ j : Fin m, (Polynomial.X - Polynomial.C x₀) ∣ W r j := by
    intro r hr j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, hW_eval r j]
    have hAr : (A.map (Polynomial.evalRingHom x₀)).eval (z r) = 0 := (Finset.mem_filter.mp hr).2
    rw [hAr, zero_mul]
  let D_mat : Matrix (Fin m) (Fin m) (Polynomial Kbar) :=
    Matrix.diagonal (fun r : Fin m => if r ∈ Z0 then Polynomial.X - Polynomial.C x₀ else 1)
  let W' : Matrix (Fin m) (Fin m) (Polynomial Kbar) :=
    Matrix.of fun r j =>
      if hr : r ∈ Z0 then Classical.choose (hW_dvd r hr j) else W r j
  have hW_eq : W = D_mat * W' := by
    refine Matrix.ext fun r j => ?_
    simp only [D_mat, Matrix.diagonal_mul, W', Matrix.of_apply]
    split_ifs with hr
    · exact Classical.choose_spec (hW_dvd r hr j)
    · rw [one_mul]
  have hdet_eq : V.det * (mulMatrix P m A).det = D_mat.det * W'.det := by
    rw [← Matrix.det_mul, show V * mulMatrix P m A = W from rfl, hW_eq, Matrix.det_mul]
  have hD_det : D_mat.det = (Polynomial.X - Polynomial.C x₀) ^ Z0.card := by
    rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    exact congrArg Finset.card (by ext r; simp)
  have hV_det : V.det = Polynomial.C (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j - z i)) := by
    rw [Matrix.det_vandermonde, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_sub]
  set c : Kbar := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j - z i)
  have hc_ne : c ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hz_inj h))
  refine ⟨Polynomial.C c⁻¹ * W'.det, ?_⟩
  calc (mulMatrix P m A).det
      = Polynomial.C c⁻¹ * (Polynomial.C c * (mulMatrix P m A).det) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    _ = Polynomial.C c⁻¹ * (V.det * (mulMatrix P m A).det) := by rw [hV_det]
    _ = Polynomial.C c⁻¹ * ((Polynomial.X - Polynomial.C x₀) ^ Z0.card * W'.det) := by
        rw [hdet_eq, hD_det]
    _ = (Polynomial.X - Polynomial.C x₀) ^ Z0.card * (Polynomial.C c⁻¹ * W'.det) := by ring

/-- Point counting upper bound from the determinant of `mulMatrix P m A`. -/
lemma card_le_natDegree_mulMatrix_det {Kbar : Type*} [Field Kbar] [DecidableEq Kbar]
    {P : Polynomial (Polynomial Kbar)} (hP : P.Monic) {m : ℕ} (hm : P.natDegree = m)
    (A : Polynomial (Polynomial Kbar)) (hdet_ne : (mulMatrix P m A).det ≠ 0)
    (S : Finset (Kbar × Kbar))
    (hSP : ∀ p ∈ S, (P.map (Polynomial.evalRingHom p.1)).eval p.2 = 0)
    (hSA : ∀ p ∈ S, (A.map (Polynomial.evalRingHom p.1)).eval p.2 = 0)
    (hsep : ∀ x₀ ∈ S.image Prod.fst,
      ∃ z : Fin m → Kbar, Function.Injective z ∧
        ∀ r : Fin m, (P.map (Polynomial.evalRingHom x₀)).eval (z r) = 0) :
    S.card ≤ (mulMatrix P m A).det.natDegree := by
  let X0 : Finset Kbar := S.image Prod.fst
  let k : Kbar → ℕ := fun x₀ => (S.filter (fun p => p.1 = x₀)).card
  have hS_card : S.card = ∑ x₀ ∈ X0, k x₀ := by
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := X0)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  have hdvd_each : ∀ x₀ ∈ X0, (Polynomial.X - Polynomial.C x₀) ^ k x₀ ∣ (mulMatrix P m A).det := by
    intro x₀ hx₀
    obtain ⟨z, hz_inj, hz_root⟩ := hsep x₀ hx₀
    have hP_x₀_monic : (P.map (Polynomial.evalRingHom x₀)).Monic :=
      hP.map (Polynomial.evalRingHom x₀)
    have hP_x₀_ne : P.map (Polynomial.evalRingHom x₀) ≠ 0 := hP_x₀_monic.ne_zero
    have hP_x₀_deg : (P.map (Polynomial.evalRingHom x₀)).natDegree = m := by
      rw [hP.natDegree_map (Polynomial.evalRingHom x₀), hm]
    let Z0 : Finset (Fin m) :=
      Finset.univ.filter (fun r : Fin m => (A.map (Polynomial.evalRingHom x₀)).eval (z r) = 0)
    have hImg_eq : Finset.univ.image z = (P.map (Polynomial.evalRingHom x₀)).roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_x₀_ne]
        exact hz_root r
      · calc (P.map (Polynomial.evalRingHom x₀)).roots.toFinset.card
            ≤ (P.map (Polynomial.evalRingHom x₀)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (P.map (Polynomial.evalRingHom x₀)).natDegree := Polynomial.card_roots' _
          _ = m := hP_x₀_deg
          _ = (Finset.univ.image z).card := by
              rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
    have hk_le : k x₀ ≤ Z0.card := by
      have hsub : (S.filter (fun p => p.1 = x₀)).image Prod.snd ⊆ Z0.image z := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp1 : p.1 = x₀ := (Finset.mem_filter.mp hp).2
        have hw_root : p.2 ∈ (P.map (Polynomial.evalRingHom x₀)).roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_x₀_ne]
          simpa [hp1] using hSP p hpS
        rw [← hImg_eq] at hw_root
        rcases Finset.mem_image.mp hw_root with ⟨r, _, hr⟩
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, hr⟩
        rw [hr]
        simpa [hp1] using hSA p hpS
      have hinj_snd : Set.InjOn Prod.snd (S.filter (fun p => p.1 = x₀) : Set (Kbar × Kbar)) := by
        intro p hp q hq hpq
        have hp1 : p.1 = x₀ := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 = x₀ := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp1.trans hq1.symm) hpq
      calc k x₀ = ((S.filter (fun p => p.1 = x₀)).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj_snd).symm
        _ ≤ (Z0.image z).card := Finset.card_le_card hsub
        _ = Z0.card := Finset.card_image_of_injective _ hz_inj
    exact dvd_trans (pow_dvd_pow _ hk_le) (X_sub_C_pow_dvd_mulMatrix_det hP hm A x₀ z hz_inj hz_root)
  have hprod_dvd : (∏ x₀ ∈ X0, (Polynomial.X - Polynomial.C x₀) ^ k x₀) ∣
      (mulMatrix P m A).det := by
    apply Finset.prod_dvd_of_coprime
    · intro x₀ _ x₁ _ hne
      have hcop : IsCoprime (Polynomial.X - Polynomial.C x₀) (Polynomial.X - Polynomial.C x₁) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact (hcop.pow_left).pow_right
    · exact hdvd_each
  have hdeg_prod : (∏ x₀ ∈ X0, (Polynomial.X - Polynomial.C x₀) ^ k x₀).natDegree =
      ∑ x₀ ∈ X0, k x₀ := by
    rw [Polynomial.natDegree_prod _ _ (fun x₀ _ =>
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x₀))]
    apply Finset.sum_congr rfl
    intro x₀ _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hS_card, ← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hdet_ne

/- ### Section 3: Additive Valuation Helpers and Valuation Echelon Lemma -/

/-- Additive integer order of a `WithZero (Multiplicative ℤ)`-valued valuation,
with sign convention `v x = WithZero.exp (-valOrd v x)` for `x ≠ 0`. -/
noncomputable def valOrd {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (x : L) : ℤ :=
  @dite _ (x = 0) (Classical.propDecidable _)
    (fun _ => 0)
    (fun hx => -Multiplicative.toAdd (WithZero.unzero (v.ne_zero_iff.mpr hx)))

lemma valuation_eq_exp_neg_valOrd {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) :
    v x = WithZero.exp (-valOrd v x) := by
  simp only [valOrd, dif_neg hx, neg_neg]
  change v x = WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd
    (WithZero.unzero (v.ne_zero_iff.mpr hx))))
  rw [ofAdd_toAdd, WithZero.coe_unzero]

lemma valOrd_eq_iff {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) (k : ℤ) :
    valOrd v x = k ↔ v x = WithZero.exp (-k) := by
  rw [valuation_eq_exp_neg_valOrd v hx]
  constructor
  · rintro rfl; rfl
  · intro h
    have h' := WithZero.exp_injective h
    omega

lemma valOrd_le_iff {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valOrd v x ≤ valOrd v y ↔ v y ≤ v x := by
  rw [valuation_eq_exp_neg_valOrd v hx, valuation_eq_exp_neg_valOrd v hy,
    WithZero.exp_le_exp]
  omega

lemma valOrd_lt_iff {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valOrd v x < valOrd v y ↔ v y < v x := by
  rw [valuation_eq_exp_neg_valOrd v hx, valuation_eq_exp_neg_valOrd v hy,
    WithZero.exp_lt_exp]
  omega

lemma valOrd_nonneg_iff {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) :
    0 ≤ valOrd v x ↔ v x ≤ 1 := by
  rw [valuation_eq_exp_neg_valOrd v hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

lemma valOrd_one {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) :
    valOrd v 1 = 0 := by
  rw [valOrd_eq_iff v one_ne_zero]
  simp

lemma valOrd_mul {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valOrd v (x * y) = valOrd v x + valOrd v y := by
  rw [valOrd_eq_iff v (mul_ne_zero hx hy), map_mul, valuation_eq_exp_neg_valOrd v hx,
    valuation_eq_exp_neg_valOrd v hy, ← WithZero.exp_add]
  congr 1
  omega

lemma valOrd_pow {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) (n : ℕ) :
    valOrd v (x ^ n) = (n : ℤ) * valOrd v x := by
  induction n with
  | zero => simp [valOrd_one]
  | succ n ih =>
    rw [pow_succ, valOrd_mul v (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

lemma valOrd_inv {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) :
    valOrd v x⁻¹ = -valOrd v x := by
  have h := valOrd_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valOrd_one] at h
  omega

lemma valOrd_neg {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (x : L) :
    valOrd v (-x) = valOrd v x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [valOrd_eq_iff v (neg_ne_zero.mpr hx), Valuation.map_neg, ← valuation_eq_exp_neg_valOrd v hx]

lemma valOrd_prod {L ι : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    valOrd v (∏ i ∈ s, f i) = ∑ i ∈ s, valOrd v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valOrd_one]
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, valOrd_mul v ha0 hprod0, ih hs0]

lemma le_valOrd_add {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) {x y : L} {B : ℤ}
    (hx : x ≠ 0 → B ≤ valOrd v x) (hy : y ≠ 0 → B ≤ valOrd v y) (hxy : x + y ≠ 0) :
    B ≤ valOrd v (x + y) := by
  have hle : v (x + y) ≤ WithZero.exp (-B) := by
    refine le_trans (v.map_add x y) (max_le ?_ ?_)
    · by_cases h : x = 0
      · simp [h]
      · rw [valuation_eq_exp_neg_valOrd v h, WithZero.exp_le_exp]
        have := hx h
        omega
    · by_cases h : y = 0
      · simp [h]
      · rw [valuation_eq_exp_neg_valOrd v h, WithZero.exp_le_exp]
        have := hy h
        omega
  rw [valuation_eq_exp_neg_valOrd v hxy, WithZero.exp_le_exp] at hle
  omega

lemma le_valOrd_sum {L ι : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → L) {B : ℤ}
    (hf : ∀ i ∈ s, f i ≠ 0 → B ≤ valOrd v (f i)) (hsum : ∑ i ∈ s, f i ≠ 0) :
    B ≤ valOrd v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    refine le_valOrd_add v (hf a (Finset.mem_insert_self a s)) ?_ hsum
    intro hs_ne
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hs_ne

/-- If a finite sum has at least one nonzero term and all nonzero terms have pairwise distinct
valuations, then the sum is nonzero. -/
lemma sum_ne_zero_of_injOn_valOrd {L ι : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → L)
    (hne : ∃ i ∈ s, f i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → valOrd v (f i) = valOrd v (f j) → i = j) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  let t : Finset ι := s.filter (fun i => f i ≠ 0)
  have ht_nonempty : t.Nonempty := by
    rcases hne with ⟨i, hi, hfi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  have hsum_eq : ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · exact not_not.mp h
  rw [hsum_eq]
  obtain ⟨i₀, hi₀t, hi₀_max⟩ := Finset.exists_max_image t (fun i => v (f i)) ht_nonempty
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀t).1
  have hfi₀ : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀t).2
  have hlt_rest : ∀ i ∈ t.erase i₀, v (f i) < v (f i₀) := by
    intro i hi
    have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hit : i ∈ t := (Finset.mem_erase.mp hi).2
    have his : i ∈ s := (Finset.mem_filter.mp hit).1
    have hfi : f i ≠ 0 := (Finset.mem_filter.mp hit).2
    refine lt_of_le_of_ne (hi₀_max i hit) ?_
    intro heq
    have hord : valOrd v (f i) = valOrd v (f i₀) := by
      rw [valOrd_eq_iff v hfi, heq, ← valuation_eq_exp_neg_valOrd v hfi₀]
    exact hne_i (hinj i his i₀ hi₀s hfi hfi₀ hord)
  have hv_rest : v (∑ i ∈ t.erase i₀, f i) < v (f i₀) := by
    have hpos : (0 : WithZero (Multiplicative ℤ)) < v (f i₀) :=
      zero_lt_iff.mpr (v.ne_zero_iff.mpr hfi₀)
    have hstep : ∀ (u : Finset ι), (∀ i ∈ u, v (f i) < v (f i₀)) →
        v (∑ i ∈ u, f i) < v (f i₀) := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => simpa using hpos
      | insert a u ha ih =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (v.map_add _ _)
          (max_lt (hu a (Finset.mem_insert_self a u))
            (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))))
    exact hstep (t.erase i₀) hlt_rest
  intro hzero
  rw [← Finset.add_sum_erase t f hi₀t] at hzero
  have heq : f i₀ = -(∑ i ∈ t.erase i₀, f i) := eq_neg_of_add_eq_zero_left hzero
  have hv_eq : v (f i₀) = v (∑ i ∈ t.erase i₀, f i) := by
    rw [heq, Valuation.map_neg]
  exact ne_of_lt hv_rest hv_eq.symm

/-- Valuation Echelon Lemma: any `k`-dimensional `Kbar`-subspace of `L` contains `k` nonzero
elements with pairwise distinct valuations, assuming constants have valuation `1` and residue
reduction works over `Kbar`. -/
lemma exists_distinct_valOrd_of_subspace {Kbar L : Type*} [Field Kbar] [Field L] [Algebra Kbar L]
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (hv_const : ∀ c : Kbar, c ≠ 0 → v (algebraMap Kbar L c) = 1)
    (hv_res : ∀ x y : L, x ≠ 0 → y ≠ 0 → v x = v y →
      ∃ c : Kbar, v (x - algebraMap Kbar L c * y) < v x) :
    ∀ (k : ℕ) (V : Submodule Kbar L) [FiniteDimensional Kbar V],
      Module.finrank Kbar V = k →
      ∃ s : Fin k → L, (∀ t : Fin k, s t ∈ V ∧ s t ≠ 0) ∧
        Function.Injective (fun t : Fin k => valOrd v (s t)) := by
  intro k
  induction k with
  | zero =>
    intro V _ _
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ k ih =>
    intro V _ hdim
    classical
    let b : Module.Basis (Fin (k + 1)) Kbar V :=
      Module.finBasisOfFinrankEq Kbar V hdim
    have hV_nonempty : ∃ x : L, x ∈ V ∧ x ≠ 0 := by
      refine ⟨(b 0 : L), (b 0).2, ?_⟩
      intro h0
      exact b.ne_zero 0 (Subtype.ext h0)
    -- Every nonzero element of `V` has `v x ≤ M` where `M = sup_i v (b i)`.
    let M : WithZero (Multiplicative ℤ) := Finset.univ.sup (fun i : Fin (k + 1) => v (b i : L))
    have hM_le : ∀ x ∈ V, v x ≤ M := by
      intro x hx
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      have hx_eq : x = ∑ i : Fin (k + 1), (b.repr ⟨x, hx⟩ i) • (b i : L) :=
        hrepr.symm.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
      rw [hx_eq]
      have hstep : ∀ (u : Finset (Fin (k + 1))),
          v (∑ i ∈ u, (b.repr ⟨x, hx⟩ i) • (b i : L)) ≤ M := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ihu =>
          rw [Finset.sum_insert ha]
          refine le_trans (v.map_add _ _) (max_le ?_ ihu)
          rw [Algebra.smul_def, map_mul]
          by_cases hc : b.repr ⟨x, hx⟩ a = 0
          · simp [hc]
          · rw [hv_const _ hc, one_mul]
            exact Finset.le_sup (f := fun i : Fin (k + 1) => v (b i : L)) (Finset.mem_univ a)
      exact hstep Finset.univ
    have hM_ne : M ≠ 0 := by
      intro h0
      rcases hV_nonempty with ⟨x, hxV, hx0⟩
      have hle := hM_le x hxV
      rw [h0] at hle
      exact v.ne_zero_iff.mpr hx0 (le_antisymm hle zero_le)
    let B : ℤ := -Multiplicative.toAdd (WithZero.unzero hM_ne)
    have hB_le : ∀ x ∈ V, x ≠ 0 → B ≤ valOrd v x := by
      intro x hxV hx0
      have hle := hM_le x hxV
      have hM_eq : M = WithZero.exp (-B) := by
        simp only [B, neg_neg]
        change M = WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd (WithZero.unzero hM_ne)))
        rw [ofAdd_toAdd, WithZero.coe_unzero]
      rw [valuation_eq_exp_neg_valOrd v hx0, hM_eq, WithZero.exp_le_exp] at hle
      omega
    -- Minimum of `valOrd v` on `V \ {0}` exists by `Int.exists_least_of_bdd`.
    let Pord : ℤ → Prop := fun m => ∃ x ∈ V, x ≠ 0 ∧ valOrd v x = m
    have hP_bdd : ∃ b₀ : ℤ, ∀ m, Pord m → b₀ ≤ m := by
      refine ⟨B, ?_⟩
      rintro m ⟨x, hxV, hx0, rfl⟩
      exact hB_le x hxV hx0
    have hP_ne : ∃ m : ℤ, Pord m := by
      rcases hV_nonempty with ⟨x, hxV, hx0⟩
      exact ⟨valOrd v x, x, hxV, hx0, rfl⟩
    obtain ⟨m₀, ⟨v₀, hv₀V, hv₀_ne, hm₀⟩, hm₀_min⟩ := Int.exists_least_of_bdd hP_bdd hP_ne
    have hv₀_max : ∀ x ∈ V, v x ≤ v v₀ := by
      intro x hxV
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [← valOrd_le_iff v hv₀_ne hx0, hm₀]
        exact hm₀_min (valOrd v x) ⟨x, hxV, hx0, rfl⟩
    -- Define the codimension-1 subspace `V' = {x ∈ V | v x < v v₀}`.
    let V' : Submodule Kbar L :=
      { carrier := {x : L | x ∈ V ∧ v x < v v₀}
        zero_mem' := ⟨V.zero_mem, by simpa using zero_lt_iff.mpr (v.ne_zero_iff.mpr hv₀_ne)⟩
        add_mem' := by
          rintro x y ⟨hxV, hxv⟩ ⟨hyV, hyv⟩
          exact ⟨V.add_mem hxV hyV, lt_of_le_of_lt (v.map_add x y) (max_lt hxv hyv)⟩
        smul_mem' := by
          rintro c x ⟨hxV, hxv⟩
          refine ⟨V.smul_mem c hxV, ?_⟩
          by_cases hc : c = 0
          · simpa [hc] using zero_lt_iff.mpr (v.ne_zero_iff.mpr hv₀_ne)
          · rw [Algebra.smul_def, map_mul, hv_const c hc, one_mul]
            exact hxv }
    have hV'_le : V' ≤ V := fun x hx => hx.1
    have : FiniteDimensional Kbar V' :=
      Submodule.finiteDimensional_of_le hV'_le
    have hV'_lt : V' < V := by
      refine lt_of_le_of_ne hV'_le ?_
      intro heq
      have : v₀ ∈ V' := heq.symm ▸ hv₀V
      exact lt_irrefl (v v₀) this.2
    have hV'_sup : V' ⊔ (Kbar ∙ v₀) = V := by
      apply le_antisymm
      · exact sup_le hV'_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀V))
      · intro x hxV
        by_cases hlt : v x < v v₀
        · exact Submodule.mem_sup_left ⟨hxV, hlt⟩
        · have hveq : v x = v v₀ := le_antisymm (hv₀_max x hxV) (not_lt.mp hlt)
          have hx0 : x ≠ 0 := by
            intro h0
            rw [h0, map_zero] at hveq
            exact v.ne_zero_iff.mpr hv₀_ne hveq.symm
          obtain ⟨c, hc⟩ := hv_res x v₀ hx0 hv₀_ne hveq
          have hsub_mem : x - c • v₀ ∈ V' := by
            refine ⟨V.sub_mem hxV (V.smul_mem c hv₀V), ?_⟩
            rw [Algebra.smul_def]
            exact lt_of_lt_of_eq hc hveq
          have hdecomp : x = (x - c • v₀) + c • v₀ := by abel
          rw [hdecomp]
          exact Submodule.add_mem_sup hsub_mem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₀))
    have hdim_V' : Module.finrank Kbar V' = k := by
      have hlt_dim : Module.finrank Kbar V' < k + 1 := by
        rw [← hdim]
        exact Submodule.finrank_lt_finrank_of_lt hV'_lt
      have hge_dim : k + 1 ≤ Module.finrank Kbar V' + 1 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq V' (Kbar ∙ v₀)
        have hspan : Module.finrank Kbar (Kbar ∙ v₀) = 1 := finrank_span_singleton hv₀_ne
        rw [hV'_sup, hdim, hspan] at hsum
        omega
      omega
    obtain ⟨s', hs'_mem, hs'_inj⟩ := ih V' hdim_V'
    refine ⟨Fin.cons v₀ s', ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ ?_ t
      · exact ⟨hv₀V, hv₀_ne⟩
      · intro j
        exact ⟨hV'_le (hs'_mem j).1, (hs'_mem j).2⟩
    · intro t₁ t₂
      refine Fin.cases ?_ ?_ t₁ <;> refine Fin.cases ?_ ?_ t₂
      · intro _; rfl
      · intro j heq
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        have hv_lt : v (s' j) < v v₀ := (hs'_mem j).1.2
        have hv_eq : v (s' j) = v v₀ := by
          rw [valuation_eq_exp_neg_valOrd v (hs'_mem j).2,
            valuation_eq_exp_neg_valOrd v hv₀_ne, heq]
        exact absurd hv_eq (ne_of_lt hv_lt)
      · intro i heq
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        have hv_lt : v (s' i) < v v₀ := (hs'_mem i).1.2
        have hv_eq : v (s' i) = v v₀ := by
          rw [valuation_eq_exp_neg_valOrd v (hs'_mem i).2,
            valuation_eq_exp_neg_valOrd v hv₀_ne, heq]
        exact absurd hv_eq (ne_of_lt hv_lt)
      · intro i j heq
        simp only [Fin.cons_succ] at heq
        exact congrArg Fin.succ (hs'_inj heq)


/- ### Section 4A: Valuation at Infinity on Finite Separable Extensions of `Kbar(X)` -/

/-- Type synonym used to twist the `RatFunc Kbar`-algebra structure on `Lbar` by `X ↦ X⁻¹`
without creating typeclass diamonds. -/
private structure InfWrap (Kbar Lbar : Type*) where
  val : Lbar

private def InfWrap.equiv (Kbar Lbar : Type*) : InfWrap Kbar Lbar ≃ Lbar where
  toFun := InfWrap.val
  invFun := InfWrap.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private noncomputable instance InfWrap.instField {Kbar Lbar : Type*} [Field Lbar] :
    Field (InfWrap Kbar Lbar) :=
  (InfWrap.equiv Kbar Lbar).field

private def InfWrap.ringEquiv (Kbar Lbar : Type*) [Field Lbar] : InfWrap Kbar Lbar ≃+* Lbar :=
  (InfWrap.equiv Kbar Lbar).ringEquiv

private noncomputable instance InfWrap.instAlgebraRatFunc {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] : Algebra (RatFunc Kbar) (InfWrap Kbar Lbar) :=
  RingHom.toAlgebra
    ((((InfWrap.ringEquiv Kbar Lbar).symm.toRingHom).comp (algebraMap (RatFunc Kbar) Lbar)).comp
      (invXEquiv Kbar).toRingEquiv.toRingHom)

private noncomputable instance InfWrap.instAlgebraPoly {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] : Algebra (Polynomial Kbar) (InfWrap Kbar Lbar) :=
  RingHom.toAlgebra
    ((algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)).comp
      (algebraMap (Polynomial Kbar) (RatFunc Kbar)))

private instance InfWrap.instIsScalarTower {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] :
    IsScalarTower (Polynomial Kbar) (RatFunc Kbar) (InfWrap Kbar Lbar) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private lemma InfWrap.ringEquiv_algebraMap_ratFunc {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] (a : RatFunc Kbar) :
    InfWrap.ringEquiv Kbar Lbar (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) a) =
      algebraMap (RatFunc Kbar) Lbar (invXEquiv Kbar a) :=
  (InfWrap.ringEquiv Kbar Lbar).apply_symm_apply _

private lemma InfWrap.ringEquiv_algebraMap_poly {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] (g : Polynomial Kbar) :
    InfWrap.ringEquiv Kbar Lbar (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) g) =
      algebraMap (RatFunc Kbar) Lbar
        (invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) :=
  InfWrap.ringEquiv_algebraMap_ratFunc (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)

private lemma InfWrap.algebraMap_poly_injective {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] :
    Function.Injective (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar)) := by
  intro g₁ g₂ h
  have h' := congrArg (InfWrap.ringEquiv Kbar Lbar) h
  rw [InfWrap.ringEquiv_algebraMap_poly, InfWrap.ringEquiv_algebraMap_poly] at h'
  exact IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar)
    ((invXEquiv Kbar).injective ((algebraMap (RatFunc Kbar) Lbar).injective h'))

private noncomputable def InfWrap.basis {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [FiniteDimensional (RatFunc Kbar) Lbar] :
    Module.Basis (Fin (Module.finrank (RatFunc Kbar) Lbar)) (RatFunc Kbar) (InfWrap Kbar Lbar) := by
  let eL := InfWrap.ringEquiv Kbar Lbar
  let bL := Module.finBasis (RatFunc Kbar) Lbar
  refine Module.Basis.mk (v := fun i => eL.symm (bL i)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc i hi
    have hc' := congrArg eL hc
    rw [map_sum, map_zero] at hc'
    have hsum : ∑ j ∈ s, (invXEquiv Kbar (c j)) • bL j = 0 := by
      rw [← hc']
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        InfWrap.ringEquiv_algebraMap_ratFunc, eL.apply_symm_apply]
    have h0 := (linearIndependent_iff'.mp bL.linearIndependent) s (fun j => invXEquiv Kbar (c j))
      hsum i hi
    exact (invXEquiv Kbar).injective (h0.trans (map_zero _).symm)
  · intro x _
    have hx : x = ∑ i, (invXEquiv Kbar (bL.repr (eL x) i)) • eL.symm (bL i) := by
      apply eL.injective
      rw [map_sum]
      conv_lhs => rw [← bL.sum_repr (eL x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        InfWrap.ringEquiv_algebraMap_ratFunc, eL.apply_symm_apply]
      have hinv : invXEquiv Kbar (invXEquiv Kbar (bL.repr (eL x) i)) = bL.repr (eL x) i :=
        AlgHom.congr_fun (invXAlgHom_comp_self Kbar) _
      rw [hinv]
    rw [hx]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private instance InfWrap.instFiniteDimensional {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [FiniteDimensional (RatFunc Kbar) Lbar] :
    FiniteDimensional (RatFunc Kbar) (InfWrap Kbar Lbar) :=
  Module.Finite.of_basis (InfWrap.basis (Kbar := Kbar) (Lbar := Lbar))

private lemma InfWrap.finrank_eq {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [FiniteDimensional (RatFunc Kbar) Lbar] :
    Module.finrank (RatFunc Kbar) (InfWrap Kbar Lbar) = Module.finrank (RatFunc Kbar) Lbar := by
  rw [Module.finrank_eq_card_basis (InfWrap.basis (Kbar := Kbar) (Lbar := Lbar)), Fintype.card_fin]

private instance InfWrap.instIsSeparable {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [FiniteDimensional (RatFunc Kbar) Lbar]
    [Algebra.IsSeparable (RatFunc Kbar) Lbar] :
    Algebra.IsSeparable (RatFunc Kbar) (InfWrap Kbar Lbar) := by
  let eL := InfWrap.ringEquiv Kbar Lbar
  let invE : RatFunc Kbar ≃+* RatFunc Kbar := (invXEquiv Kbar).toRingEquiv
  constructor
  intro x
  let f : Polynomial (RatFunc Kbar) := minpoly (RatFunc Kbar) (eL x)
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable (RatFunc Kbar) (eL x)
  let f' : Polynomial (RatFunc Kbar) := f.map invE.toRingHom
  have hf'_sep : f'.Separable := hf_sep.map
  have hf'_root : Polynomial.aeval x f' = 0 := by
    apply eL.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
    have hzero : Polynomial.aeval (eL x) f = 0 := minpoly.aeval (RatFunc Kbar) (eL x)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hzero
    rw [← hzero]
    have hdeg : f'.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective invE.injective f
    rw [hdeg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, InfWrap.ringEquiv_algebraMap_ratFunc, Polynomial.coeff_map]
    have hinv : invXEquiv Kbar (invE.toRingHom (f.coeff i)) = f.coeff i :=
      AlgHom.congr_fun (invXAlgHom_comp_self Kbar) _
    rw [hinv]
  exact hf'_sep.of_dvd (minpoly.dvd (RatFunc Kbar) x hf'_root)

/-- Factor any nonzero polynomial `h : Polynomial Kbar` as `X ^ k * h'` with `h'.coeff 0 ≠ 0`. -/
private lemma poly_eq_X_pow_mul_coeff_zero_ne {Kbar : Type*} [Field Kbar]
    (h : Polynomial Kbar) (hh : h ≠ 0) :
    ∃ (k : ℕ) (h' : Polynomial Kbar), h = Polynomial.X ^ k * h' ∧ h'.coeff 0 ≠ 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | h n ih =>
    by_cases h0 : h.coeff 0 = 0
    · have hX_dvd : Polynomial.X ∣ h := by
        rw [Polynomial.X_dvd_iff]
        exact h0
      rcases hX_dvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hh hq
      have hq_deg : q.natDegree < n := by
        rw [← hn, hq, Polynomial.natDegree_X_mul hq_ne]
        exact Nat.lt_succ_self _
      obtain ⟨k, h', hq_eq, hh'0⟩ := ih q.natDegree hq_deg q hq_ne rfl
      refine ⟨k + 1, h', ?_, hh'0⟩
      rw [hq, hq_eq, pow_succ', mul_assoc]
    · exact ⟨0, h, by simp, h0⟩

/-- Helper lemma: if `Q` is a maximal ideal of an integral `Polynomial Kbar`-algebra `B`
containing `X`, then the residue map `Kbar → B ⧸ Q` is surjective when `Kbar` is algebraically
closed. -/
private lemma residue_surj_of_isAlgClosed {Kbar B : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [CommRing B] [Algebra (Polynomial Kbar) B]
    (hInt : ∀ b : B, IsIntegral (Polynomial Kbar) b)
    (Q : Ideal B) [Q.IsMaximal]
    (hX_in_Q : algebraMap (Polynomial Kbar) B Polynomial.X ∈ Q) :
    ∀ b : B, ∃ c : Kbar, Ideal.Quotient.mk Q b =
      Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C c)) := by
  let mkQ : B →+* B ⧸ Q := Ideal.Quotient.mk Q
  let ιK : Kbar →+* B ⧸ Q := (mkQ.comp (algebraMap (Polynomial Kbar) B)).comp Polynomial.C
  have hmkQ_poly : ∀ g : Polynomial Kbar,
      mkQ (algebraMap (Polynomial Kbar) B g) = ιK (g.eval 0) := by
    intro g
    have hX_zero : mkQ (algebraMap (Polynomial Kbar) B Polynomial.X) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hX_in_Q
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hX_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      cases k with
      | zero => simp [ιK]
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  intro b
  obtain ⟨P, hP_monic, hPb⟩ := hInt b
  let P0 : Polynomial Kbar := P.map (Polynomial.evalRingHom 0)
  have hP0_monic : P0.Monic := hP_monic.map _
  have hP0_root : Polynomial.eval₂RingHom ιK (mkQ b) P0 = 0 := by
    change Polynomial.eval₂ ιK (mkQ b) P0 = 0
    have hPb' : Polynomial.eval₂ (algebraMap (Polynomial Kbar) B) b P = 0 := hPb
    have hmap := congrArg mkQ hPb'
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hmap
    rw [Polynomial.eval₂_eq_sum_range, ← hmap]
    have hdeg : P0.natDegree = P.natDegree := hP_monic.natDegree_map _
    rw [hdeg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, Polynomial.coeff_map, hmkQ_poly]
    rfl
  have hsplits : P0.Splits := IsAlgClosed.splits P0
  have hP0_eq : P0 = (P0.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    simpa [hP0_monic.leadingCoeff] using hsplits.eq_prod_roots
  rw [hP0_eq, map_multiset_prod, Multiset.prod_eq_zero_iff] at hP0_root
  rcases Multiset.mem_map.mp hP0_root with ⟨q, hq_mem, hq_zero⟩
  rcases Multiset.mem_map.mp hq_mem with ⟨c, _, rfl⟩
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hq_zero
  exact ⟨c, sub_eq_zero.mp hq_zero⟩

/-- Helper lemma: any root `y : Lbar` of a monic polynomial `F ∈ Kbar[X][Y]` with
`∀ i, (F.coeff i).natDegree ≤ D` has `X⁻¹ ^ D * y` integral over `Polynomial Kbar` in `InfWrap Kbar Lbar`. -/
private lemma inv_X_pow_mul_root_isIntegral {Kbar Lbar : Type*} [Field Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar]
    (F : Polynomial (Polynomial Kbar)) (D : ℕ) (hF_monic : F.Monic)
    (hF_deg : ∀ i, (F.coeff i).natDegree ≤ D)
    (y : Lbar)
    (hFy : Polynomial.aeval y (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0) :
    IsIntegral (Polynomial Kbar)
      ((InfWrap.ringEquiv Kbar Lbar).symm
        ((algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) ^ D * y)) := by
  let eL := InfWrap.ringEquiv Kbar Lbar
  set d := F.natDegree
  let w : Lbar := (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) ^ D * y
  let bCoeff : ℕ → Polynomial Kbar := fun i =>
    let k := (d - i) * D
    ∑ j ∈ Finset.range (k + 1), Polynomial.C ((F.coeff i).coeff j) * Polynomial.X ^ (k - j)
  let G : Polynomial (Polynomial Kbar) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (bCoeff i) * Polynomial.X ^ i
  refine ⟨G, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : m ≠ i := by omega
    simp [hne]
  · have hbCoeff_eval : ∀ i < d,
        eL (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) (bCoeff i)) =
          algebraMap (RatFunc Kbar) Lbar
            ((RatFunc.X⁻¹ : RatFunc Kbar) ^ ((d - i) * D) *
              algebraMap (Polynomial Kbar) (RatFunc Kbar) (F.coeff i)) := by
      intro i hi
      rw [InfWrap.ringEquiv_algebraMap_poly, invXEquiv_algebraMap]
      congr 1
      set k := (d - i) * D
      have hdeg_le : (F.coeff i).natDegree < k + 1 := by
        have h1 : (F.coeff i).natDegree ≤ D := hF_deg i
        have h2 : 1 ≤ d - i := by omega
        have h3 : D ≤ (d - i) * D := Nat.le_mul_of_pos_left D h2
        omega
      conv_rhs => rw [Polynomial.as_sum_range' (F.coeff i) (k + 1) hdeg_le]
      simp only [bCoeff, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      change RatFunc.C ((F.coeff i).coeff j) * (RatFunc.X⁻¹) ^ (k - j) =
        (RatFunc.X⁻¹) ^ k * (RatFunc.C ((F.coeff i).coeff j) * RatFunc.X ^ j)
      have hXne : (RatFunc.X : RatFunc Kbar) ≠ 0 := RatFunc.X_ne_zero
      rw [mul_left_comm, inv_pow, inv_pow]
      congr 1
      have hpow : (RatFunc.X : RatFunc Kbar) ^ k = RatFunc.X ^ (k - j) * RatFunc.X ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hXne), mul_one]
    apply eL.injective
    rw [map_zero]
    have hEvalG : eL (Polynomial.aeval (eL.symm w) G) =
        (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹ : RatFunc Kbar)) ^ (d * D) *
          Polynomial.aeval y (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) := by
      simp only [G, map_add, map_pow, Polynomial.aeval_X, eL.apply_symm_apply, map_sum,
        map_mul, Polynomial.aeval_C]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have hFmap_deg : (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))).natDegree = d :=
        hF_monic.natDegree_map _
      rw [hFmap_deg, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hlead : (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))).coeff d = 1 := by
        rw [Polynomial.coeff_map, show F.coeff d = F.leadingCoeff from rfl, hF_monic.leadingCoeff,
          map_one]
      rw [hlead, map_one, one_mul]
      conv_rhs => rw [add_comm]
      congr 1
      · simp only [w, mul_pow, ← pow_mul, mul_comm D d]
      · apply Finset.sum_congr rfl
        intro i hi
        have hid : i < d := Finset.mem_range.mp hi
        rw [hbCoeff_eval i hid, Polynomial.coeff_map, map_mul, map_pow]
        simp only [w, mul_pow, ← pow_mul]
        have hexp : (d - i) * D + i * D = d * D := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hid)]
        calc (algebraMap (RatFunc Kbar) Lbar RatFunc.X⁻¹ ^ ((d - i) * D) *
                algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) (F.coeff i))) *
              (algebraMap (RatFunc Kbar) Lbar RatFunc.X⁻¹ ^ (D * i) * y ^ i)
            = (algebraMap (RatFunc Kbar) Lbar RatFunc.X⁻¹ ^ ((d - i) * D) *
                algebraMap (RatFunc Kbar) Lbar RatFunc.X⁻¹ ^ (i * D)) *
              (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) (F.coeff i)) * y ^ i) := by
              rw [mul_comm D i]; ring
          _ = algebraMap (RatFunc Kbar) Lbar RatFunc.X⁻¹ ^ (d * D) *
              (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) (F.coeff i)) * y ^ i) := by
              rw [← pow_add, hexp]
    rw [← Polynomial.aeval_def, hEvalG, hFy, mul_zero]

/-- Existence of a discrete valuation `v` at infinity on any finite separable extension
`Lbar / RatFunc Kbar` with algebraically closed constant field `Kbar`. -/
lemma exists_valuation_at_inf {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [Algebra.IsSeparable (RatFunc Kbar) Lbar] :
    ∃ (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e : ℕ),
      1 ≤ e ∧ e ≤ Module.finrank (RatFunc Kbar) Lbar ∧
      valOrd v (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) = (e : ℤ) ∧
      (∀ g : Polynomial Kbar, g ≠ 0 →
        valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
          -((e * g.natDegree : ℕ) : ℤ)) ∧
      (∀ c : Kbar, c ≠ 0 →
        v (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c)) = 1) ∧
      (∀ (F : Polynomial (Polynomial Kbar)) (D : ℕ), F.Monic →
        (∀ i, (F.coeff i).natDegree ≤ D) →
        ∀ y : Lbar, y ≠ 0 →
          Polynomial.aeval y (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0 →
          -((e * D : ℕ) : ℤ) ≤ valOrd v y) ∧
      (∀ x y : Lbar, x ≠ 0 → y ≠ 0 → v x = v y →
        ∃ c : Kbar, v (x - algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) * y) < v x) := by
  classical
  let eL : InfWrap Kbar Lbar ≃+* Lbar := InfWrap.ringEquiv Kbar Lbar
  let B := integralClosure (Polynomial Kbar) (InfWrap Kbar Lbar)
  have : IsDedekindDomain B :=
    integralClosure.isDedekindDomain (Polynomial Kbar) (RatFunc Kbar) (InfWrap Kbar Lbar)
  have : IsFractionRing B (InfWrap Kbar Lbar) :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc Kbar) (InfWrap Kbar Lbar)
  -- Pick a nonzero prime ideal `Q` of `B` lying over `(X) ⊆ Polynomial Kbar`.
  let P_X : Ideal (Polynomial Kbar) := Ideal.span {Polynomial.X}
  have hPX_prime : P_X.IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  have hcomap_bot : Ideal.comap (algebraMap (Polynomial Kbar) B) ⊥ ≤ P_X := by
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_bot] at hg
    have hg0 : g = 0 := InfWrap.algebraMap_poly_injective (Lbar := Lbar)
      ((congrArg Subtype.val hg).trans (map_zero _).symm)
    rw [hg0]
    exact P_X.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := Polynomial Kbar) (S := B)
      P_X ⊥ hcomap_bot
  have hX_inf_ne : algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (InfWrap.algebraMap_poly_injective (Kbar := Kbar) (Lbar := Lbar))).mpr
      Polynomial.X_ne_zero
  have hX_in_Q : algebraMap (Polynomial Kbar) B Polynomial.X ∈ Q := by
    have : (Polynomial.X : Polynomial Kbar) ∈ Ideal.comap (algebraMap (Polynomial Kbar) B) Q := by
      rw [hQ_over]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact this
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hX_in_Q
    exact hX_inf_ne (congrArg Subtype.val hX_in_Q)
  let vSpec : IsDedekindDomain.HeightOneSpectrum B := ⟨Q, hQ_prime, hQ_ne_bot⟩
  let vInf : Valuation (InfWrap Kbar Lbar) (WithZero (Multiplicative ℤ)) :=
    vSpec.valuation (InfWrap Kbar Lbar)
  let v : Valuation Lbar (WithZero (Multiplicative ℤ)) := vInf.comap eL.symm.toRingHom
  have hv_apply : ∀ x : Lbar, v x = vInf (eL.symm x) := fun _ => rfl
  have hvalOrd_eq : ∀ x : Lbar, valOrd v x = valOrd vInf (eL.symm x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx, valOrd]
    · have hx' : eL.symm x ≠ 0 := (map_ne_zero_iff _ eL.symm.injective).mpr hx
      rw [valOrd_eq_iff v hx, hv_apply, valuation_eq_exp_neg_valOrd vInf hx']
  -- Compute `e := valOrd vInf (X) ≥ 1`.
  have hX_lt_one : vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X) < 1 := by
    have hval := vSpec.valuation_of_algebraMap (K := InfWrap Kbar Lbar)
      (algebraMap (Polynomial Kbar) B Polynomial.X)
    change vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X) =
      vSpec.intValuation (algebraMap (Polynomial Kbar) B Polynomial.X) at hval
    rw [hval, vSpec.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]
    exact hX_in_Q
  have hX_ord_pos : 0 < valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X) := by
    rw [valuation_eq_exp_neg_valOrd vInf hX_inf_ne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hX_lt_one
    omega
  let e : ℕ := (valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X)).toNat
  have he_cast : (e : ℤ) = valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) Polynomial.X) :=
    Int.toNat_of_nonneg (le_of_lt hX_ord_pos)
  have he_ge_one : 1 ≤ e := by omega
  have hvInf_coeff0_ne : ∀ g : Polynomial Kbar, g.coeff 0 ≠ 0 →
      vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) g) = 1 := by
    intro g hg0
    have hval := vSpec.valuation_of_algebraMap (K := InfWrap Kbar Lbar)
      (algebraMap (Polynomial Kbar) B g)
    change vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) g) =
      vSpec.intValuation (algebraMap (Polynomial Kbar) B g) at hval
    rw [hval, vSpec.intValuation_eq_one_iff]
    intro hgQ
    have hgP : g ∈ P_X := by rw [← hQ_over]; exact hgQ
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hgP
    exact hg0 hgP
  have he_dvd_ratFunc : ∀ a : RatFunc Kbar, a ≠ 0 →
      (e : ℤ) ∣ valOrd vInf (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) a) := by
    intro a ha
    have hpoly_dvd : ∀ h : Polynomial Kbar, h ≠ 0 →
        (e : ℤ) ∣ valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) h) := by
      intro h hh
      obtain ⟨k, h', hh_eq, hh'0⟩ := poly_eq_X_pow_mul_coeff_zero_ne h hh
      have hh'_ne : h' ≠ 0 := fun h0 => hh'0 (by simp [h0])
      have hmap_h' : algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) h' ≠ 0 :=
        (map_ne_zero_iff _ (InfWrap.algebraMap_poly_injective (Kbar := Kbar) (Lbar := Lbar))).mpr hh'_ne
      have hord_h' : valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) h') = 0 := by
        rw [valOrd_eq_iff vInf hmap_h', hvInf_coeff0_ne h' hh'0]
        simp
      rw [hh_eq, map_mul, map_pow, valOrd_mul vInf (pow_ne_zero k hX_inf_ne) hmap_h',
        valOrd_pow vInf hX_inf_ne k, hord_h', add_zero, ← he_cast]
      exact ⟨k, by ring⟩
    obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Kbar)) a
    have hg_ne : (g : Polynomial Kbar) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.2
    have hf_ne : f ≠ 0 := by
      intro hf0
      rw [hf0, map_zero] at hfg
      exact mul_ne_zero ha
        ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar))).mpr hg_ne) hfg
    have hmap_eq := congrArg (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)) hfg
    rw [map_mul] at hmap_eq
    have ha_inf_ne : algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) a ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)).injective).mpr ha
    have hg_inf_ne : algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) (g : Polynomial Kbar) ≠ 0 :=
      (map_ne_zero_iff _ (InfWrap.algebraMap_poly_injective (Kbar := Kbar) (Lbar := Lbar))).mpr hg_ne
    have hord_eq : valOrd vInf (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) a) +
        valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) (g : Polynomial Kbar)) =
        valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) f) := by
      rw [← valOrd_mul vInf ha_inf_ne hg_inf_ne]
      exact congrArg (valOrd vInf) hmap_eq
    have hsub : valOrd vInf (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) a) =
        valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) f) -
        valOrd vInf (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) (g : Polynomial Kbar)) := by omega
    rw [hsub]
    exact dvd_sub (hpoly_dvd f hf_ne) (hpoly_dvd g hg_ne)
  -- Prove `e ≤ Module.finrank (RatFunc Kbar) Lbar` using a uniformizer `π`.
  have he_le_finrank : e ≤ Module.finrank (RatFunc Kbar) Lbar := by
    rw [← InfWrap.finrank_eq (Kbar := Kbar) (Lbar := Lbar)]
    obtain ⟨π, hπ⟩ := vSpec.valuation_exists_uniformizer (InfWrap Kbar Lbar)
    have hπ_ne : π ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have hπ_ord : valOrd vInf π = 1 := by
      rw [valOrd_eq_iff vInf hπ_ne]
      exact hπ
    have hli : LinearIndependent (RatFunc Kbar) (fun i : Fin e => π ^ (i : ℕ)) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      by_contra hci
      have hne_sum : ∑ j ∈ s, c j • π ^ (j : ℕ) ≠ 0 := by
        apply sum_ne_zero_of_injOn_valOrd vInf s (fun j => c j • π ^ (j : ℕ))
        · refine ⟨i, hi, ?_⟩
          rw [Algebra.smul_def]
          exact mul_ne_zero
            ((map_ne_zero_iff _ (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)).injective).mpr hci)
            (pow_ne_zero _ hπ_ne)
        · intro j₁ _ j₂ _ hj₁ hj₂ hord
          have hc₁ : c j₁ ≠ 0 := fun h => hj₁ (by simp [h])
          have hc₂ : c j₂ ≠ 0 := fun h => hj₂ (by simp [h])
          have ha₁ : algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) (c j₁) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)).injective).mpr hc₁
          have ha₂ : algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar) (c j₂) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) (InfWrap Kbar Lbar)).injective).mpr hc₂
          rw [Algebra.smul_def, Algebra.smul_def,
            valOrd_mul vInf ha₁ (pow_ne_zero _ hπ_ne),
            valOrd_mul vInf ha₂ (pow_ne_zero _ hπ_ne),
            valOrd_pow vInf hπ_ne, valOrd_pow vInf hπ_ne, hπ_ord, mul_one, mul_one] at hord
          obtain ⟨q₁, hq₁⟩ := he_dvd_ratFunc (c j₁) hc₁
          obtain ⟨q₂, hq₂⟩ := he_dvd_ratFunc (c j₂) hc₂
          rw [hq₁, hq₂] at hord
          have hdvd_diff : (e : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := ⟨q₂ - q₁, by linarith⟩
          have hlt₁ : (j₁ : ℤ) < (e : ℤ) := by exact_mod_cast j₁.isLt
          have hlt₂ : (j₂ : ℤ) < (e : ℤ) := by exact_mod_cast j₂.isLt
          have hzero_diff : (j₁ : ℤ) - (j₂ : ℤ) = 0 := by
            rcases hdvd_diff with ⟨k, hk⟩
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk
            exact hk
          exact Fin.ext (by omega)
      exact hne_sum hc
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  -- Property 1 & 2 & 3 on `Lbar`.
  have hXinv_val : valOrd v (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) = (e : ℤ) := by
    rw [hvalOrd_eq, he_cast]
    congr 1
    apply eL.injective
    rw [eL.apply_symm_apply, InfWrap.ringEquiv_algebraMap_poly, RatFunc.algebraMap_X, invXEquiv_X]
  have hX_val : valOrd v (algebraMap (RatFunc Kbar) Lbar (RatFunc.X)) = -(e : ℤ) := by
    have hXne : algebraMap (RatFunc Kbar) Lbar (RatFunc.X : RatFunc Kbar) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr RatFunc.X_ne_zero
    have h := valOrd_inv v hXne
    rw [← map_inv₀, hXinv_val] at h
    omega
  have hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ) := by
    intro g hg
    obtain ⟨hdecomp, hcoeff0⟩ := poly_eq_X_pow_mul_invXEquiv_rev g
    set n := g.natDegree
    set g_rev : Polynomial Kbar :=
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (g.coeff i) * Polynomial.X ^ (n - i)
    have hgrev0 : g_rev.coeff 0 ≠ 0 := by
      rw [hcoeff0]
      exact Polynomial.leadingCoeff_ne_zero.mpr hg
    have hXne : algebraMap (RatFunc Kbar) Lbar (RatFunc.X : RatFunc Kbar) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr RatFunc.X_ne_zero
    have hgrev_ne : g_rev ≠ 0 := fun h0 => hgrev0 (by simp [h0])
    have hgrev_inf_eq : eL.symm (algebraMap (RatFunc Kbar) Lbar
        (invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g_rev))) =
        algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) g_rev := by
      apply eL.injective
      rw [eL.apply_symm_apply, InfWrap.ringEquiv_algebraMap_poly]
    have hgrev_L_ne : algebraMap (RatFunc Kbar) Lbar
        (invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g_rev)) ≠ 0 := by
      apply (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr
      apply (map_ne_zero_iff _ (invXEquiv Kbar).injective).mpr
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar))).mpr hgrev_ne
    have hord_grev : valOrd v (algebraMap (RatFunc Kbar) Lbar
        (invXEquiv Kbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g_rev))) = 0 := by
      rw [hvalOrd_eq, hgrev_inf_eq, valOrd_eq_iff vInf (by
        rw [← hgrev_inf_eq]
        exact (map_ne_zero_iff _ eL.symm.injective).mpr hgrev_L_ne),
        hvInf_coeff0_ne g_rev hgrev0]
      simp
    rw [hdecomp, map_mul, map_pow, valOrd_mul v (pow_ne_zero n hXne) hgrev_L_ne,
      valOrd_pow v hXne n, hX_val, hord_grev, add_zero]
    push_cast
    ring
  have hconst_val : ∀ c : Kbar, c ≠ 0 →
      v (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c)) = 1 := by
    intro c hc
    have hc_rat : (RatFunc.C c : RatFunc Kbar) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar))).mpr
        (Polynomial.C_ne_zero.mpr hc)
    have hne : algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr hc_rat
    rw [valuation_eq_exp_neg_valOrd v hne, ← RatFunc.algebraMap_C,
      hpoly_val (Polynomial.C c) (Polynomial.C_ne_zero.mpr hc)]
    simp
  -- Property 4: pole bound for roots of monic polynomials `F(X, Y) ∈ Kbar[X][Y]`.
  have hroot_bound : ∀ (F : Polynomial (Polynomial Kbar)) (D : ℕ), F.Monic →
      (∀ i, (F.coeff i).natDegree ≤ D) →
      ∀ y : Lbar, y ≠ 0 →
        Polynomial.aeval y (F.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0 →
        -((e * D : ℕ) : ℤ) ≤ valOrd v y := by
    intro F D hF_monic hF_deg y hy_ne hFy
    let w : Lbar := (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) ^ D * y
    have hXinv_ne : algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹ : RatFunc Kbar) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr
        (inv_ne_zero RatFunc.X_ne_zero)
    have hw_ne : w ≠ 0 := mul_ne_zero (pow_ne_zero D hXinv_ne) hy_ne
    have hw_int : IsIntegral (Polynomial Kbar) (eL.symm w) :=
      inv_X_pow_mul_root_isIntegral F D hF_monic hF_deg y hFy
    have hw_le_one : vInf (eL.symm w) ≤ 1 := by
      have hval := vSpec.valuation_of_algebraMap (K := InfWrap Kbar Lbar) (⟨eL.symm w, hw_int⟩ : B)
      change vInf (eL.symm w) = vSpec.intValuation ⟨eL.symm w, hw_int⟩ at hval
      rw [hval]
      exact vSpec.intValuation_le_one _
    have hw_ord_nonneg : 0 ≤ valOrd v w := by
      rw [valOrd_nonneg_iff v hw_ne, hv_apply]
      exact hw_le_one
    rw [show w = (algebraMap (RatFunc Kbar) Lbar (RatFunc.X⁻¹)) ^ D * y from rfl,
      valOrd_mul v (pow_ne_zero D hXinv_ne) hy_ne, valOrd_pow v hXinv_ne D, hXinv_val] at hw_ord_nonneg
    push_cast
    linarith
  -- Property 5: Residue reduction over `Kbar`.
  have hres : ∀ x y : Lbar, x ≠ 0 → y ≠ 0 → v x = v y →
      ∃ c : Kbar, v (x - algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) * y) < v x := by
    intro x y hx hy hveq
    let z : InfWrap Kbar Lbar := eL.symm (x * y⁻¹)
    have hz_le : vInf z ≤ 1 := by
      have : v (x * y⁻¹) = 1 := by
        rw [map_mul, map_inv₀, hveq, mul_inv_cancel₀ (v.ne_zero_iff.mpr hy)]
      rw [← hv_apply, this]
    obtain ⟨n, d, hnd⟩ := vSpec.exists_primeCompl_mul_eq_of_integer z hz_le
    have : Q.IsMaximal := vSpec.isMaximal
    have hB_int : ∀ b : B, IsIntegral (Polynomial Kbar) b := by
      intro b
      obtain ⟨P, hP_monic, hPb⟩ := b.2
      refine ⟨P, hP_monic, ?_⟩
      apply Subtype.ext
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hPb
    obtain ⟨cn, hcn⟩ := residue_surj_of_isAlgClosed hB_int Q hX_in_Q n
    obtain ⟨cd, hcd⟩ := residue_surj_of_isAlgClosed hB_int Q hX_in_Q d.1
    have hcd_ne : cd ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero, map_zero] at hcd
      exact d.2 ((Ideal.Quotient.eq_zero_iff_mem).mp hcd)
    set c : Kbar := cn * cd⁻¹
    refine ⟨c, ?_⟩
    have hsub_in_Q : n - algebraMap (Polynomial Kbar) B (Polynomial.C c) * d.1 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      calc Ideal.Quotient.mk Q (n - algebraMap (Polynomial Kbar) B (Polynomial.C c) * d.1)
          = Ideal.Quotient.mk Q n -
              Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C c)) *
              Ideal.Quotient.mk Q d.1 := by rw [map_sub, map_mul]
        _ = Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C cn)) -
              Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C c)) *
              Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C cd)) := by
            rw [hcn, hcd]
        _ = Ideal.Quotient.mk Q (algebraMap (Polynomial Kbar) B (Polynomial.C (cn - c * cd))) := by
            simp only [map_sub, map_mul]
        _ = 0 := by
            have hc_eq : cn - c * cd = 0 := by simp [c, inv_mul_cancel_right₀ hcd_ne]
            rw [hc_eq, map_zero, map_zero, map_zero]
    have hnum_lt : vInf (algebraMap B (InfWrap Kbar Lbar)
        (n - algebraMap (Polynomial Kbar) B (Polynomial.C c) * d.1)) < 1 := by
      rw [vSpec.valuation_of_algebraMap, vSpec.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]
      exact hsub_in_Q
    have hden_eq : vInf (algebraMap B (InfWrap Kbar Lbar) d.1) = 1 := by
      rw [vSpec.valuation_of_algebraMap, vSpec.intValuation_eq_one_iff]
      exact d.2
    have halgC : algebraMap B (InfWrap Kbar Lbar) (algebraMap (Polynomial Kbar) B (Polynomial.C c)) =
        eL.symm (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c)) := by
      apply eL.injective
      rw [eL.apply_symm_apply]
      change eL (algebraMap (Polynomial Kbar) (InfWrap Kbar Lbar) (Polynomial.C c)) = _
      rw [InfWrap.ringEquiv_algebraMap_poly, RatFunc.algebraMap_C]
      congr 1
      change invXEquiv Kbar (algebraMap Kbar (RatFunc Kbar) c) = algebraMap Kbar (RatFunc Kbar) c
      exact (invXEquiv Kbar).commutes c
    have hz_sub_mul : (z - eL.symm (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c))) *
        algebraMap B (InfWrap Kbar Lbar) d.1 =
        algebraMap B (InfWrap Kbar Lbar) (n - algebraMap (Polynomial Kbar) B (Polynomial.C c) * d.1) := by
      rw [sub_mul, hnd, ← halgC, ← map_mul, ← map_sub]
    have hz_sub_lt : vInf (z - eL.symm (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c))) < 1 := by
      have hmul := congrArg vInf hz_sub_mul
      rw [map_mul, hden_eq, mul_one] at hmul
      rwa [hmul]
    have hfinal : x - algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) * y =
        eL (z - eL.symm (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c))) * y := by
      simp only [z, map_sub, eL.apply_symm_apply, sub_mul, inv_mul_cancel_right₀ hy]
    rw [hfinal, map_mul, hv_apply, eL.symm_apply_apply, hveq]
    have hvy_pos : (0 : WithZero (Multiplicative ℤ)) < v y :=
      zero_lt_iff.mpr (v.ne_zero_iff.mpr hy)
    calc vInf (z - eL.symm (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c))) * v y
        < 1 * v y := mul_lt_mul_of_pos_right hz_sub_lt hvy_pos
      _ = v y := one_mul _
  exact ⟨v, e, he_ge_one, he_le_finrank, hXinv_val, hpoly_val, hconst_val, hroot_bound, hres⟩

/-
## Section 4B: Splitting Field, Frobenius Lift, Primitive Element, Discriminant, and Lagrange Lift
-/

/-- Wrapper viewing a field `L` as an `E1`-algebra along an arbitrary ring homomorphism
`j : E1 →+* L`, without creating local `Algebra` instances. -/
private structure BaseWrap {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) where
  val : L

private def BaseWrap.equiv {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) :
    BaseWrap j ≃ L where
  toFun := BaseWrap.val
  invFun := BaseWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance BaseWrap.instField {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) :
    Field (BaseWrap j) :=
  (BaseWrap.equiv j).field

private def BaseWrap.ringEquiv {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) :
    BaseWrap j ≃+* L :=
  (BaseWrap.equiv j).ringEquiv

private instance BaseWrap.instAlgebra {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) :
    Algebra E1 (BaseWrap j) :=
  RingHom.toAlgebra ((BaseWrap.ringEquiv j).symm.toRingHom.comp j)

private instance BaseWrap.instIsTorsionFree {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L) :
    Module.IsTorsionFree E1 (BaseWrap j) :=
  ⟨fun r hr x y hxy => by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hr
      have := hr.left (a₁ := (1 : E1)) (a₂ := (0 : E1)) (by simp)
      exact one_ne_zero this
    have hmul : algebraMap E1 (BaseWrap j) r * x = algebraMap E1 (BaseWrap j) r * y := by
      simpa [Algebra.smul_def] using hxy
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap E1 (BaseWrap j)).injective).mpr hr0) hmul⟩

private lemma BaseWrap.ringEquiv_algebraMap {E1 L : Type*} [Field E1] [Field L] (j : E1 →+* L)
    (a : E1) : BaseWrap.ringEquiv j (algebraMap E1 (BaseWrap j) a) = j a := rfl

/-- If `L` is a splitting field of `f : Polynomial E` over `E`, `j : E1 →+* L` extends
`algebraMap E L` along `i : E →+* E1`, and `φ₁ : E1 ≃+* E1` fixes `f.map i`, then `φ₁` extends
to a ring automorphism `φ : L ≃+* L` satisfying `φ (j a) = j (φ₁ a)` for all `a : E1`. -/
private lemma extend_ringEquiv_of_splitting
    {E E1 L : Type*} [Field E] [Field E1] [Field L] [Algebra E L]
    (i : E →+* E1) (j : E1 →+* L) (hji : j.comp i = algebraMap E L)
    (f : Polynomial E) [Polynomial.IsSplittingField E L f]
    (φ₁ : E1 ≃+* E1) (hf : (f.map i).map φ₁.toRingHom = f.map i) :
    ∃ φ : L ≃+* L, ∀ a : E1, φ (j a) = j (φ₁ a) := by
  classical
  let f1 : Polynomial E1 := f.map i
  -- Helper: any `k : E1 →+* L` with `f1.map k = f.map (algebraMap E L)` and
  -- `algebraMap E L` factoring through `k` makes `BaseWrap k` a splitting field of `f1`.
  have hSplit : ∀ (k : E1 →+* L),
      f1.map k = f.map (algebraMap E L) →
      (∀ r : E, ∃ a : E1, k a = algebraMap E L r) →
      Polynomial.IsSplittingField E1 (BaseWrap k) f1 := by
    intro k hk_map hk_surjE
    have hmap_eq : f1.map (algebraMap E1 (BaseWrap k)) =
        (f.map (algebraMap E L)).map (BaseWrap.ringEquiv k).symm.toRingHom := by
      conv_rhs => rw [← hk_map, Polynomial.map_map]
      rfl
    have hsplits : (f1.map (algebraMap E1 (BaseWrap k))).Splits := by
      rw [hmap_eq]
      exact (Polynomial.IsSplittingField.splits L f).map _
    have hadjoin : Algebra.adjoin E1 (f1.rootSet (BaseWrap k)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hroot_mem : ∀ y : L, y ∈ f.rootSet L →
          (BaseWrap.ringEquiv k).symm y ∈ f1.rootSet (BaseWrap k) := by
        intro y hy
        rw [Polynomial.mem_rootSet] at hy ⊢
        rcases hy with ⟨hf_ne, hy_root⟩
        refine ⟨?_, ?_⟩
        · exact Polynomial.map_ne_zero hf_ne
        · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap_eq]
          change Polynomial.eval ((BaseWrap.ringEquiv k).symm.toRingHom y) _ = 0
          rw [Polynomial.eval_map_apply]
          have h1 : Polynomial.eval y (f.map (algebraMap E L)) = 0 := by
            rw [Polynomial.eval_map, ← Polynomial.aeval_def]
            exact hy_root
          rw [h1, map_zero]
      -- Every element of `L` lies in `Algebra.adjoin E (f.rootSet L) = ⊤`.
      let S : Subalgebra E L :=
        { carrier := {y : L | (BaseWrap.ringEquiv k).symm y ∈
            Algebra.adjoin E1 (f1.rootSet (BaseWrap k))}
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
            exact Subalgebra.mul_mem _ ha hb
          one_mem' := by
            simp only [Set.mem_ofPred_eq, map_one]
            exact Subalgebra.one_mem _
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
            exact Subalgebra.add_mem _ ha hb
          zero_mem' := by
            simp only [Set.mem_ofPred_eq, map_zero]
            exact Subalgebra.zero_mem _
          algebraMap_mem' := fun r => by
            simp only [Set.mem_ofPred_eq]
            obtain ⟨a, ha⟩ := hk_surjE r
            rw [← ha]
            change algebraMap E1 (BaseWrap k) a ∈ _
            exact Subalgebra.algebraMap_mem _ a }
      have hsub : f.rootSet L ⊆ S := fun y hy =>
        Algebra.subset_adjoin (hroot_mem y hy)
      have htop : (⊤ : Subalgebra E L) ≤ S := by
        rw [← Polynomial.IsSplittingField.adjoin_rootSet L f, Algebra.adjoin_le_iff]
        exact hsub
      have hx_in : (BaseWrap.ringEquiv k).symm (BaseWrap.ringEquiv k x) ∈
          Algebra.adjoin E1 (f1.rootSet (BaseWrap k)) := htop (x := BaseWrap.ringEquiv k x) trivial
      simpa using hx_in
    exact ⟨hsplits, hadjoin⟩
  have hS1 : Polynomial.IsSplittingField E1 (BaseWrap j) f1 := by
    apply hSplit j
    · rw [Polynomial.map_map, hji]
    · intro r
      exact ⟨i r, congrArg (fun h : E →+* L => h r) hji⟩
  have hS2 : Polynomial.IsSplittingField E1 (BaseWrap (j.comp φ₁.toRingHom)) f1 := by
    apply hSplit (j.comp φ₁.toRingHom)
    · rw [← Polynomial.map_map, hf, Polynomial.map_map, hji]
    · intro r
      refine ⟨φ₁.symm (i r), ?_⟩
      change j (φ₁ (φ₁.symm (i r))) = algebraMap E L r
      rw [φ₁.apply_symm_apply]
      exact congrArg (fun h : E →+* L => h r) hji
  let e1 : BaseWrap j ≃ₐ[E1] f1.SplittingField :=
    @Polynomial.IsSplittingField.algEquiv E1 (BaseWrap j) _ _ _ f1 hS1
  let e2 : BaseWrap (j.comp φ₁.toRingHom) ≃ₐ[E1] f1.SplittingField :=
    @Polynomial.IsSplittingField.algEquiv E1 (BaseWrap (j.comp φ₁.toRingHom)) _ _ _ f1 hS2
  let e : BaseWrap j ≃ₐ[E1] BaseWrap (j.comp φ₁.toRingHom) := e1.trans e2.symm
  let φ : L ≃+* L :=
    ((BaseWrap.ringEquiv j).symm.trans e.toRingEquiv).trans
      (BaseWrap.ringEquiv (j.comp φ₁.toRingHom))
  refine ⟨φ, fun a => ?_⟩
  change BaseWrap.ringEquiv (j.comp φ₁.toRingHom)
      (e ((BaseWrap.ringEquiv j).symm (j a))) = j (φ₁ a)
  have h1 : (BaseWrap.ringEquiv j).symm (j a) = algebraMap E1 (BaseWrap j) a := rfl
  rw [h1, e.commutes a, BaseWrap.ringEquiv_algebraMap]
  rfl

/-- Lift a base-field ring automorphism `frob_E : E ≃+* E` fixing an irreducible polynomial
`f : Polynomial E` to a ring automorphism `φ : L ≃+* L` of its splitting field `L` fixing a
chosen root `y₀ : L` of `f`. -/
private lemma exists_frob_lift_fixing_root
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    (frob_E : E ≃+* E) (f : Polynomial E) (hf_irred : Irreducible f)
    [Polynomial.IsSplittingField E L f]
    (hf_fix : f.map frob_E.toRingHom = f)
    (y₀ : L) (hy₀ : Polynomial.aeval y₀ f = 0) :
    ∃ φ : L ≃+* L,
      (∀ r : E, φ (algebraMap E L r) = algebraMap E L (frob_E r)) ∧
      φ y₀ = y₀ := by
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  let E1 := AdjoinRoot f
  have hroot_eval : Polynomial.eval₂ ((AdjoinRoot.of f).comp frob_E.toRingHom)
      (AdjoinRoot.root f) f = 0 := by
    rw [← Polynomial.eval₂_map, hf_fix]
    change Polynomial.eval₂ (algebraMap E (AdjoinRoot f)) (AdjoinRoot.root f) f = 0
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hf_fix_symm : f.map frob_E.symm.toRingHom = f := by
    have h1 := congrArg (Polynomial.map frob_E.symm.toRingHom) hf_fix
    rw [Polynomial.map_map] at h1
    have hcomp : frob_E.symm.toRingHom.comp frob_E.toRingHom = RingHom.id E := by
      ext r; exact frob_E.symm_apply_apply r
    rw [hcomp, Polynomial.map_id] at h1
    exact h1.symm
  have hroot_eval_symm : Polynomial.eval₂ ((AdjoinRoot.of f).comp frob_E.symm.toRingHom)
      (AdjoinRoot.root f) f = 0 := by
    rw [← Polynomial.eval₂_map, hf_fix_symm]
    change Polynomial.eval₂ (algebraMap E (AdjoinRoot f)) (AdjoinRoot.root f) f = 0
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let φ₁_to : E1 →+* E1 :=
    AdjoinRoot.lift ((AdjoinRoot.of f).comp frob_E.toRingHom) (AdjoinRoot.root f) hroot_eval
  let φ₁_inv : E1 →+* E1 :=
    AdjoinRoot.lift ((AdjoinRoot.of f).comp frob_E.symm.toRingHom) (AdjoinRoot.root f) hroot_eval_symm
  have hleft : φ₁_inv.comp φ₁_to = RingHom.id E1 := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      change φ₁_inv (φ₁_to (AdjoinRoot.of f r)) = AdjoinRoot.of f r
      rw [AdjoinRoot.lift_of]
      change φ₁_inv (AdjoinRoot.of f (frob_E r)) = AdjoinRoot.of f r
      rw [AdjoinRoot.lift_of]
      change AdjoinRoot.of f (frob_E.symm (frob_E r)) = AdjoinRoot.of f r
      rw [frob_E.symm_apply_apply]
    · change φ₁_inv (φ₁_to (AdjoinRoot.root f)) = AdjoinRoot.root f
      rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root]
  have hright : φ₁_to.comp φ₁_inv = RingHom.id E1 := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      change φ₁_to (φ₁_inv (AdjoinRoot.of f r)) = AdjoinRoot.of f r
      rw [AdjoinRoot.lift_of]
      change φ₁_to (AdjoinRoot.of f (frob_E.symm r)) = AdjoinRoot.of f r
      rw [AdjoinRoot.lift_of]
      change AdjoinRoot.of f (frob_E (frob_E.symm r)) = AdjoinRoot.of f r
      rw [frob_E.apply_symm_apply]
    · change φ₁_to (φ₁_inv (AdjoinRoot.root f)) = AdjoinRoot.root f
      rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root]
  let φ₁ : E1 ≃+* E1 :=
    { toFun := φ₁_to
      invFun := φ₁_inv
      left_inv := fun x => congrArg (fun h : E1 →+* E1 => h x) hleft
      right_inv := fun x => congrArg (fun h : E1 →+* E1 => h x) hright
      map_mul' := φ₁_to.map_mul
      map_add' := φ₁_to.map_add }
  have hy₀' : Polynomial.eval₂ (algebraMap E L) y₀ f = 0 := by
    simpa [Polynomial.aeval_def] using hy₀
  let j : E1 →+* L := AdjoinRoot.lift (algebraMap E L) y₀ hy₀'
  have hji : j.comp (AdjoinRoot.of f) = algebraMap E L := by
    ext r
    exact AdjoinRoot.lift_of hy₀'
  have hf1_fix : (f.map (AdjoinRoot.of f)).map φ₁.toRingHom = f.map (AdjoinRoot.of f) := by
    rw [Polynomial.map_map]
    have hcomp : φ₁.toRingHom.comp (AdjoinRoot.of f) = (AdjoinRoot.of f).comp frob_E.toRingHom := by
      ext r
      change φ₁_to (AdjoinRoot.of f r) = _
      exact AdjoinRoot.lift_of hroot_eval
    rw [hcomp, ← Polynomial.map_map, hf_fix]
  obtain ⟨φ, hφ⟩ := extend_ringEquiv_of_splitting (AdjoinRoot.of f) j hji f φ₁ hf1_fix
  refine ⟨φ, ?_, ?_⟩
  · intro r
    have h1 := hφ (AdjoinRoot.of f r)
    have h2 : j (AdjoinRoot.of f r) = algebraMap E L r := AdjoinRoot.lift_of _
    have h3 : φ₁ (AdjoinRoot.of f r) = AdjoinRoot.of f (frob_E r) := AdjoinRoot.lift_of hroot_eval
    have h4 : j (AdjoinRoot.of f (frob_E r)) = algebraMap E L (frob_E r) := AdjoinRoot.lift_of _
    rw [h2, h3, h4] at h1
    exact h1
  · have h1 := hφ (AdjoinRoot.root f)
    have h2 : j (AdjoinRoot.root f) = y₀ := AdjoinRoot.lift_root _
    have h3 : φ₁ (AdjoinRoot.root f) = AdjoinRoot.root f := AdjoinRoot.lift_root hroot_eval
    rw [h2, h3, h2] at h1
    exact h1

/-- Any element `w : Lbar` fixed by all `Gal(Lbar / RatFunc Kbar)` and integral over
`Polynomial Kbar` lifts to a polynomial `g : Polynomial Kbar`, with degree bounded by `valOrd v`. -/
private lemma exists_poly_of_fixed_of_isIntegral
    {Kbar Lbar : Type*} [Field Kbar] [Field Lbar]
    [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e : ℕ) (he : 1 ≤ e)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (w : Lbar)
    (hfix : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ w = w)
    (hint : IsIntegral (Polynomial Kbar) w)
    (B : ℕ) (hval : w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v w) :
    ∃ g : Polynomial Kbar,
      algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) = w ∧
      g.natDegree ≤ B := by
  have hw_bot : w ∈ (⊥ : IntermediateField (RatFunc Kbar) Lbar) := by
    rw [← IsGalois.fixedField_top (F := RatFunc Kbar) (E := Lbar),
      IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hfix τ
  rw [IntermediateField.mem_bot] at hw_bot
  rcases hw_bot with ⟨r, hr⟩
  have hr_int : IsIntegral (Polynomial Kbar) r := by
    have hinj : Function.Injective (IsScalarTower.toAlgHom (Polynomial Kbar) (RatFunc Kbar) Lbar) :=
      (algebraMap (RatFunc Kbar) Lbar).injective
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial Kbar) (RatFunc Kbar) Lbar) hinj]
    simpa [hr] using hint
  obtain ⟨g, hg⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial Kbar)
    (K := RatFunc Kbar)).mp hr_int
  refine ⟨g, by rw [hg, hr], ?_⟩
  by_cases hg0 : g = 0
  · simp [hg0]
  · rcases hval with hw0 | hord
    · exfalso
      have h1 : algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g) = 0 := by
        rw [hg, hr, hw0]
      have h2 : algebraMap (Polynomial Kbar) (RatFunc Kbar) g = 0 :=
        (algebraMap (RatFunc Kbar) Lbar).injective (by simpa using h1)
      exact hg0 (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar) (by simpa using h2))
    · rw [← hr, ← hg, hpoly_val g hg0] at hord
      have hmul : e * g.natDegree ≤ e * B := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Every coefficient of `∏ i ∈ s, (X - C (a i))` is integral over `R` if each `a i` is. -/
private lemma isIntegral_coeff_prod_X_sub_C {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (s : Finset ι) (a : ι → A)
    (ha : ∀ i ∈ s, IsIntegral R (a i)) (k : ℕ) :
    IsIntegral R ((∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hax : IsIntegral R (a x) := ha x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, IsIntegral R (a i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    cases k with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub]
      exact (hax.mul (ih hs 0)).neg
    | succ k =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      exact (ih hs k).sub (hax.mul (ih hs (k + 1)))

/-- Valuation lower bound on every coefficient of `∏ i ∈ s, (X - C (a i))`. -/
private lemma valOrd_coeff_prod_X_sub_C {Lbar ι : Type*} [Field Lbar]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ)))
    (s : Finset ι) (a : ι → Lbar) (B : ℕ)
    (ha : ∀ i ∈ s, a i = 0 ∨ -(B : ℤ) ≤ valOrd v (a i)) (k : ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k = 0 ∨
      -((s.card * B : ℕ) : ℤ) ≤ valOrd v ((∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, zero_mul, Nat.cast_zero,
      neg_zero]
    split_ifs
    · right; rw [valOrd_one]
    · left; rfl
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hax := ha x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, a i = 0 ∨ -(B : ℤ) ≤ valOrd v (a i) :=
      fun i hi => ha i (Finset.mem_insert_of_mem hi)
    let Q := ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))
    have hprod_bound : ∀ j : ℕ, a x * Q.coeff j = 0 ∨
        -(((s.card + 1) * B : ℕ) : ℤ) ≤ valOrd v (a x * Q.coeff j) := by
      intro j
      rcases hax with hax0 | hax_v
      · left; simp [hax0]
      · rcases ih hs j with hqj0 | hqj_v
        · left; rw [hqj0, mul_zero]
        · by_cases hax_ne : a x = 0
          · left; simp [hax_ne]
          · by_cases hqj_ne : Q.coeff j = 0
            · left; simp [hqj_ne]
            · right
              rw [valOrd_mul v hax_ne hqj_ne]
              change -((s.card * B : ℕ) : ℤ) ≤ valOrd v (Q.coeff j) at hqj_v
              push_cast at hqj_v ⊢
              linarith
    cases k with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub]
      rcases hprod_bound 0 with h0 | hv
      · left; rw [h0, neg_zero]
      · right
        rw [valOrd_neg]
        exact hv
    | succ k =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      by_cases hres : Q.coeff k - a x * Q.coeff (k + 1) = 0
      · left; exact hres
      · right
        rw [sub_eq_add_neg] at hres ⊢
        have h1 : Q.coeff k ≠ 0 → -(((s.card + 1) * B : ℕ) : ℤ) ≤ valOrd v (Q.coeff k) := by
          intro hne
          rcases ih hs k with h0 | hv
          · exact absurd h0 hne
          · push_cast at hv ⊢; linarith
        have h2 : -(a x * Q.coeff (k + 1)) ≠ 0 →
            -(((s.card + 1) * B : ℕ) : ℤ) ≤ valOrd v (-(a x * Q.coeff (k + 1))) := by
          intro hne
          rcases hprod_bound (k + 1) with h0 | hv
          · exact absurd (by rw [h0, neg_zero]) hne
          · rw [valOrd_neg]; exact hv
        exact le_valOrd_add v h1 h2 hres

/-- Derivative of a finite product of linear factors `∏ i ∈ s, (X - C (a i))`. -/
private lemma derivative_prod_X_sub_C {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a : ι → R) :
    Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih, Finset.mul_sum,
      Finset.sum_insert hx, Finset.erase_insert hx]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hix : x ≠ i := fun h => hx (h ▸ hi)
    rw [Finset.erase_insert_of_ne hix, Finset.prod_insert (by simp [hx])]

/-- Evaluating the derivative of `∏ i ∈ s, (X - C (a i))` at `a i₀` (`i₀ ∈ s`). -/
private lemma eval_derivative_prod_X_sub_C {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a : ι → R) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)))).eval (a i₀) =
      ∏ j ∈ s.erase i₀, (a i₀ - a j) := by
  rw [derivative_prod_X_sub_C, Polynomial.eval_finsetSum,
    Finset.sum_eq_single i₀]
  · rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp
  · intro i hi hne
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hi₀⟩) (by simp)
  · intro h; exact absurd hi₀ h

/-- Pigeonhole primitive element construction: given `d ≥ 1` generators `y : Fin d → Lbar`
distinguished by `N = Gal(Lbar / Ebar)` with `Fintype.card N ≤ p` and `CharP Lbar p`,
there exist `c : Fin d → Fin (Fintype.card N)` such that `z = ∑ i, (c i : Lbar) * y i` has
trivial stabilizer in `N` (hence `τ ↦ τ z` is injective on `N`). -/
private lemma exists_primitive_elem_from_generators
    {Ebar Lbar : Type*} [Field Ebar] [Field Lbar] [Algebra Ebar Lbar]
    [Fintype (Lbar ≃ₐ[Ebar] Lbar)]
    (p d : ℕ) [CharP Lbar p] (hd : 1 ≤ d)
    (hm_le : Fintype.card (Lbar ≃ₐ[Ebar] Lbar) ≤ p)
    (y : Fin d → Lbar)
    (hgen : ∀ τ : Lbar ≃ₐ[Ebar] Lbar, (∀ i, τ (y i) = y i) → τ = 1) :
    ∃ c : Fin d → Fin (Fintype.card (Lbar ≃ₐ[Ebar] Lbar)),
      Function.Injective (fun τ : Lbar ≃ₐ[Ebar] Lbar =>
        τ (∑ i : Fin d, ((c i).val : Lbar) * y i)) := by
  classical
  set m := Fintype.card (Lbar ≃ₐ[Ebar] Lbar)
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcast_inj : Function.Injective (fun k : Fin m => (k.val : Lbar)) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hsub : ((b.val - a.val : ℕ) : Lbar) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt), hab, sub_self]
      have hdvd : p ∣ (b.val - a.val) := (CharP.cast_eq_zero_iff Lbar p _).mp hsub
      have hpos : 0 < b.val - a.val := by omega
      have hltp : b.val - a.val < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    · have hsub : ((a.val - b.val : ℕ) : Lbar) = 0 := by
        rw [Nat.cast_sub (le_of_lt hgt), hab, sub_self]
      have hdvd : p ∣ (a.val - b.val) := (CharP.cast_eq_zero_iff Lbar p _).mp hsub
      have hpos : 0 < a.val - b.val := by omega
      have hltp : a.val - b.val < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  let bad : (Lbar ≃ₐ[Ebar] Lbar) → Finset (Fin d → Fin m) := fun τ =>
    Finset.univ.filter (fun c : Fin d → Fin m =>
      τ (∑ i : Fin d, ((c i).val : Lbar) * y i) = ∑ i : Fin d, ((c i).val : Lbar) * y i)
  have hbad_card : ∀ τ : Lbar ≃ₐ[Ebar] Lbar, τ ≠ 1 → (bad τ).card ≤ m ^ (d - 1) := by
    intro τ hτ
    have hex : ∃ i₀ : Fin d, τ (y i₀) ≠ y i₀ := by
      by_contra hall
      push Not at hall
      exact hτ (hgen τ hall)
    rcases hex with ⟨i₀, hi₀⟩
    let proj : (Fin d → Fin m) → ({i : Fin d // i ≠ i₀} → Fin m) := fun c i => c i.1
    have hinj : Set.InjOn proj (bad τ : Set (Fin d → Fin m)) := by
      intro c₁ hc₁ c₂ hc₂ hproj
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      have hrest : ∀ i : Fin d, i ≠ i₀ → c₁ i = c₂ i := fun i hi =>
        congrFun hproj ⟨i, hi⟩
      have hlin : ∀ c : Fin d → Fin m,
          τ (∑ i : Fin d, ((c i).val : Lbar) * y i) = ∑ i : Fin d, ((c i).val : Lbar) * y i →
          ((c i₀).val : Lbar) * (τ (y i₀) - y i₀) =
            -(∑ i ∈ Finset.univ.erase i₀, ((c i).val : Lbar) * (τ (y i) - y i)) := by
        intro c hc
        have hsum : ∑ i : Fin d, ((c i).val : Lbar) * (τ (y i) - y i) = 0 := by
          have h1 : ∑ i : Fin d, ((c i).val : Lbar) * τ (y i) =
              ∑ i : Fin d, ((c i).val : Lbar) * y i := by
            simpa [map_sum, map_mul, map_natCast] using hc
          calc ∑ i : Fin d, ((c i).val : Lbar) * (τ (y i) - y i)
              = ∑ i : Fin d, (((c i).val : Lbar) * τ (y i) - ((c i).val : Lbar) * y i) := by
                apply Finset.sum_congr rfl; intro i _; ring
            _ = (∑ i : Fin d, ((c i).val : Lbar) * τ (y i)) -
                (∑ i : Fin d, ((c i).val : Lbar) * y i) := Finset.sum_sub_distrib _ _
            _ = 0 := sub_eq_zero.mpr h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      have heq1 := hlin c₁ hc₁.2
      have heq2 := hlin c₂ hc₂.2
      have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, ((c₁ i).val : Lbar) * (τ (y i) - y i) =
          ∑ i ∈ Finset.univ.erase i₀, ((c₂ i).val : Lbar) * (τ (y i) - y i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hrest i (Finset.ne_of_mem_erase hi)]
      have hi₀_mul : ((c₁ i₀).val : Lbar) * (τ (y i₀) - y i₀) =
          ((c₂ i₀).val : Lbar) * (τ (y i₀) - y i₀) := by
        rw [heq1, heq2, hsum_eq]
      have hi₀_eq : c₁ i₀ = c₂ i₀ :=
        hcast_inj (mul_right_cancel₀ (sub_ne_zero.mpr hi₀) hi₀_mul)
      funext i
      by_cases hi : i = i₀
      · rw [hi, hi₀_eq]
      · exact hrest i hi
    calc (bad τ).card
        = ((bad τ).image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({i : Fin d // i ≠ i₀} → Fin m) := Finset.card_le_univ _
      _ = m ^ (d - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_subtype_eq]
  let allBad : Finset (Fin d → Fin m) :=
    ((Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1).biUnion bad
  have hallBad_lt : allBad.card < Fintype.card (Fin d → Fin m) := by
    have h1 : allBad.card ≤
        ∑ τ ∈ (Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1, (bad τ).card :=
      Finset.card_biUnion_le
    have h2 : ∑ τ ∈ (Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1, (bad τ).card ≤
        (m - 1) * m ^ (d - 1) := by
      calc ∑ τ ∈ (Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1, (bad τ).card
          ≤ ∑ _τ ∈ (Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1, m ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro τ hτ
            exact hbad_card τ (Finset.ne_of_mem_erase hτ)
        _ = ((Finset.univ : Finset (Lbar ≃ₐ[Ebar] Lbar)).erase 1).card * m ^ (d - 1) := by
            simp
        _ = (m - 1) * m ^ (d - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h3 : (m - 1) * m ^ (d - 1) < m ^ d := by
      have hpow : m ^ d = m * m ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    calc allBad.card ≤ (m - 1) * m ^ (d - 1) := le_trans h1 h2
      _ < m ^ d := h3
      _ = Fintype.card (Fin d → Fin m) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hex_good : ∃ c : Fin d → Fin m, c ∉ allBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin d → Fin m)) ⊆ allBad := fun c _ => hall c
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ] at hcard
    omega
  rcases hex_good with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro τ₁ τ₂ hτ
  dsimp only at hτ
  have hfix : (τ₂⁻¹ * τ₁) (∑ i : Fin d, ((c i).val : Lbar) * y i) =
      ∑ i : Fin d, ((c i).val : Lbar) * y i := by
    change τ₂.symm (τ₁ _) = _
    rw [hτ, τ₂.symm_apply_apply]
  have h1 : τ₂⁻¹ * τ₁ = 1 := by
    by_contra hne
    apply hc
    rw [Finset.mem_biUnion]
    exact ⟨τ₂⁻¹ * τ₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩⟩
  exact (inv_mul_eq_one.mp h1).symm

/-- Lift a Galois-fixed polynomial `Q_L : Polynomial Lbar` with integral coefficients and
degree `< N_deg` to `Q : Polynomial (Polynomial Kbar)`, preserving the degree bound and
bounding the `X`-degree of every coefficient via `valOrd v`. -/
private lemma lift_poly_fixed_by_gal
    {Kbar Lbar : Type*} [Field Kbar] [Field Lbar]
    [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e : ℕ) (he : 1 ≤ e)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (Q_L : Polynomial Lbar) (N_deg B : ℕ)
    (hdeg : ∀ k ≥ N_deg, Q_L.coeff k = 0)
    (hfix : ∀ σ : Lbar ≃ₐ[RatFunc Kbar] Lbar, Q_L.map σ.toRingHom = Q_L)
    (hint : ∀ k, IsIntegral (Polynomial Kbar) (Q_L.coeff k))
    (hval : ∀ k, Q_L.coeff k = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (Q_L.coeff k)) :
    ∃ Q : Polynomial (Polynomial Kbar),
      Q.map (algebraMap (Polynomial Kbar) Lbar) = Q_L ∧
      (∀ k ≥ N_deg, Q.coeff k = 0) ∧
      (∀ k, (Q.coeff k).natDegree ≤ B) := by
  classical
  have hcoeff_fix : ∀ k (σ : Lbar ≃ₐ[RatFunc Kbar] Lbar), σ (Q_L.coeff k) = Q_L.coeff k := by
    intro k σ
    have h1 := congrArg (fun p : Polynomial Lbar => p.coeff k) (hfix σ)
    simpa [Polynomial.coeff_map] using h1
  have hlift : ∀ k : ℕ, ∃ g : Polynomial Kbar,
      algebraMap (Polynomial Kbar) Lbar g = Q_L.coeff k ∧ g.natDegree ≤ B := by
    intro k
    obtain ⟨g, hg_eq, hg_deg⟩ := exists_poly_of_fixed_of_isIntegral v e he hpoly_val
      (Q_L.coeff k) (hcoeff_fix k) (hint k) B (hval k)
    exact ⟨g, by rwa [IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar], hg_deg⟩
  choose g hg_eq hg_deg using hlift
  let Q : Polynomial (Polynomial Kbar) :=
    ∑ k ∈ Finset.range N_deg, Polynomial.C (g k) * Polynomial.X ^ k
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = if k < N_deg then g k else 0 := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have : k ≠ i := hik.symm
        simp [this]
      · intro hk_not
        exact absurd (Finset.mem_range.mpr hk) hk_not
    · apply Finset.sum_eq_zero
      intro i hi
      have hik : k ≠ i := by
        have := Finset.mem_range.mp hi
        omega
      simp [hik]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext k
    rw [Polynomial.coeff_map, hQ_coeff k]
    split_ifs with hk
    · exact hg_eq k
    · rw [map_zero, hdeg k (by omega)]
  · intro k hk
    rw [hQ_coeff k]
    have : ¬ k < N_deg := by omega
    simp [this]
  · intro k
    rw [hQ_coeff k]
    split_ifs
    · exact hg_deg k
    · simp

/-- Core Galois-primitive-element toolkit: given `z : Lbar` with injective `N`-orbit
(`m = |N|`), integral over `Kbar[X]` with `valOrd v (τ z) ≥ -(e * D)`, constructs:
- monic minimal polynomial `P ∈ Kbar[X][Z]` of degree `m` and `X`-degree `≤ m * D`,
- nonzero discriminant `Δ ∈ Kbar[X]` of degree `≤ m * (m - 1) * D`,
- divisibility `G(X, z) = 0 → P ∣ G` in `Kbar[X][Z]`,
- separability of `P(x₀, Z)` whenever `Δ.eval x₀ ≠ 0`,
- explicit Lagrange lift `U ∈ Kbar[X][Z]` of `Δ * w` for any integral `w : Lbar`. -/
private lemma exists_minpoly_disc_and_lagrange
    {Kbar Lbar : Type*} [Field Kbar] [Field Lbar]
    [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D : ℕ) (he : 1 ≤ e)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (z : Lbar)
    (hz_inj : Function.Injective (fun τ : Lbar ≃ₐ[RatFunc Kbar] Lbar => τ z))
    (hz_int : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, IsIntegral (Polynomial Kbar) (τ z))
    (hz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z)) :
    let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
    ∃ (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar),
      P.Monic ∧ P.natDegree = m ∧
      (∀ k, (P.coeff k).natDegree ≤ m * D) ∧
      P.map (algebraMap (Polynomial Kbar) Lbar) =
        ∏ τ : (Lbar ≃ₐ[RatFunc Kbar] Lbar), (Polynomial.X - Polynomial.C (τ z)) ∧
      Δ ≠ 0 ∧ Δ.natDegree ≤ m * (m - 1) * D ∧
      algebraMap (Polynomial Kbar) Lbar Δ =
        ∏ τ : (Lbar ≃ₐ[RatFunc Kbar] Lbar),
          (P.map (algebraMap (Polynomial Kbar) Lbar)).derivative.eval (τ z) ∧
      (∀ G : Polynomial (Polynomial Kbar),
        Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G) ∧
      (∀ x₀ : Kbar, Δ.eval x₀ ≠ 0 → (P.map (Polynomial.evalRingHom x₀)).Separable) ∧
      (∀ (w : Lbar) (B : ℕ), IsIntegral (Polynomial Kbar) w →
        (∀ τ : (Lbar ≃ₐ[RatFunc Kbar] Lbar), τ w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w)) →
        ∃ U : Polynomial (Polynomial Kbar),
          (∀ k ≥ m, U.coeff k = 0) ∧
          (∀ k, (U.coeff k).natDegree ≤ B + m * (m - 1) * D) ∧
          Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
            algebraMap (Polynomial Kbar) Lbar Δ * w) := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨1⟩
  have hinj_poly : Function.Injective (algebraMap (Polynomial Kbar) Lbar) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial Kbar) (RatFunc Kbar) Lbar]
    exact (algebraMap (RatFunc Kbar) Lbar).injective.comp
      (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar))
  -- Step 1: Construct `P_L = ∏ τ : N, (X - C (τ z))` and lift to `P : Polynomial (Polynomial Kbar)`.
  let P_L : Polynomial Lbar := ∏ τ : N, (Polynomial.X - Polynomial.C (τ z))
  have hPL_monic : P_L.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C (τ z))
  have hPL_deg : P_L.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C (τ z))]
    simp [m]
  have hPL_fix : ∀ σ : N, P_L.map σ.toRingHom = P_L := by
    intro σ
    simp only [P_L, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun τ => ?_)
    rfl
  have hPL_deg_coeff : ∀ k ≥ m + 1, P_L.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPL_int : ∀ k, IsIntegral (Polynomial Kbar) (P_L.coeff k) := fun k =>
    isIntegral_coeff_prod_X_sub_C Finset.univ (fun τ : N => τ z) (fun τ _ => hz_int τ) k
  have hPL_val : ∀ k, P_L.coeff k = 0 ∨ -((e * (m * D) : ℕ) : ℤ) ≤ valOrd v (P_L.coeff k) := by
    intro k
    have h := valOrd_coeff_prod_X_sub_C v Finset.univ (fun τ : N => τ z) (e * D)
      (fun τ _ => hz_val τ) k
    simpa only [Finset.card_univ, mul_left_comm, mul_assoc] using h
  obtain ⟨P, hP_map, hP_coeff0, hP_xdeg⟩ :=
    lift_poly_fixed_by_gal v e he hpoly_val P_L (m + 1) (m * D) hPL_deg_coeff hPL_fix hPL_int hPL_val
  have hP_deg : P.natDegree = m := by
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj_poly P
    rw [hP_map, hPL_deg] at h1
    exact h1.symm
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    apply hinj_poly
    rw [map_one, ← Polynomial.coeff_map, hP_map, ← hPL_deg]
    exact hPL_monic.leadingCoeff
  -- Step 2: Divisibility `eval z (G.map algebraMap) = 0 → P ∣ G`.
  have hP_dvd : ∀ G : Polynomial (Polynomial Kbar),
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G := by
    intro G hGz
    let G_L : Polynomial Lbar := G.map (algebraMap (Polynomial Kbar) Lbar)
    have hG_fix : ∀ τ : N, G_L.map τ.toRingHom = G_L := by
      intro τ
      rw [Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro g
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar]
      exact τ.commutes _
    have hG_roots : ∀ τ : N, (Polynomial.X - Polynomial.C (τ z)) ∣ G_L := by
      intro τ
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have h1 := congrArg τ hGz
      rw [map_zero] at h1
      change τ (Polynomial.eval z G_L) = 0 at h1
      have h2 : Polynomial.eval (τ z) (G_L.map τ.toRingHom) = τ (Polynomial.eval z G_L) :=
        Polynomial.eval_map_apply τ.toRingHom z
      rw [hG_fix τ] at h2
      rw [h2, h1]
    have hPL_dvd : P_L ∣ G_L := by
      apply Finset.prod_dvd_of_coprime
      · intro τ₁ _ τ₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hz_inj h))))
      · intro τ _
        exact hG_roots τ
    have hmodL : G_L %ₘ P_L = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hPL_monic).mpr hPL_dvd
    have hmod_map : (G %ₘ P).map (algebraMap (Polynomial Kbar) Lbar) = 0 := by
      rw [Polynomial.map_modByMonic _ hP_monic, hP_map]
      exact hmodL
    have hmod0 : G %ₘ P = 0 := by
      apply Polynomial.ext
      intro k
      apply hinj_poly
      rw [Polynomial.coeff_zero, map_zero, ← Polynomial.coeff_map, hmod_map, Polynomial.coeff_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mp hmod0
  -- Step 3: Discriminant `Δ_L = ∏ τ : N, P_L.derivative.eval (τ z)` and lift to `Δ : Polynomial Kbar`.
  have hderiv_eq : ∀ τ : N,
      P_L.derivative.eval (τ z) = ∏ σ ∈ Finset.univ.erase τ, (τ z - σ z) := fun τ =>
    eval_derivative_prod_X_sub_C Finset.univ (fun η : N => η z) (Finset.mem_univ τ)
  have hderiv_ne : ∀ τ : N, P_L.derivative.eval (τ z) ≠ 0 := by
    intro τ
    rw [hderiv_eq τ]
    apply Finset.prod_ne_zero_iff.mpr
    intro σ hσ
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hσ).symm (hz_inj h))
  have hderiv_int : ∀ τ : N, IsIntegral (Polynomial Kbar) (P_L.derivative.eval (τ z)) := by
    intro τ
    rw [hderiv_eq τ]
    exact IsIntegral.prod _ (fun σ _ => (hz_int τ).sub (hz_int σ))
  have hderiv_val : ∀ τ : N,
      -((e * ((m - 1) * D) : ℕ) : ℤ) ≤ valOrd v (P_L.derivative.eval (τ z)) := by
    intro τ
    rw [hderiv_eq τ, valOrd_prod v _ _ (fun σ hσ =>
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hσ).symm (hz_inj h)))]
    have hterm : ∀ σ ∈ Finset.univ.erase τ, -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z - σ z) := by
      intro σ hσ
      have hne : τ z - σ z ≠ 0 :=
        sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hσ).symm (hz_inj h))
      rw [sub_eq_add_neg] at hne ⊢
      refine le_valOrd_add v ?_ ?_ hne
      · intro h1
        exact (hz_val τ).resolve_left h1
      · intro h1
        rw [valOrd_neg]
        exact (hz_val σ).resolve_left (fun h => h1 (by rw [h, neg_zero]))
    calc -((e * ((m - 1) * D) : ℕ) : ℤ)
        = ∑ _σ ∈ Finset.univ.erase τ, -((e * D : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
          simp only [nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ σ ∈ Finset.univ.erase τ, valOrd v (τ z - σ z) := Finset.sum_le_sum hterm
  have hderiv_conj : ∀ (η τ : N),
      η (P_L.derivative.eval (τ z)) = P_L.derivative.eval ((η * τ) z) := by
    intro η τ
    have h1 := Polynomial.eval_map_apply η.toRingHom (τ z) (p := P_L.derivative)
    rw [← Polynomial.derivative_map, hPL_fix η] at h1
    exact h1.symm
  let Δ_L : Lbar := ∏ τ : N, P_L.derivative.eval (τ z)
  have hΔL_ne : Δ_L ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun τ _ => hderiv_ne τ)
  have hΔL_fix : ∀ η : N, η Δ_L = Δ_L := by
    intro η
    simp only [Δ_L, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft η) _ _ (fun τ => ?_)
    exact hderiv_conj η τ
  have hΔL_int : IsIntegral (Polynomial Kbar) Δ_L :=
    IsIntegral.prod _ (fun τ _ => hderiv_int τ)
  have hΔL_val : -((e * (m * (m - 1) * D) : ℕ) : ℤ) ≤ valOrd v Δ_L := by
    rw [valOrd_prod v _ _ (fun τ _ => hderiv_ne τ)]
    calc -((e * (m * (m - 1) * D) : ℕ) : ℤ)
        = ∑ _τ : N, -((e * ((m - 1) * D) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ τ : N, valOrd v (P_L.derivative.eval (τ z)) :=
          Finset.sum_le_sum (fun τ _ => hderiv_val τ)
  obtain ⟨Δ, hΔ_eq, hΔ_deg⟩ :=
    exists_poly_of_fixed_of_isIntegral v e he hpoly_val Δ_L hΔL_fix hΔL_int (m * (m - 1) * D)
      (Or.inr hΔL_val)
  have hΔ_eq' : algebraMap (Polynomial Kbar) Lbar Δ = Δ_L := by
    rwa [IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar]
  have hΔ_ne : Δ ≠ 0 := fun h0 => hΔL_ne (by rw [← hΔ_eq', h0, map_zero])
  -- Step 4: Separability of `P(x₀, Z)` whenever `Δ.eval x₀ ≠ 0` via `H_L(T) = ∏ (T - P'(τ z))`.
  have hP_sep : ∀ x₀ : Kbar, Δ.eval x₀ ≠ 0 → (P.map (Polynomial.evalRingHom x₀)).Separable := by
    let H_L : Polynomial Lbar :=
      ∏ τ : N, (Polynomial.X - Polynomial.C (P_L.derivative.eval (τ z)))
    have hHL_deg : H_L.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C _)]
      simp [m]
    have hHL_fix : ∀ η : N, H_L.map η.toRingHom = H_L := by
      intro η
      simp only [H_L, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Fintype.prod_equiv (Equiv.mulLeft η) _ _ (fun τ => ?_)
      change Polynomial.X - Polynomial.C (η (P_L.derivative.eval (τ z))) = _
      rw [hderiv_conj η τ]
      rfl
    have hHL_int : ∀ k, IsIntegral (Polynomial Kbar) (H_L.coeff k) := fun k =>
      isIntegral_coeff_prod_X_sub_C Finset.univ (fun τ : N => P_L.derivative.eval (τ z))
        (fun τ _ => hderiv_int τ) k
    have hHL_val : ∀ k, H_L.coeff k = 0 ∨
        -((e * (m * ((m - 1) * D)) : ℕ) : ℤ) ≤ valOrd v (H_L.coeff k) := by
      intro k
      have h := valOrd_coeff_prod_X_sub_C v Finset.univ (fun τ : N => P_L.derivative.eval (τ z))
        (e * ((m - 1) * D)) (fun τ _ => Or.inr (hderiv_val τ)) k
      simpa only [Finset.card_univ, mul_left_comm, mul_assoc] using h
    obtain ⟨H, hH_map, _, _⟩ :=
      lift_poly_fixed_by_gal v e he hpoly_val H_L (m + 1) (m * ((m - 1) * D))
        (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)) hHL_fix hHL_int hHL_val
    have hH_coeff0 : H.coeff 0 = (-1 : Polynomial Kbar) ^ m * Δ := by
      apply hinj_poly
      rw [← Polynomial.coeff_map, hH_map, map_mul, map_pow, map_neg, map_one, hΔ_eq']
      have hev0 : H_L.coeff 0 = H_L.eval 0 := Polynomial.coeff_zero_eq_eval_zero H_L
      rw [hev0]
      simp only [H_L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub]
      calc ∏ τ : N, -(P_L.derivative.eval (τ z))
          = ∏ τ : N, (-1 : Lbar) * P_L.derivative.eval (τ z) := by
            apply Finset.prod_congr rfl; intro τ _; ring
        _ = (∏ _τ : N, (-1 : Lbar)) * ∏ τ : N, P_L.derivative.eval (τ z) := Finset.prod_mul_distrib
        _ = (-1 : Lbar) ^ m * Δ_L := by rw [Finset.prod_const, Finset.card_univ]
    have hP_dvd_comp : P ∣ H.comp P.derivative := by
      apply hP_dvd
      rw [Polynomial.map_comp, hH_map, ← Polynomial.derivative_map, hP_map,
        Polynomial.eval_comp, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : N)) (by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        change P_L.derivative.eval z - P_L.derivative.eval z = 0
        exact sub_self _)
    rcases hP_dvd_comp with ⟨Q, hQ⟩
    have hH_decomp : H.comp P.derivative =
        P.derivative * (H.divX.comp P.derivative) + Polynomial.C ((-1 : Polynomial Kbar) ^ m * Δ) := by
      have h1 := congrArg (fun p : Polynomial (Polynomial Kbar) => p.comp P.derivative)
        (Polynomial.X_mul_divX_add H)
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
        hH_coeff0] at h1
      exact h1.symm
    intro x₀ hΔx₀
    let ev : Polynomial Kbar →+* Kbar := Polynomial.evalRingHom x₀
    let Px : Polynomial Kbar := P.map ev
    let Qx : Polynomial Kbar := Q.map ev
    let Cx : Polynomial Kbar := (H.divX.comp P.derivative).map ev
    have hbez : Px * Qx = Px.derivative * Cx + Polynomial.C ((-1 : Kbar) ^ m * Δ.eval x₀) := by
      have h1 := congrArg (Polynomial.map ev) (hQ.symm.trans hH_decomp)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
        ← Polynomial.derivative_map] at h1
      simpa only [Px, Qx, Cx, ev, Polynomial.coe_evalRingHom, map_mul, map_pow, map_neg,
        map_one] using h1
    have hc_ne : (-1 : Kbar) ^ m * Δ.eval x₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hΔx₀
    refine ⟨Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) * Qx,
      -(Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) * Cx), ?_⟩
    have hsub : Px * Qx - Px.derivative * Cx = Polynomial.C ((-1 : Kbar) ^ m * Δ.eval x₀) :=
      sub_eq_of_eq_add' hbez
    calc (Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) * Qx) * Px +
          -(Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) * Cx) * Px.derivative
        = Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) * (Px * Qx - Px.derivative * Cx) := by
          ring
      _ = Polynomial.C (((-1 : Kbar) ^ m * Δ.eval x₀)⁻¹) *
            Polynomial.C ((-1 : Kbar) ^ m * Δ.eval x₀) := by rw [hsub]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]
  -- Step 5: Lagrange lift for any integral `w : Lbar`.
  have hLagrange : ∀ (w : Lbar) (B : ℕ), IsIntegral (Polynomial Kbar) w →
      (∀ τ : N, τ w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w)) →
      ∃ U : Polynomial (Polynomial Kbar),
        (∀ k ≥ m, U.coeff k = 0) ∧
        (∀ k, (U.coeff k).natDegree ≤ B + m * (m - 1) * D) ∧
        Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
          algebraMap (Polynomial Kbar) Lbar Δ * w := by
    intro w B hw_int hw_val
    have hw_conj_int : ∀ τ : N, IsIntegral (Polynomial Kbar) (τ w) := by
      intro τ
      exact hw_int.map (τ.restrictScalars (Polynomial Kbar))
    let coeffProd : N → Lbar := fun τ =>
      τ w * ∏ σ ∈ Finset.univ.erase τ, P_L.derivative.eval (σ z)
    let facPoly : N → Polynomial Lbar := fun τ =>
      ∏ ρ ∈ Finset.univ.erase τ, (Polynomial.X - Polynomial.C (ρ z))
    let U_L : Polynomial Lbar := ∑ τ : N, Polynomial.C (coeffProd τ) * facPoly τ
    have hfac_deg : ∀ τ : N, (facPoly τ).natDegree = m - 1 := by
      intro τ
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun ρ _ => Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ τ), m]
    have hUL_deg : ∀ k ≥ m, U_L.coeff k = 0 := by
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro τ _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfac_deg τ]; omega),
        mul_zero]
    have hUL_fix : ∀ η : N, U_L.map η.toRingHom = U_L := by
      intro η
      simp only [U_L, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
      refine Fintype.sum_equiv (Equiv.mulLeft η) _ _ (fun τ => ?_)
      congr 1
      · congr 1
        simp only [coeffProd, map_mul, map_prod]
        congr 1
        refine Finset.prod_equiv (Equiv.mulLeft η) (fun σ => ?_) (fun σ _ => hderiv_conj η σ)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h he => h (mul_left_cancel he), fun h he => h (congrArg (η * ·) he)⟩
      · simp only [facPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        refine Finset.prod_equiv (Equiv.mulLeft η) (fun ρ => ?_) (fun ρ _ => rfl)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h he => h (mul_left_cancel he), fun h he => h (congrArg (η * ·) he)⟩
    have hUL_int : ∀ k, IsIntegral (Polynomial Kbar) (U_L.coeff k) := by
      intro k
      rw [Polynomial.finsetSum_coeff]
      apply IsIntegral.sum
      intro τ _
      rw [Polynomial.coeff_C_mul]
      refine ((hw_conj_int τ).mul (IsIntegral.prod _ (fun σ _ => hderiv_int σ))).mul ?_
      exact isIntegral_coeff_prod_X_sub_C _ _ (fun ρ _ => hz_int ρ) k
    have hUL_val : ∀ k, U_L.coeff k = 0 ∨
        -((e * (B + m * (m - 1) * D) : ℕ) : ℤ) ≤ valOrd v (U_L.coeff k) := by
      intro k
      by_cases h0 : U_L.coeff k = 0
      · exact Or.inl h0
      · right
        rw [Polynomial.finsetSum_coeff] at h0 ⊢
        apply le_valOrd_sum v _ _ _ h0
        intro τ _ hterm_ne
        rw [Polynomial.coeff_C_mul] at hterm_ne ⊢
        have hc_ne : coeffProd τ ≠ 0 := left_ne_zero_of_mul hterm_ne
        have hf_ne : (facPoly τ).coeff k ≠ 0 := right_ne_zero_of_mul hterm_ne
        have hτw_ne : τ w ≠ 0 := left_ne_zero_of_mul hc_ne
        have hprod_ne : (∏ σ ∈ Finset.univ.erase τ, P_L.derivative.eval (σ z)) ≠ 0 :=
          right_ne_zero_of_mul hc_ne
        rw [valOrd_mul v hc_ne hf_ne, valOrd_mul v hτw_ne hprod_ne,
          valOrd_prod v _ _ (fun σ _ => hderiv_ne σ)]
        have hw_v : -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w) :=
          (hw_val τ).resolve_left hτw_ne
        have hprod_v : -((e * ((m - 1) * ((m - 1) * D)) : ℕ) : ℤ) ≤
            ∑ σ ∈ Finset.univ.erase τ, valOrd v (P_L.derivative.eval (σ z)) := by
          calc -((e * ((m - 1) * ((m - 1) * D)) : ℕ) : ℤ)
              = ∑ _σ ∈ Finset.univ.erase τ, -((e * ((m - 1) * D) : ℕ) : ℤ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
                simp only [nsmul_eq_mul]
                push_cast
                ring
            _ ≤ ∑ σ ∈ Finset.univ.erase τ, valOrd v (P_L.derivative.eval (σ z)) :=
                Finset.sum_le_sum (fun σ _ => hderiv_val σ)
        have hfac_v : -((e * ((m - 1) * D) : ℕ) : ℤ) ≤ valOrd v ((facPoly τ).coeff k) := by
          have h := (valOrd_coeff_prod_X_sub_C v (Finset.univ.erase τ) (fun ρ : N => ρ z)
            (e * D) (fun ρ _ => hz_val ρ) k).resolve_left hf_ne
          rw [Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ] at h
          have heq : (m - 1) * (e * D) = e * ((m - 1) * D) := by ring
          rwa [heq] at h
        have hsum_eq : e * (B + m * (m - 1) * D) =
            e * B + e * ((m - 1) * ((m - 1) * D)) + e * ((m - 1) * D) := by
          have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
          calc e * (B + m * (m - 1) * D)
              = e * (B + ((m - 1) + 1) * (m - 1) * D) := by rw [hm1]
            _ = e * B + e * ((m - 1) * ((m - 1) * D)) + e * ((m - 1) * D) := by ring
        rw [hsum_eq]
        push_cast at hw_v hprod_v hfac_v ⊢
        linarith
    obtain ⟨U, hU_map, hU_deg, hU_xdeg⟩ :=
      lift_poly_fixed_by_gal v e he hpoly_val U_L m (B + m * (m - 1) * D)
        hUL_deg hUL_fix hUL_int hUL_val
    refine ⟨U, hU_deg, hU_xdeg, ?_⟩
    rw [hU_map, hΔ_eq']
    simp only [U_L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single (1 : N)]
    · have hfac1 : (facPoly 1).eval z = P_L.derivative.eval ((1 : N) z) := by
        simp only [facPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [hderiv_eq 1]
        rfl
      rw [hfac1]
      change (w * ∏ σ ∈ Finset.univ.erase (1 : N), P_L.derivative.eval (σ z)) *
          P_L.derivative.eval ((1 : N) z) = Δ_L * w
      have hmul : (∏ σ ∈ Finset.univ.erase (1 : N), P_L.derivative.eval (σ z)) *
          P_L.derivative.eval ((1 : N) z) = Δ_L := by
        rw [mul_comm]
        exact Finset.mul_prod_erase Finset.univ
          (fun σ : N => P_L.derivative.eval (σ z)) (Finset.mem_univ (1 : N))
      rw [mul_assoc, hmul, mul_comm]
    · intro τ _ hτ1
      have hfac0 : (facPoly τ).eval z = 0 := by
        simp only [facPoly, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hτ1.symm, Finset.mem_univ (1 : N)⟩)
          (by
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            change z - z = 0
            exact sub_self _)
      rw [hfac0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (1 : N)) h
  have hΔ_eq'' : algebraMap (Polynomial Kbar) Lbar Δ =
      ∏ τ : N, (P.map (algebraMap (Polynomial Kbar) Lbar)).derivative.eval (τ z) := by
    rw [hΔ_eq', hP_map]
  exact ⟨P, Δ, hP_monic, hP_deg, hP_xdeg, hP_map, hΔ_ne, hΔ_deg, hΔ_eq'', hP_dvd, hP_sep, hLagrange⟩

/-
## Section 5: Zero-Riemann-Roch Bombieri Upper Bound on Frobenius Cosets
-/

/-- Freshman's dream for finite sums in characteristic `p`. -/
private lemma sum_pow_char {R ι : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (Fact.out (p := p.Prime)).ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

/-- Helper: given a `Kbar`-subspace `V_r` spanned by `{X^i * z^j : i ≤ r, j < m}`,
package its linear independence, dimension `m * (r + 1)`, polynomial representation,
power basis of `Lbar / RatFunc Kbar`, and two-sided valuation bound on `V_r \ {0}`. -/
private lemma powerBasis_and_Vr_properties
    {Kbar Lbar : Type*} [Field Kbar] [Field Lbar]
    [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar] [Algebra Kbar Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [IsScalarTower Kbar (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D : ℕ)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (z : Lbar)
    (hz_inj : Function.Injective (fun τ : Lbar ≃ₐ[RatFunc Kbar] Lbar => τ z))
    (hz_int : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, IsIntegral (Polynomial Kbar) (τ z))
    (hz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z)) :
    let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
    let gen : ∀ r : ℕ, Fin (r + 1) × Fin m → Lbar := fun _ ij =>
      algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)
    (∃ pb : PowerBasis (RatFunc Kbar) Lbar, pb.gen = z ∧ pb.dim = m) ∧
    (∀ r : ℕ, LinearIndependent Kbar (gen r)) ∧
    (∀ r : ℕ, Module.finrank Kbar (Submodule.span Kbar (Set.range (gen r))) = m * (r + 1)) ∧
    (∀ (r : ℕ) (G : Polynomial (Polynomial Kbar)),
      (∀ k ≥ m, G.coeff k = 0) → (∀ k, (G.coeff k).natDegree ≤ r) →
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) ∈
        Submodule.span Kbar (Set.range (gen r))) ∧
    (∀ (r : ℕ) (x : Lbar), x ∈ Submodule.span Kbar (Set.range (gen r)) →
      ∃ G : Polynomial (Polynomial Kbar),
        (∀ k ≥ m, G.coeff k = 0) ∧ (∀ k, (G.coeff k).natDegree ≤ r) ∧
        Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = x) ∧
    (∀ (r : ℕ) (G : Polynomial (Polynomial Kbar)),
      (∀ k ≥ m, G.coeff k = 0) → (∀ k, (G.coeff k).natDegree ≤ r) →
      ∀ (τ : Lbar ≃ₐ[RatFunc Kbar] Lbar),
        τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) = 0 ∨
          -((e * (r + (m - 1) * D) : ℕ) : ℤ) ≤
            valOrd v (τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))))) ∧
    (∀ (r : ℕ) (x : Lbar), x ∈ Submodule.span Kbar (Set.range (gen r)) → x ≠ 0 →
      -((e * (r + (m - 1) * D) : ℕ) : ℤ) ≤ valOrd v x ∧
        valOrd v x ≤ (((m - 1) * e * (r + (m - 1) * D) : ℕ) : ℤ)) := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_finrank : m = Module.finrank (RatFunc Kbar) Lbar := by
    have h := IsGalois.card_aut_eq_finrank (RatFunc Kbar) Lbar
    rwa [Nat.card_eq_fintype_card] at h
  have hC_eq : ∀ c : Kbar,
      algebraMap Kbar Lbar c = algebraMap (Polynomial Kbar) Lbar (Polynomial.C c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Lbar,
      IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
      IsScalarTower.algebraMap_apply Kbar (Polynomial Kbar) (RatFunc Kbar)]
    rfl
  let P_L : Polynomial Lbar := ∏ τ : N, (Polynomial.X - Polynomial.C (τ z))
  have hPL_deg : P_L.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C _)]
    simp [m]
  -- Linear independence of `1, z, ..., z^(m-1)` over `RatFunc Kbar`.
  have hz_li : LinearIndependent (RatFunc Kbar) (fun j : Fin m => z ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let G_L : Polynomial Lbar :=
      ∑ j : Fin m, Polynomial.C (algebraMap (RatFunc Kbar) Lbar (g j)) * Polynomial.X ^ (j : ℕ)
    have hGL_coeff : ∀ k : ℕ, G_L.coeff k =
        if hk : k < m then algebraMap (RatFunc Kbar) Lbar (g ⟨k, hk⟩) else 0 := by
      intro k
      simp only [G_L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hk
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
        · simp
        · intro j _ hne
          have hne' : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · apply Finset.sum_eq_zero
        intro j _
        have hne' : k ≠ (j : ℕ) := by omega
        simp [hne']
    have hGL_fix : ∀ τ : N, G_L.map τ.toRingHom = G_L := by
      intro τ
      ext k
      rw [Polynomial.coeff_map, hGL_coeff k]
      split_ifs with hk
      · exact τ.commutes _
      · exact map_zero _
    have hGL_z : G_L.eval z = 0 := by
      simp only [G_L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simpa [Algebra.smul_def] using hg
    have hPL_dvd : P_L ∣ G_L := by
      apply Finset.prod_dvd_of_coprime
      · intro τ₁ _ τ₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hz_inj h))))
      · intro τ _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have h1 := Polynomial.eval_map_apply τ.toRingHom z (p := G_L)
        rw [hGL_fix τ, hGL_z, map_zero] at h1
        exact h1
    have hGL_zero : G_L = 0 := by
      by_contra hne
      have hle : P_L.natDegree ≤ G_L.natDegree := Polynomial.natDegree_le_of_dvd hPL_dvd hne
      have hlt : G_L.natDegree < m := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [hGL_coeff k]
        have : ¬ k < m := by omega
        simp [this]
      omega
    intro j
    apply (algebraMap (RatFunc Kbar) Lbar).injective
    rw [map_zero]
    have hj := congrArg (fun p : Polynomial Lbar => p.coeff (j : ℕ)) hGL_zero
    rw [hGL_coeff (j : ℕ), dif_pos j.isLt, Polynomial.coeff_zero] at hj
    exact hj
  -- Construct `PowerBasis (RatFunc Kbar) Lbar`.
  have hpb : ∃ pb : PowerBasis (RatFunc Kbar) Lbar, pb.gen = z ∧ pb.dim = m := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let b : Module.Basis (Fin m) (RatFunc Kbar) Lbar :=
      basisOfLinearIndependentOfCardEqFinrank hz_li (by rw [Fintype.card_fin, hcard_finrank])
    refine ⟨⟨z, m, b, fun i => ?_⟩, rfl, rfl⟩
    simp [b]
  -- Linear independence of `gen r` over `Kbar`.
  let gen : ∀ r : ℕ, Fin (r + 1) × Fin m → Lbar := fun _ ij =>
    algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)
  have hgen_li : ∀ r : ℕ, LinearIndependent Kbar (gen r) := by
    intro r
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let polyJ : Fin m → Polynomial Kbar := fun j =>
      ∑ i : Fin (r + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ (i : ℕ)
    have hsumE : ∑ j : Fin m, algebraMap (Polynomial Kbar) (RatFunc Kbar) (polyJ j) • z ^ (j : ℕ) = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar]
      simp only [polyJ, map_sum, map_mul, Finset.sum_mul, gen]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, hC_eq, mul_assoc]
    have hpolyJ0 : ∀ j : Fin m, polyJ j = 0 := by
      intro j
      have hr0 : algebraMap (Polynomial Kbar) (RatFunc Kbar) (polyJ j) = 0 :=
        (Fintype.linearIndependent_iff.mp hz_li) _ hsumE j
      exact IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar) (by simpa using hr0)
    intro ij
    have h1 := congrArg (fun p : Polynomial Kbar => p.coeff (ij.1 : ℕ)) (hpolyJ0 ij.2)
    simp only [polyJ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single ij.1] at h1
    · simpa using h1
    · intro i _ hne
      have hne' : (ij.1 : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfinrank : ∀ r : ℕ, Module.finrank Kbar (Submodule.span Kbar (Set.range (gen r))) = m * (r + 1) := by
    intro r
    rw [finrank_span_eq_card (hgen_li r), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  -- Forward and backward polynomial representation for `V_r`.
  have hmem_of_poly : ∀ (r : ℕ) (G : Polynomial (Polynomial Kbar)),
      (∀ k ≥ m, G.coeff k = 0) → (∀ k, (G.coeff k).natDegree ≤ r) →
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) ∈
        Submodule.span Kbar (Set.range (gen r)) := by
    intro r G hG_deg hG_xdeg
    have hG_eq : G = ∑ j : Fin m, Polynomial.C (G.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < m
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
        · simp
        · intro j _ hne
          have hne' : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, hG_deg k (by omega)]
        intro j _
        have hne' : k ≠ (j : ℕ) := by omega
        simp [hne']
    rw [hG_eq, Polynomial.map_sum, Polynomial.eval_finsetSum]
    apply Submodule.sum_mem
    intro j _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hg_eq : G.coeff (j : ℕ) =
        ∑ i : Fin (r + 1), Polynomial.C ((G.coeff (j : ℕ)).coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) := by
      conv_lhs =>
        rw [Polynomial.as_sum_range' (G.coeff (j : ℕ)) (r + 1) (Nat.lt_succ_of_le (hG_xdeg _))]
      rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((G.coeff (j : ℕ)).coeff i) * Polynomial.X ^ i)]
      apply Finset.sum_congr rfl
      intro i _
      exact (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hg_eq, map_sum, Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [map_mul, ← hC_eq, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hpoly_of_mem : ∀ (r : ℕ) (x : Lbar), x ∈ Submodule.span Kbar (Set.range (gen r)) →
      ∃ G : Polynomial (Polynomial Kbar),
        (∀ k ≥ m, G.coeff k = 0) ∧ (∀ k, (G.coeff k).natDegree ≤ r) ∧
        Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = x := by
    intro r x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    let G : Polynomial (Polynomial Kbar) :=
      ∑ j : Fin m,
        Polynomial.C (∑ i : Fin (r + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ (i : ℕ)) *
          Polynomial.X ^ (j : ℕ)
    have hG_coeff : ∀ k : ℕ, G.coeff k =
        if hk : k < m then
          ∑ i : Fin (r + 1), Polynomial.C (c (i, ⟨k, hk⟩)) * Polynomial.X ^ (i : ℕ)
        else 0 := by
      intro k
      simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hk
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
        · simp
        · intro j _ hne
          have hne' : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · apply Finset.sum_eq_zero
        intro j _
        have hne' : k ≠ (j : ℕ) := by omega
        simp [hne']
    refine ⟨G, ?_, ?_, ?_⟩
    · intro k hk
      rw [hG_coeff k, dif_neg (by omega)]
    · intro k
      rw [hG_coeff k]
      split_ifs with hk
      · apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        calc (Polynomial.C (c (i, ⟨k, hk⟩)) * Polynomial.X ^ (i : ℕ)).natDegree
            ≤ (Polynomial.C (c (i, ⟨k, hk⟩))).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (i : ℕ) := by simp
          _ ≤ r := by omega
      · simp
    · simp only [G, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [← hC_eq, mul_assoc, ← Algebra.smul_def]
  -- Lower bound on `valOrd v (τ (G(X, z)))` for all `τ : N`.
  have hval_lower_conj : ∀ (r : ℕ) (G : Polynomial (Polynomial Kbar)),
      (∀ k ≥ m, G.coeff k = 0) → (∀ k, (G.coeff k).natDegree ≤ r) →
      ∀ (τ : N),
        τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) = 0 ∨
          -((e * (r + (m - 1) * D) : ℕ) : ℤ) ≤
            valOrd v (τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)))) := by
    intro r G hG_deg hG_xdeg τ
    by_cases h0 : τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) = 0
    · exact Or.inl h0
    · right
      have hG_eq : G = ∑ j : Fin m, Polynomial.C (G.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k < m
        · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
          · simp
          · intro j _ hne
            have hne' : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero, hG_deg k (by omega)]
          intro j _
          have hne' : k ≠ (j : ℕ) := by omega
          simp [hne']
      have hτ_eval : τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) =
          ∑ j : Fin m, algebraMap (Polynomial Kbar) Lbar (G.coeff (j : ℕ)) * (τ z) ^ (j : ℕ) := by
        conv_lhs => rw [hG_eq]
        rw [Polynomial.map_sum, Polynomial.eval_finsetSum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_mul, map_pow, IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
          τ.commutes]
      rw [hτ_eval] at h0 ⊢
      apply le_valOrd_sum v _ _ _ h0
      intro j _ hj_ne
      have hg_ne : G.coeff (j : ℕ) ≠ 0 := fun hg0 => hj_ne (by simp [hg0])
      have hg_map_ne : algebraMap (Polynomial Kbar) Lbar (G.coeff (j : ℕ)) ≠ 0 :=
        left_ne_zero_of_mul hj_ne
      have hzpow_ne : (τ z) ^ (j : ℕ) ≠ 0 := right_ne_zero_of_mul hj_ne
      rw [valOrd_mul v hg_map_ne hzpow_ne,
        IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
        hpoly_val (G.coeff (j : ℕ)) hg_ne]
      have hdeg_le : (G.coeff (j : ℕ)).natDegree ≤ r := hG_xdeg (j : ℕ)
      have hzpow_ord : -((e * ((m - 1) * D) : ℕ) : ℤ) ≤ valOrd v ((τ z) ^ (j : ℕ)) := by
        cases hj0 : (j : ℕ) with
        | zero =>
          rw [pow_zero, valOrd_one]
          omega
        | succ j' =>
          have hτz_ne : τ z ≠ 0 := fun h => hzpow_ne (by rw [hj0, h, zero_pow (Nat.succ_ne_zero _)])
          rw [valOrd_pow v hτz_ne (j' + 1)]
          have hv := (hz_val τ).resolve_left hτz_ne
          have hj_le : j' + 1 ≤ m - 1 := by omega
          have hmul_le : (j' + 1) * (e * D) ≤ (m - 1) * (e * D) :=
            Nat.mul_le_mul_right _ hj_le
          have hmul_eq : (m - 1) * (e * D) = e * ((m - 1) * D) := by ring
          push_cast at hv ⊢
          nlinarith
      have hdeg_mul : e * (G.coeff (j : ℕ)).natDegree ≤ e * r := Nat.mul_le_mul_left e hdeg_le
      push_cast at hzpow_ord ⊢
      nlinarith
  -- Two-sided valuation bound on `V_r \ {0}` via `Algebra.norm_eq_prod_automorphisms`.
  have hval_two_sided : ∀ (r : ℕ) (x : Lbar), x ∈ Submodule.span Kbar (Set.range (gen r)) → x ≠ 0 →
      -((e * (r + (m - 1) * D) : ℕ) : ℤ) ≤ valOrd v x ∧
        valOrd v x ≤ (((m - 1) * e * (r + (m - 1) * D) : ℕ) : ℤ) := by
    intro r x hx hx0
    obtain ⟨G, hG_deg, hG_xdeg, rfl⟩ := hpoly_of_mem r x hx
    have hlow_all : ∀ τ : N,
        -((e * (r + (m - 1) * D) : ℕ) : ℤ) ≤
          valOrd v (τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)))) := by
      intro τ
      have hτ_ne : τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) ≠ 0 :=
        (map_ne_zero_iff τ τ.injective).mpr hx0
      exact (hval_lower_conj r G hG_deg hG_xdeg τ).resolve_left hτ_ne
    refine ⟨?_, ?_⟩
    · exact hlow_all 1
    · -- `Norm(x)` is a nonzero polynomial in `Kbar[X]`, so `valOrd v (Norm x) ≤ 0`.
      set y := Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))
      have hy_int : IsIntegral (Polynomial Kbar) y := by
        rw [show y = Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) from rfl,
          Polynomial.eval_eq_sum_range]
        apply IsIntegral.sum
        intro k _
        rw [Polynomial.coeff_map]
        exact isIntegral_algebraMap.mul ((hz_int 1).pow k)
      have hnorm_eq : algebraMap (RatFunc Kbar) Lbar (Algebra.norm (RatFunc Kbar) y) =
          ∏ τ : N, τ y := by
        convert Algebra.norm_eq_prod_automorphisms (RatFunc Kbar) y
      have hnorm_fix : ∀ σ : N, σ (∏ τ : N, τ y) = ∏ τ : N, τ y := by
        intro σ
        rw [← hnorm_eq]
        exact σ.commutes _
      have hnorm_int : IsIntegral (Polynomial Kbar) (∏ τ : N, τ y) :=
        IsIntegral.prod _ (fun τ _ => hy_int.map (τ.restrictScalars (Polynomial Kbar)))
      have hnorm_ne : (∏ τ : N, τ y) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun τ _ => (map_ne_zero_iff τ τ.injective).mpr hx0)
      have hnorm_r_int : IsIntegral (Polynomial Kbar) (Algebra.norm (RatFunc Kbar) y) := by
        have hinj : Function.Injective (IsScalarTower.toAlgHom (Polynomial Kbar) (RatFunc Kbar) Lbar) :=
          (algebraMap (RatFunc Kbar) Lbar).injective
        rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial Kbar) (RatFunc Kbar) Lbar) hinj]
        change IsIntegral (Polynomial Kbar) (algebraMap (RatFunc Kbar) Lbar (Algebra.norm (RatFunc Kbar) y))
        rwa [hnorm_eq]
      obtain ⟨gNorm, hgNorm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial Kbar)
        (K := RatFunc Kbar)).mp hnorm_r_int
      have hgNorm_ne : gNorm ≠ 0 := by
        intro h0
        apply hnorm_ne
        rw [← hnorm_eq, ← hgNorm, h0, map_zero, map_zero]
      have hnorm_le_zero : valOrd v (∏ τ : N, τ y) ≤ 0 := by
        rw [← hnorm_eq, ← hgNorm, hpoly_val gNorm hgNorm_ne]
        omega
      rw [valOrd_prod v Finset.univ (fun τ : N => τ y)
        (fun τ _ => (map_ne_zero_iff τ τ.injective).mpr hx0)] at hnorm_le_zero
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : N))] at hnorm_le_zero
      have hrest : -(((m - 1) * e * (r + (m - 1) * D) : ℕ) : ℤ) ≤
          ∑ τ ∈ Finset.univ.erase (1 : N), valOrd v (τ y) := by
        calc -(((m - 1) * e * (r + (m - 1) * D) : ℕ) : ℤ)
            = ∑ _τ ∈ Finset.univ.erase (1 : N), -((e * (r + (m - 1) * D) : ℕ) : ℤ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : N)),
                Finset.card_univ]
              simp only [nsmul_eq_mul]
              push_cast
              ring
          _ ≤ ∑ τ ∈ Finset.univ.erase (1 : N), valOrd v (τ y) :=
              Finset.sum_le_sum (fun τ _ => hlow_all τ)
      change valOrd v y + ∑ τ ∈ Finset.univ.erase (1 : N), valOrd v (τ y) ≤ 0 at hnorm_le_zero
      linarith
  exact ⟨hpb, hgen_li, hfinrank, hmem_of_poly, hpoly_of_mem, hval_lower_conj, hval_two_sided⟩

/-- Pure natural-number arithmetic inequalities for the Bombieri parameter choices
`n = (p - 1) / (m * e) - D₁`, `M = p / m + C₃`, `R = p * n + M + (p + m + 1) * D₁`. -/
private lemma bombieri_param_bounds (m e D p : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hp_large : 2 * m * e * ((m - 1) * D + 2) + (m + 1) * ((m - 1) * D) + 2 ≤ p) :
    let D₁ := (m - 1) * D
    let C₃ := 2 * e * (D₁ + 1) + 1
    let n := (p - 1) / (m * e) - D₁
    let M := p / m + C₃
    let R := p * n + M + (p + m + 1) * D₁
    let K_dim := m * (M + 1)
    m * e * (n + D₁) < p ∧
      m * (R + 1) < K_dim * (n + 1) * m ∧
      m * (n + D₁ + p * M + p * D₁) ≤ p ^ 2 + m * (1 + C₃ + D₁) * p := by
  intro D₁ C₃ n M R K_dim
  change 2 * m * e * (D₁ + 2) + (m + 1) * D₁ + 2 ≤ p at hp_large
  have hme_pos : 0 < m * e := Nat.mul_pos (by omega) (by omega)
  have hD₁_le_div : D₁ ≤ (p - 1) / (m * e) := by
    rw [Nat.le_div_iff_mul_le hme_pos]
    have h1 : D₁ * (m * e) ≤ 2 * m * e * (D₁ + 2) := by nlinarith
    omega
  have hn_add : n + D₁ = (p - 1) / (m * e) := Nat.sub_add_cancel hD₁_le_div
  have hme_nD₁_lt : m * e * (n + D₁) < p := by
    rw [hn_add]
    have hle : m * e * ((p - 1) / (m * e)) ≤ p - 1 := Nat.mul_div_le (p - 1) (m * e)
    omega
  have hdim_lt : m * (R + 1) < K_dim * (n + 1) * m := by
    suffices h : R + 1 < m * (M + 1) * (n + 1) by
      calc m * (R + 1) < m * (m * (M + 1) * (n + 1)) := Nat.mul_lt_mul_of_pos_left h (by omega)
        _ = K_dim * (n + 1) * m := by ring
    have hmM_ge : p + m * C₃ ≤ m * (M + 1) := by
      have h1 : p < m * (p / m + 1) := Nat.lt_mul_div_succ p (by omega)
      have h2 : m * (M + 1) = m * (p / m + 1) + m * C₃ := by dsimp only [M]; ring
      omega
    have hM_le : M ≤ p + C₃ := by
      have h1 : p / m ≤ p := Nat.div_le_self p m
      dsimp only [M]; omega
    have hme_n1 : p ≤ m * e * (n + 1) + m * e * D₁ := by
      have h1 : p - 1 < m * e * ((p - 1) / (m * e) + 1) := Nat.lt_mul_div_succ (p - 1) hme_pos
      rw [← hn_add] at h1
      have h2 : m * e * (n + D₁ + 1) = m * e * (n + 1) + m * e * D₁ := by ring
      omega
    have he_le_men : e ≤ m * e * (n + 1) := by
      have h1 : 2 * m * e * (D₁ + 1) + e ≤ p := by nlinarith
      nlinarith
    have hp_le_two : p ≤ 2 * (m * e * (n + 1) - e) := by
      have h1 : 2 * m * e * (D₁ + 1) ≤ p := by nlinarith
      have h2 : 2 * e ≤ 2 * (m * e) := by nlinarith
      have h3 : 2 * m * e * (D₁ + 1) = 2 * (m * e * D₁) + 2 * (m * e) := by ring
      have h4 : 2 * (m * e * (n + 1) - e) = 2 * (m * e * (n + 1)) - 2 * e := by
        rw [Nat.mul_sub_left_distrib]
      omega
    have he_ineq : e * C₃ + e * ((p + m + 1) * D₁ + 1) < C₃ * (m * e * (n + 1)) := by
      have hA : (p + m + 1) * D₁ + 1 < (D₁ + 1) * p := by
        have h1 : (m + 1) * D₁ + 1 < p := by omega
        nlinarith
      have hB : 2 * (e * ((p + m + 1) * D₁ + 1)) < 2 * e * (D₁ + 1) * p := by nlinarith
      have hC : C₃ * p ≤ 2 * (C₃ * (m * e * (n + 1) - e)) := by
        have := Nat.mul_le_mul_left C₃ hp_le_two
        linarith
      have hC3_def : C₃ * p = 2 * e * (D₁ + 1) * p + p := by dsimp only [C₃]; ring
      have hsub_mul : C₃ * (m * e * (n + 1) - e) = C₃ * (m * e * (n + 1)) - e * C₃ := by
        rw [Nat.mul_sub_left_distrib, mul_comm C₃ e]
      have heC3_le : e * C₃ ≤ C₃ * (m * e * (n + 1)) := by
        have := Nat.mul_le_mul_left C₃ he_le_men
        linarith
      omega
    have hcore : C₃ + (p + m + 1) * D₁ + 1 < m * C₃ * (n + 1) := by
      have h1 : e * (C₃ + (p + m + 1) * D₁ + 1) < e * (m * C₃ * (n + 1)) := by
        calc e * (C₃ + (p + m + 1) * D₁ + 1)
            = e * C₃ + e * ((p + m + 1) * D₁ + 1) := by ring
          _ < C₃ * (m * e * (n + 1)) := he_ineq
          _ = e * (m * C₃ * (n + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hmul_ge : (p + m * C₃) * (n + 1) ≤ m * (M + 1) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hmM_ge
    have hR_le : R + 1 ≤ p * n + p + C₃ + (p + m + 1) * D₁ + 1 := by
      dsimp only [R]; omega
    have hexp : (p + m * C₃) * (n + 1) = p * n + p + m * C₃ * (n + 1) := by ring
    omega
  have hdeg_arith : m * (n + D₁ + p * M + p * D₁) ≤ p ^ 2 + m * (1 + C₃ + D₁) * p := by
    have hnD₁_le : n + D₁ ≤ p := by
      have h1 : 1 * (n + D₁) ≤ m * e * (n + D₁) := Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have hmM_le : m * M ≤ p + m * C₃ := by
      have h1 : m * (p / m) ≤ p := Nat.mul_div_le p m
      have h2 : m * M = m * (p / m) + m * C₃ := by dsimp only [M]; ring
      omega
    have hstep1 : m * (n + D₁) ≤ m * p := Nat.mul_le_mul_left m hnD₁_le
    have hstep2 : p * (m * M) ≤ p * (p + m * C₃) := Nat.mul_le_mul_left p hmM_le
    calc m * (n + D₁ + p * M + p * D₁)
        = m * (n + D₁) + p * (m * M) + m * D₁ * p := by ring
      _ ≤ m * p + p * (p + m * C₃) + m * D₁ * p := by omega
      _ = p ^ 2 + m * (1 + C₃ + D₁) * p := by ring
  exact ⟨hme_nD₁_lt, hdim_lt, hdeg_arith⟩

/-- Represent a polynomial whose coefficients vanish at degrees `≥ m` as a finite sum over `Fin m`. -/
private lemma poly_eq_sum_fin_of_coeff_eq_zero {R : Type*} [Semiring R]
    (m : ℕ) (G : Polynomial R) (hGm : ∀ k ≥ m, G.coeff k = 0) :
    G = ∑ l : Fin m, Polynomial.C (G.coeff (l : ℕ)) * Polynomial.X ^ (l : ℕ) := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp
    · intro l _ hne
      have hne' : k ≠ (l : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, hGm k (by omega)]
    intro l _
    have hne' : k ≠ (l : ℕ) := by omega
    simp [hne']

/-- Helper for `bombieri_exists_auxiliary_polys`: each scaled term
`Δ_L * X^(p*i) * z^(p*j) * ψ (s t)` lies in `V R`. -/
private lemma bombieri_basisTerm_mem_VR
    {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar] [Algebra Kbar Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [IsScalarTower Kbar (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D n M R K_dim : ℕ)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (z : Lbar)
    (hz_int : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, IsIntegral (Polynomial Kbar) (τ z))
    (hz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z))
    (Δ : Polynomial Kbar)
    (hLagrange : ∀ (w : Lbar) (B : ℕ), IsIntegral (Polynomial Kbar) w →
      (∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w)) →
      ∃ U : Polynomial (Polynomial Kbar),
        (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), U.coeff k = 0) ∧
        (∀ k, (U.coeff k).natDegree ≤
          B + Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) *
            (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) - 1) * D) ∧
        Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
          algebraMap (Polynomial Kbar) Lbar Δ * w)
    (ψ : Lbar ≃+* Lbar)
    (hψ_poly : ∀ g : Polynomial Kbar,
      ψ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map (frobQEquiv Kbar p).toRingHom))
    (hψz_int : IsIntegral (Polynomial Kbar) (ψ z))
    (hψz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ (ψ z) = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ (ψ z)))
    (s : Fin K_dim → Lbar) (S_poly : Fin K_dim → Polynomial (Polynomial Kbar))
    (hS_deg : ∀ t : Fin K_dim, ∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), (S_poly t).coeff k = 0)
    (hS_xdeg : ∀ t : Fin K_dim, ∀ k, ((S_poly t).coeff k).natDegree ≤ M)
    (hS_eval : ∀ t : Fin K_dim, Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar)) = s t)
    (hmem_VR : ∀ G : Polynomial (Polynomial Kbar),
      (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), G.coeff k = 0) →
      (∀ k, (G.coeff k).natDegree ≤ R) →
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) ∈
        Submodule.span Kbar (Set.range
          (fun ij : Fin (R + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) =>
            algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ))))
    (hR_eq :
      let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
      let D₁ := (m - 1) * D
      p * n + p * D₁ + M + D₁ + m * (m - 1) * D = R)
    (idx : Fin K_dim × Fin (n + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar))) :
    algebraMap (Polynomial Kbar) Lbar Δ *
      (algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (idx.2.1 : ℕ))) *
        z ^ (p * (idx.2.2 : ℕ)) * ψ (s idx.1)) ∈
      Submodule.span Kbar (Set.range
        (fun ij : Fin (R + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) =>
          algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ))) := by
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  let D₁ : ℕ := (m - 1) * D
  let frobQ : Kbar ≃+* Kbar := frobQEquiv Kbar p
  rcases idx with ⟨t, i, j⟩
  have hψ_s_eq :
      ψ (s t) = ∑ l : Fin m,
        algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
          (ψ z) ^ (l : ℕ) := by
    rw [← hS_eval t]
    conv_lhs => rw [poly_eq_sum_fin_of_coeff_eq_zero m (S_poly t) (hS_deg t)]
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul, map_pow, hψ_poly]
  have hψ_s_int : IsIntegral (Polynomial Kbar) (ψ (s t)) := by
    rw [hψ_s_eq]
    exact IsIntegral.sum _ (fun l _ => isIntegral_algebraMap.mul (hψz_int.pow _))
  have hψ_s_val : ∀ τ : N,
      τ (ψ (s t)) = 0 ∨ -((e * (M + D₁) : ℕ) : ℤ) ≤ valOrd v (τ (ψ (s t))) := by
    intro τ
    by_cases h0 : τ (ψ (s t)) = 0
    · exact Or.inl h0
    · right
      have hτ_eq : τ (ψ (s t)) = ∑ l : Fin m,
          algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
            (τ (ψ z)) ^ (l : ℕ) := by
        rw [hψ_s_eq, map_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [map_mul, map_pow, IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
          τ.commutes]
      rw [hτ_eq] at h0 ⊢
      apply le_valOrd_sum v _ _ _ h0
      intro l _ hl_ne
      let g : Polynomial Kbar := ((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom
      have hg_ne : g ≠ 0 := by
        intro hg0
        apply hl_ne
        change algebraMap (Polynomial Kbar) Lbar g * (τ (ψ z)) ^ (l : ℕ) = 0
        rw [hg0, map_zero, zero_mul]
      have hg_map_ne : algebraMap (Polynomial Kbar) Lbar g ≠ 0 := left_ne_zero_of_mul hl_ne
      have hz_pow_ne : (τ (ψ z)) ^ (l : ℕ) ≠ 0 := right_ne_zero_of_mul hl_ne
      rw [valOrd_mul v hg_map_ne hz_pow_ne,
        IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
        hpoly_val g hg_ne]
      have hg_deg : g.natDegree ≤ M := by
        rw [Polynomial.natDegree_map_eq_of_injective frobQ.injective]
        exact hS_xdeg t (l : ℕ)
      have hz_ord : -((e * D₁ : ℕ) : ℤ) ≤ valOrd v ((τ (ψ z)) ^ (l : ℕ)) := by
        cases hl0 : (l : ℕ) with
        | zero =>
          rw [pow_zero, valOrd_one]
          omega
        | succ l' =>
          have hτψ_ne : τ (ψ z) ≠ 0 := fun h => hz_pow_ne (by rw [hl0, h, zero_pow (Nat.succ_ne_zero _)])
          rw [valOrd_pow v hτψ_ne (l' + 1)]
          have hv := (hψz_val τ).resolve_left hτψ_ne
          have hl_le : l' + 1 ≤ m - 1 := by omega
          have hmul : (l' + 1) * (e * D) ≤ e * D₁ := by
            dsimp only [D₁]
            calc (l' + 1) * (e * D) ≤ (m - 1) * (e * D) := Nat.mul_le_mul_right _ hl_le
              _ = e * ((m - 1) * D) := by ring
          push_cast at hv ⊢
          nlinarith
      have hdeg_mul : e * g.natDegree ≤ e * M := Nat.mul_le_mul_left e hg_deg
      push_cast at hz_ord ⊢
      nlinarith
  let w : Lbar := algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (i : ℕ))) *
    z ^ (p * (j : ℕ)) * ψ (s t)
  have hw_int : IsIntegral (Polynomial Kbar) w :=
    (isIntegral_algebraMap.mul ((hz_int 1).pow _)).mul hψ_s_int
  have hw_val : ∀ τ : N, τ w = 0 ∨
      -((e * (p * n + p * D₁ + M + D₁) : ℕ) : ℤ) ≤ valOrd v (τ w) := by
    intro τ
    by_cases h0 : τ w = 0
    · exact Or.inl h0
    · right
      have hτ_eq : τ w =
          algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (i : ℕ))) *
            (τ z) ^ (p * (j : ℕ)) * τ (ψ (s t)) := by
        simp only [w, map_mul, map_pow,
          IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar, τ.commutes]
      rw [hτ_eq] at h0 ⊢
      have h12_ne : algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (i : ℕ))) *
          (τ z) ^ (p * (j : ℕ)) ≠ 0 := left_ne_zero_of_mul h0
      have h1_ne : algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (i : ℕ))) ≠ 0 :=
        left_ne_zero_of_mul h12_ne
      have h2_ne : (τ z) ^ (p * (j : ℕ)) ≠ 0 := right_ne_zero_of_mul h12_ne
      have h3_ne : τ (ψ (s t)) ≠ 0 := right_ne_zero_of_mul h0
      rw [valOrd_mul v h12_ne h3_ne, valOrd_mul v h1_ne h2_ne,
        IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
        hpoly_val (Polynomial.X ^ (p * (i : ℕ))) (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      have hX_ord : -((e * (p * n) : ℕ) : ℤ) ≤ -((e * (p * (i : ℕ)) : ℕ) : ℤ) := by
        have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        have : e * (p * (i : ℕ)) ≤ e * (p * n) :=
          Nat.mul_le_mul_left e (Nat.mul_le_mul_left p hi_le)
        omega
      have hz_ord : -((e * (p * D₁) : ℕ) : ℤ) ≤ valOrd v ((τ z) ^ (p * (j : ℕ))) := by
        cases hpj : p * (j : ℕ) with
        | zero =>
          rw [pow_zero, valOrd_one]
          omega
        | succ k' =>
          have hτz_ne : τ z ≠ 0 := fun h => h2_ne (by rw [hpj, h, zero_pow (Nat.succ_ne_zero _)])
          rw [valOrd_pow v hτz_ne (k' + 1)]
          have hv := (hz_val τ).resolve_left hτz_ne
          have hj_le : (j : ℕ) ≤ m - 1 := by
            have : (j : ℕ) < m := j.isLt
            omega
          have hk_le : k' + 1 ≤ p * (m - 1) := by
            rw [← hpj]
            exact Nat.mul_le_mul_left p hj_le
          have hmul : (k' + 1) * (e * D) ≤ e * (p * D₁) := by
            dsimp only [D₁]
            calc (k' + 1) * (e * D) ≤ p * (m - 1) * (e * D) := Nat.mul_le_mul_right _ hk_le
              _ = e * (p * ((m - 1) * D)) := by ring
          push_cast at hv ⊢
          nlinarith
      have hψ_ord : -((e * (M + D₁) : ℕ) : ℤ) ≤ valOrd v (τ (ψ (s t))) :=
        (hψ_s_val τ).resolve_left h3_ne
      have hsum_eq : e * (p * n + p * D₁ + M + D₁) =
          e * (p * n) + e * (p * D₁) + e * (M + D₁) := by ring
      rw [hsum_eq]
      push_cast at hX_ord hz_ord hψ_ord ⊢
      linarith
  obtain ⟨U, hU_deg, hU_xdeg, hU_eval⟩ :=
    hLagrange w (p * n + p * D₁ + M + D₁) hw_int hw_val
  have hU_xdeg' : ∀ k, (U.coeff k).natDegree ≤ R := by
    intro k
    have hk : (U.coeff k).natDegree ≤ p * n + p * D₁ + M + D₁ + m * (m - 1) * D := hU_xdeg k
    change p * n + p * D₁ + M + D₁ + m * (m - 1) * D = R at hR_eq
    omega
  change algebraMap (Polynomial Kbar) Lbar Δ * w ∈ _
  rw [← hU_eval]
  exact hmem_VR U hU_deg hU_xdeg'

/-- Helper for `bombieri_coset_upper_bound`: construct auxiliary polynomials `B_poly t`
of `Z`-degree `< m` and `X`-degree `≤ n`, not all zero at `z`, such that
`∑ t, (b t)^p * ψ (s t) = 0`. -/
private lemma bombieri_exists_auxiliary_polys
    {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar] [Algebra Kbar Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [IsScalarTower Kbar (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] [CharP Lbar p]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D n M R K_dim : ℕ)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (z : Lbar)
    (hz_int : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, IsIntegral (Polynomial Kbar) (τ z))
    (hz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z))
    (Δ : Polynomial Kbar) (hΔ_ne : Δ ≠ 0)
    (hLagrange : ∀ (w : Lbar) (B : ℕ), IsIntegral (Polynomial Kbar) w →
      (∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w)) →
      ∃ U : Polynomial (Polynomial Kbar),
        (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), U.coeff k = 0) ∧
        (∀ k, (U.coeff k).natDegree ≤
          B + Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) *
            (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) - 1) * D) ∧
        Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
          algebraMap (Polynomial Kbar) Lbar Δ * w)
    (ψ : Lbar ≃+* Lbar)
    (hψ_poly : ∀ g : Polynomial Kbar,
      ψ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map (frobQEquiv Kbar p).toRingHom))
    (hψz_int : IsIntegral (Polynomial Kbar) (ψ z))
    (hψz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ (ψ z) = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ (ψ z)))
    (s : Fin K_dim → Lbar) (S_poly : Fin K_dim → Polynomial (Polynomial Kbar))
    (hS_deg : ∀ t : Fin K_dim, ∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), (S_poly t).coeff k = 0)
    (hS_xdeg : ∀ t : Fin K_dim, ∀ k, ((S_poly t).coeff k).natDegree ≤ M)
    (hS_eval : ∀ t : Fin K_dim, Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar)) = s t)
    (hgen_li : LinearIndependent Kbar (fun ij : Fin (n + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) =>
      algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)))
    (hVR_finrank : Module.finrank Kbar (Submodule.span Kbar (Set.range
      (fun ij : Fin (R + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) =>
        algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)))) =
      Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) * (R + 1))
    (hmem_VR : ∀ G : Polynomial (Polynomial Kbar),
      (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), G.coeff k = 0) →
      (∀ k, (G.coeff k).natDegree ≤ R) →
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) ∈
        Submodule.span Kbar (Set.range
          (fun ij : Fin (R + 1) × Fin (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) =>
            algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ))))
    (hR_eq :
      let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
      let D₁ := (m - 1) * D
      p * n + p * D₁ + M + D₁ + m * (m - 1) * D = R)
    (hdim_lt : Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) * (R + 1) <
      K_dim * (n + 1) * Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)) :
    ∃ B_poly : Fin K_dim → Polynomial (Polynomial Kbar),
      (∀ t k, k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) → (B_poly t).coeff k = 0) ∧
      (∀ t k, ((B_poly t).coeff k).natDegree ≤ n) ∧
      (∃ t₀ : Fin K_dim, Polynomial.eval z ((B_poly t₀).map (algebraMap (Polynomial Kbar) Lbar)) ≠ 0) ∧
      (∑ t : Fin K_dim,
        (Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))) ^ p * ψ (s t) = 0) := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  let frobP : Kbar ≃+* Kbar := frobPEquiv Kbar p
  let Δ_L : Lbar := algebraMap (Polynomial Kbar) Lbar Δ
  let genR : Fin (R + 1) × Fin m → Lbar := fun ij =>
    algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)
  let VR : Submodule Kbar Lbar := Submodule.span Kbar (Set.range genR)
  have hVR_fin : FiniteDimensional Kbar VR :=
    Module.Finite.span_of_finite Kbar (Set.finite_range genR)
  have hC_eq : ∀ c : Kbar,
      algebraMap Kbar Lbar c = algebraMap (Polynomial Kbar) Lbar (Polynomial.C c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Lbar,
      IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
      IsScalarTower.algebraMap_apply Kbar (Polynomial Kbar) (RatFunc Kbar)]
    rfl
  have hΔL_ne : Δ_L ≠ 0 := by
    rw [show Δ_L = algebraMap (Polynomial Kbar) Lbar Δ from rfl,
      IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc Kbar) Lbar).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Kbar) (RatFunc Kbar))).mpr hΔ_ne)
  let basisTerm : Fin K_dim × Fin (n + 1) × Fin m → Lbar := fun idx =>
    algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (idx.2.1 : ℕ))) *
      z ^ (p * (idx.2.2 : ℕ)) * ψ (s idx.1)
  have hterm_mem_VR : ∀ idx : Fin K_dim × Fin (n + 1) × Fin m, Δ_L * basisTerm idx ∈ VR := fun idx =>
    bombieri_basisTerm_mem_VR p v e D n M R K_dim hpoly_val z hz_int hz_val Δ hLagrange
      ψ hψ_poly hψz_int hψz_val s S_poly hS_deg hS_xdeg hS_eval hmem_VR hR_eq idx
  let T : (Fin K_dim × Fin (n + 1) × Fin m → Kbar) →ₗ[Kbar] VR :=
    { toFun := fun c =>
        ⟨∑ idx, c idx • (Δ_L * basisTerm idx),
          Submodule.sum_mem _ (fun idx _ => Submodule.smul_mem _ _ (hterm_mem_VR idx))⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        apply Subtype.ext
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply,
          SetLike.val_smul] }
  have hker_pos : 0 < Module.finrank Kbar (LinearMap.ker T) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hrange_le : Module.finrank Kbar (LinearMap.range T) ≤ m * (R + 1) := by
      calc Module.finrank Kbar (LinearMap.range T)
          ≤ Module.finrank Kbar VR := Submodule.finrank_le _
        _ = m * (R + 1) := hVR_finrank
    have hdom : Module.finrank Kbar (Fin K_dim × Fin (n + 1) × Fin m → Kbar) =
        K_dim * (n + 1) * m := by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      ring
    change m * (R + 1) < K_dim * (n + 1) * m at hdim_lt
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hTc_zero : ∑ idx, c idx • (Δ_L * basisTerm idx) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
  have hsum_zero : ∑ idx, c idx • basisTerm idx = 0 := by
    apply mul_left_cancel₀ hΔL_ne
    rw [mul_zero, Finset.mul_sum, ← hTc_zero]
    apply Finset.sum_congr rfl
    intro idx _
    rw [Algebra.smul_def, Algebra.smul_def]
    ring
  let B_poly : Fin K_dim → Polynomial (Polynomial Kbar) := fun t =>
    ∑ j : Fin m,
      Polynomial.C (∑ i : Fin (n + 1), Polynomial.C (frobP.symm (c (t, i, j))) * Polynomial.X ^ (i : ℕ)) *
        Polynomial.X ^ (j : ℕ)
  let b : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  have hB_coeff : ∀ (t : Fin K_dim) (k : ℕ), (B_poly t).coeff k =
      if hk : k < m then
        ∑ i : Fin (n + 1), Polynomial.C (frobP.symm (c (t, i, ⟨k, hk⟩))) * Polynomial.X ^ (i : ℕ)
      else 0 := by
    intro t k
    simp only [B_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
      · simp
      · intro j _ hne
        have hne' : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro j _
      have hne' : k ≠ (j : ℕ) := by omega
      simp [hne']
  have hB_deg : ∀ (t : Fin K_dim) (k : ℕ), k ≥ m → (B_poly t).coeff k = 0 := by
    intro t k hk; rw [hB_coeff t k, dif_neg (by omega)]
  have hB_xdeg : ∀ (t : Fin K_dim) (k : ℕ), ((B_poly t).coeff k).natDegree ≤ n := by
    intro t k
    rw [hB_coeff t k]
    split_ifs with hk
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      calc (Polynomial.C (frobP.symm (c (t, i, ⟨k, hk⟩))) * Polynomial.X ^ (i : ℕ)).natDegree
          ≤ (Polynomial.C (frobP.symm (c (t, i, ⟨k, hk⟩)))).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (i : ℕ) := by simp
        _ ≤ n := by omega
    · simp
  have hb_eq_sum : ∀ t : Fin K_dim,
      b t = ∑ ij : Fin (n + 1) × Fin m,
        (frobP.symm (c (t, ij.1, ij.2))) •
          (algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)) := by
    intro t
    simp only [b, B_poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [← hC_eq, mul_assoc, ← Algebra.smul_def]
  have hb_exists_ne : ∃ t₀ : Fin K_dim, b t₀ ≠ 0 := by
    have hex : ∃ idx : Fin K_dim × Fin (n + 1) × Fin m, c idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hex with ⟨⟨t₀, i₀, j₀⟩, hne⟩
    refine ⟨t₀, ?_⟩
    intro h0
    rw [hb_eq_sum t₀] at h0
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hgen_li) _ h0 (i₀, j₀)
    have h1 := congrArg frobP hcoeff0
    rw [frobP.apply_symm_apply, map_zero] at h1
    exact hne h1
  have hb_pow_p : ∀ t : Fin K_dim,
      (b t) ^ p = ∑ ij : Fin (n + 1) × Fin m,
        c (t, ij.1, ij.2) • (algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (ij.1 : ℕ))) *
          z ^ (p * (ij.2 : ℕ))) := by
    intro t
    rw [hb_eq_sum t, sum_pow_char p]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [Algebra.smul_def, mul_pow, ← map_pow, ← pow_mul, mul_comm _ p]
    congr 1
    rw [← frobPEquiv_apply (Kbar := Kbar) p, show frobPEquiv Kbar p = frobP from rfl,
      frobP.symm_apply_apply]
  have hphi_zero : ∑ t : Fin K_dim, (b t) ^ p * ψ (s t) = 0 := by
    calc ∑ t : Fin K_dim, (b t) ^ p * ψ (s t)
        = ∑ t : Fin K_dim,
            (∑ ij : Fin (n + 1) × Fin m,
              c (t, ij.1, ij.2) • (algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (p * (ij.1 : ℕ))) *
                z ^ (p * (ij.2 : ℕ)))) * ψ (s t) := by
          apply Finset.sum_congr rfl; intro t _; rw [hb_pow_p t]
      _ = ∑ t : Fin K_dim, ∑ ij : Fin (n + 1) × Fin m,
            c (t, ij) • basisTerm (t, ij) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ij _
          simp only [basisTerm, Algebra.smul_def, mul_assoc]
      _ = ∑ idx : Fin K_dim × Fin (n + 1) × Fin m, c idx • basisTerm idx :=
          (Fintype.sum_prod_type (fun idx : Fin K_dim × Fin (n + 1) × Fin m =>
            c idx • basisTerm idx)).symm
      _ = 0 := hsum_zero
  exact ⟨B_poly, hB_deg, hB_xdeg, hb_exists_ne, hphi_zero⟩

/-- Helper for `bombieri_coset_upper_bound`: specialize the vanishing identity
`∑ t, (b t)^p * ψ (s t) = 0` via `P ∣ H_Ψ` to show `A(x₀, z₀) = 0` on `S`. -/
private lemma bombieri_specialize_vanishing
    {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Field Lbar] [Algebra (Polynomial Kbar) Lbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p]
    (m K_dim : ℕ) (hm_pos : 1 ≤ m)
    (z : Lbar) (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar)
    (hP_dvd : ∀ G : Polynomial (Polynomial Kbar),
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G)
    (ψ : Lbar ≃+* Lbar) (Q_ψ : Polynomial (Polynomial Kbar))
    (hψ_poly : ∀ g : Polynomial Kbar,
      ψ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map (frobQEquiv Kbar p).toRingHom))
    (hQ_eval : Polynomial.eval z (Q_ψ.map (algebraMap (Polynomial Kbar) Lbar)) =
      algebraMap (Polynomial Kbar) Lbar Δ * ψ z)
    (B_poly S_poly : Fin K_dim → Polynomial (Polynomial Kbar))
    (hS_deg : ∀ t : Fin K_dim, ∀ k ≥ m, (S_poly t).coeff k = 0)
    (hphi_zero : ∑ t : Fin K_dim,
      (Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))) ^ p *
        ψ (Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))) = 0)
    (S : Finset (Kbar × Kbar))
    (hS_fix : ∀ xy ∈ S, frobQEquiv Kbar p xy.1 = xy.1)
    (hS_Δ : ∀ xy ∈ S, Δ.eval xy.1 ≠ 0)
    (hS_P : ∀ xy ∈ S, (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)
    (hS_Q : ∀ xy ∈ S,
      Δ.eval xy.1 * (xy.2 ^ (p ^ 2)) = (Q_ψ.map (Polynomial.evalRingHom xy.1)).eval xy.2) :
    ∀ xy ∈ S,
      ((∑ t : Fin K_dim, B_poly t * (S_poly t) ^ p).map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 := by
  let frobQ : Kbar ≃+* Kbar := frobQEquiv Kbar p
  let Δ_L : Lbar := algebraMap (Polynomial Kbar) Lbar Δ
  let b : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  let s : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  have hψ_s_eq : ∀ t : Fin K_dim,
      ψ (s t) = ∑ l : Fin m,
        algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
          (ψ z) ^ (l : ℕ) := by
    intro t
    dsimp only [s]
    conv_lhs => rw [poly_eq_sum_fin_of_coeff_eq_zero m (S_poly t) (hS_deg t)]
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul, map_pow, hψ_poly]
  let A : Polynomial (Polynomial Kbar) := ∑ t : Fin K_dim, B_poly t * (S_poly t) ^ p
  let H_Ψ : Polynomial (Polynomial Kbar) :=
    ∑ t : Fin K_dim, (B_poly t) ^ p *
      (∑ l : Fin m,
        Polynomial.C (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom * Δ ^ (m - 1 - (l : ℕ))) *
          Q_ψ ^ (l : ℕ))
  have hHΨ_z : Polynomial.eval z (H_Ψ.map (algebraMap (Polynomial Kbar) Lbar)) = 0 := by
    have heval : Polynomial.eval z (H_Ψ.map (algebraMap (Polynomial Kbar) Lbar)) =
        Δ_L ^ (m - 1) * ∑ t : Fin K_dim, (b t) ^ p * ψ (s t) := by
      simp only [H_Ψ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, map_mul, map_pow, hQ_eval]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      change (b t) ^ p * (∑ l : Fin m,
          (algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
            Δ_L ^ (m - 1 - (l : ℕ))) * (Δ_L * ψ z) ^ (l : ℕ)) =
        Δ_L ^ (m - 1) * ((b t) ^ p * ψ (s t))
      rw [hψ_s_eq t, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hl_le : (l : ℕ) ≤ m - 1 := by omega
      have hpow : Δ_L ^ (m - 1 - (l : ℕ)) * Δ_L ^ (l : ℕ) = Δ_L ^ (m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hl_le]
      rw [mul_pow]
      calc (b t) ^ p *
            ((algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
              Δ_L ^ (m - 1 - (l : ℕ))) * (Δ_L ^ (l : ℕ) * (ψ z) ^ (l : ℕ)))
          = (Δ_L ^ (m - 1 - (l : ℕ)) * Δ_L ^ (l : ℕ)) *
            ((b t) ^ p *
              (algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
                (ψ z) ^ (l : ℕ))) := by ring
        _ = Δ_L ^ (m - 1) *
            ((b t) ^ p *
              (algebraMap (Polynomial Kbar) Lbar (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom) *
                (ψ z) ^ (l : ℕ))) := by rw [hpow]
    rw [heval, hphi_zero, mul_zero]
  have hP_dvd_HΨ : P ∣ H_Ψ := hP_dvd H_Ψ hHΨ_z
  intro xy hxy
  let ev := Polynomial.evalRingHom xy.1
  have hH_xy : (H_Ψ.map ev).eval xy.2 = 0 := by
    rcases hP_dvd_HΨ with ⟨Q, hQ⟩
    rw [hQ, Polynomial.map_mul, Polynomial.eval_mul, hS_P xy hxy, zero_mul]
  have hH_expand : (H_Ψ.map ev).eval xy.2 =
      (Δ.eval xy.1) ^ (m - 1) * ((A.map ev).eval xy.2) ^ p := by
    have hfrobQ_eval : ∀ g : Polynomial Kbar,
        (g.map frobQ.toRingHom).eval xy.1 = (g.eval xy.1) ^ (p ^ 2) := by
      intro g
      have h1 := Polynomial.eval_map_apply frobQ.toRingHom xy.1 (p := g)
      rw [show frobQ.toRingHom xy.1 = xy.1 from hS_fix xy hxy] at h1
      rw [h1]
      exact frobQEquiv_apply p (g.eval xy.1)
    have hS_powq : ∀ t : Fin K_dim,
        ∑ l : Fin m,
          (((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
            (xy.2 ^ (p ^ 2)) ^ (l : ℕ) =
          (((S_poly t).map ev).eval xy.2) ^ (p ^ 2) := by
      intro t
      have h1 := poly_eq_sum_fin_of_coeff_eq_zero m (S_poly t) (hS_deg t)
      conv_rhs => rw [h1]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ev, Polynomial.coe_evalRingHom]
      conv_rhs => rw [sq, pow_mul, sum_pow_char p, sum_pow_char p]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← sq, hfrobQ_eval, ← pow_mul,
        mul_comm (p ^ 2), pow_mul, ← sq]
    simp only [H_Ψ, A, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, ev, Polynomial.coe_evalRingHom]
    rw [sum_pow_char p, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_pow, ← pow_mul, ← sq, ← hS_powq t, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hQxy : (Q_ψ.map (Polynomial.evalRingHom xy.1)).eval xy.2 =
        Δ.eval xy.1 * xy.2 ^ (p ^ 2) := (hS_Q xy hxy).symm
    rw [hQxy, mul_pow]
    have hl_le : (l : ℕ) ≤ m - 1 := by omega
    have hpow : (Δ.eval xy.1) ^ (m - 1 - (l : ℕ)) * (Δ.eval xy.1) ^ (l : ℕ) =
        (Δ.eval xy.1) ^ (m - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hl_le]
    calc ((B_poly t).map (Polynomial.evalRingHom xy.1)).eval xy.2 ^ p *
          ((((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
            (Δ.eval xy.1) ^ (m - 1 - (l : ℕ)) *
            ((Δ.eval xy.1) ^ (l : ℕ) * (xy.2 ^ (p ^ 2)) ^ (l : ℕ)))
        = ((Δ.eval xy.1) ^ (m - 1 - (l : ℕ)) * (Δ.eval xy.1) ^ (l : ℕ)) *
          (((B_poly t).map (Polynomial.evalRingHom xy.1)).eval xy.2 ^ p *
            ((((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
              (xy.2 ^ (p ^ 2)) ^ (l : ℕ))) := by ring
      _ = (Δ.eval xy.1) ^ (m - 1) *
          (((B_poly t).map (Polynomial.evalRingHom xy.1)).eval xy.2 ^ p *
            ((((S_poly t).coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
              (xy.2 ^ (p ^ 2)) ^ (l : ℕ))) := by rw [hpow]
  rw [hH_expand] at hH_xy
  have hpow0 : ((A.map ev).eval xy.2) ^ p = 0 :=
    (mul_eq_zero.mp hH_xy).resolve_left (pow_ne_zero _ (hS_Δ xy hxy))
  exact eq_zero_of_pow_eq_zero hpow0

/-- Helper for `bombieri_coset_upper_bound`: bound `deg((mulMatrix P m A).det)` via the
Galois norm and deduce `S.card ≤ bound`. -/
private lemma bombieri_det_bound_and_card
    {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (p : ℕ) [Fact p.Prime]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D n M K_dim bound : ℕ) (he : 1 ≤ e)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (z : Lbar) (pb : PowerBasis (RatFunc Kbar) Lbar)
    (hpb_gen : pb.gen = z) (hpb_dim : pb.dim = Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar))
    (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar))
    (hPz : Polynomial.eval z (P.map (algebraMap (Polynomial Kbar) Lbar)) = 0)
    (hP_sep : ∀ x₀ : Kbar, Δ.eval x₀ ≠ 0 → (P.map (Polynomial.evalRingHom x₀)).Separable)
    (hval_lower_conj : ∀ (r : ℕ) (G : Polynomial (Polynomial Kbar)),
      (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), G.coeff k = 0) →
      (∀ k, (G.coeff k).natDegree ≤ r) →
      ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar,
        τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar))) = 0 ∨
        -((e * (r + (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) - 1) * D) : ℕ) : ℤ) ≤
          valOrd v (τ (Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)))))
    (B_poly S_poly : Fin K_dim → Polynomial (Polynomial Kbar))
    (hB_deg : ∀ t k, k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) → (B_poly t).coeff k = 0)
    (hB_xdeg : ∀ t k, ((B_poly t).coeff k).natDegree ≤ n)
    (hS_deg : ∀ t k, k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) → (S_poly t).coeff k = 0)
    (hS_xdeg : ∀ t k, ((S_poly t).coeff k).natDegree ≤ M)
    (hΨ_ne : ∑ t : Fin K_dim,
      Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar)) *
        (Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))) ^ p ≠ 0)
    (S : Finset (Kbar × Kbar))
    (hS_Δ : ∀ xy ∈ S, Δ.eval xy.1 ≠ 0)
    (hS_P : ∀ xy ∈ S, (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)
    (hSA : ∀ xy ∈ S,
      ((∑ t : Fin K_dim, B_poly t * (S_poly t) ^ p).map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)
    (hdeg_arith :
      let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
      let D₁ := (m - 1) * D
      m * (n + D₁ + p * M + p * D₁) ≤ bound) :
    S.card ≤ bound := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  let D₁ : ℕ := (m - 1) * D
  let b : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  let s : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  let Ψ : Lbar := ∑ t : Fin K_dim, b t * (s t) ^ p
  let A : Polynomial (Polynomial Kbar) := ∑ t : Fin K_dim, B_poly t * (S_poly t) ^ p
  have hA_eval : Polynomial.eval z (A.map (algebraMap (Polynomial Kbar) Lbar)) = Ψ := by
    simp only [A, Ψ, b, s, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow]
  have hPz_aeval : Polynomial.aeval pb.gen (P.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0 := by
    rw [hpb_gen, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq (Polynomial Kbar) (RatFunc Kbar) Lbar]
    exact hPz
  have hA_aeval : Polynomial.aeval pb.gen (A.map (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = Ψ := by
    rw [hpb_gen, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq (Polynomial Kbar) (RatFunc Kbar) Lbar]
    exact hA_eval
  have hdet_norm : algebraMap (RatFunc Kbar) Lbar
      (algebraMap (Polynomial Kbar) (RatFunc Kbar) (mulMatrix P m A).det) = ∏ τ : N, τ Ψ := by
    have h1 := algebraMap_mulMatrix_det_eq_norm hP_monic pb (hP_deg.trans hpb_dim.symm) hPz_aeval A
    rw [hpb_dim, hA_aeval] at h1
    rw [h1]
    convert Algebra.norm_eq_prod_automorphisms (RatFunc Kbar) Ψ
  have hdet_ne : (mulMatrix P m A).det ≠ 0 := by
    intro h0
    have hprod0 : (∏ τ : N, τ Ψ) = 0 := by
      rw [← hdet_norm, h0, map_zero, map_zero]
    rw [Finset.prod_eq_zero_iff] at hprod0
    rcases hprod0 with ⟨τ, _, hτ0⟩
    exact hΨ_ne ((map_eq_zero_iff τ τ.injective).mp hτ0)
  have hdet_deg_le : (mulMatrix P m A).det.natDegree ≤ bound := by
    have hτΨ_ord : ∀ τ : N,
        -((e * (n + D₁ + p * M + p * D₁) : ℕ) : ℤ) ≤ valOrd v (τ Ψ) := by
      intro τ
      have hτΨ_ne : τ Ψ ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hΨ_ne
      have hτΨ_eq : τ Ψ = ∑ t : Fin K_dim, τ (b t) * (τ (s t)) ^ p := by
        simp only [Ψ, map_sum, map_mul, map_pow]
      rw [hτΨ_eq] at hτΨ_ne ⊢
      apply le_valOrd_sum v _ _ _ hτΨ_ne
      intro t _ ht_ne
      have hτb_ne : τ (b t) ≠ 0 := left_ne_zero_of_mul ht_ne
      have hτsp_ne : (τ (s t)) ^ p ≠ 0 := right_ne_zero_of_mul ht_ne
      have hτs_ne : τ (s t) ≠ 0 := fun h =>
        hτsp_ne (by rw [h, zero_pow (Fact.out (p := p.Prime)).ne_zero])
      rw [valOrd_mul v hτb_ne hτsp_ne, valOrd_pow v hτs_ne p]
      have hτb_ord : -((e * (n + D₁) : ℕ) : ℤ) ≤ valOrd v (τ (b t)) :=
        (hval_lower_conj n (B_poly t) (hB_deg t) (hB_xdeg t) τ).resolve_left hτb_ne
      have hτs_ord : -((e * (M + D₁) : ℕ) : ℤ) ≤ valOrd v (τ (s t)) :=
        (hval_lower_conj M (S_poly t) (hS_deg t) (hS_xdeg t) τ).resolve_left hτs_ne
      push_cast at hτb_ord hτs_ord ⊢
      nlinarith
    have hval_det : -((e * (m * (n + D₁ + p * M + p * D₁)) : ℕ) : ℤ) ≤
        -((e * (mulMatrix P m A).det.natDegree : ℕ) : ℤ) := by
      rw [← hpoly_val (mulMatrix P m A).det hdet_ne, hdet_norm,
        valOrd_prod v Finset.univ (fun τ : N => τ Ψ)
          (fun τ _ => (map_ne_zero_iff τ τ.injective).mpr hΨ_ne)]
      calc -((e * (m * (n + D₁ + p * M + p * D₁)) : ℕ) : ℤ)
          = ∑ _τ : N, -((e * (n + D₁ + p * M + p * D₁) : ℕ) : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ]
            simp only [nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ τ : N, valOrd v (τ Ψ) := Finset.sum_le_sum (fun τ _ => hτΨ_ord τ)
    have hmul_le : e * (mulMatrix P m A).det.natDegree ≤ e * (m * (n + D₁ + p * M + p * D₁)) := by
      omega
    change m * (n + D₁ + p * M + p * D₁) ≤ bound at hdeg_arith
    exact le_trans (Nat.le_of_mul_le_mul_left hmul_le (by omega)) hdeg_arith
  have hsep : ∀ x₀ ∈ S.image Prod.fst,
      ∃ r : Fin m → Kbar, Function.Injective r ∧
        ∀ i : Fin m, (P.map (Polynomial.evalRingHom x₀)).eval (r i) = 0 := by
    intro x₀ hx₀
    rcases Finset.mem_image.mp hx₀ with ⟨xy, hxy, rfl⟩
    let Px : Polynomial Kbar := P.map (Polynomial.evalRingHom xy.1)
    have hPx_monic : Px.Monic := hP_monic.map _
    have hPx_deg : Px.natDegree = m := by rw [hP_monic.natDegree_map, hP_deg]
    have hPx_sep : Px.Separable := hP_sep xy.1 (hS_Δ xy hxy)
    have hPx_splits : Px.Splits := IsAlgClosed.splits Px
    have hroots_nodup : Px.roots.Nodup := Polynomial.nodup_roots hPx_sep
    have hroots_card : Px.roots.toFinset.card = m := by
      rw [Multiset.toFinset_card_of_nodup hroots_nodup, ← hPx_splits.natDegree_eq_card_roots, hPx_deg]
    let e_fin : Px.roots.toFinset ≃ Fin m := Finset.equivFinOfCardEq hroots_card
    refine ⟨fun i => (e_fin.symm i).1, ?_, ?_⟩
    · intro i₁ i₂ heq
      exact e_fin.symm.injective (Subtype.ext heq)
    · intro i
      have hmem : (e_fin.symm i).1 ∈ Px.roots := Multiset.mem_toFinset.mp (e_fin.symm i).2
      exact (Polynomial.mem_roots hPx_monic.ne_zero).mp hmem
  exact le_trans (card_le_natDegree_mulMatrix_det hP_monic hP_deg A hdet_ne S hS_P hSA hsep) hdet_deg_le

/-- Zero-Riemann-Roch Bombieri upper bound on a single Frobenius coset `ψ`:
`S.card ≤ p ^ 2 + m * (1 + C₃ + D₁) * p` whenever `p` exceeds an explicit threshold in `(m, e, D)`. -/
private lemma bombieri_coset_upper_bound
    {Kbar Lbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar] [Algebra Kbar Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [IsScalarTower Kbar (RatFunc Kbar) Lbar]
    [FiniteDimensional (RatFunc Kbar) Lbar] [IsGalois (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p]
    (v : Valuation Lbar (WithZero (Multiplicative ℤ))) (e D : ℕ) (he : 1 ≤ e)
    (hpoly_val : ∀ g : Polynomial Kbar, g ≠ 0 →
      valOrd v (algebraMap (RatFunc Kbar) Lbar (algebraMap (Polynomial Kbar) (RatFunc Kbar) g)) =
        -((e * g.natDegree : ℕ) : ℤ))
    (hconst_val : ∀ c : Kbar, c ≠ 0 →
      v (algebraMap (RatFunc Kbar) Lbar (RatFunc.C c)) = 1)
    (hres : ∀ x y : Lbar, x ≠ 0 → y ≠ 0 → v x = v y →
      ∃ c : Kbar, v (x - algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) * y) < v x)
    (z : Lbar)
    (hz_inj : Function.Injective (fun τ : Lbar ≃ₐ[RatFunc Kbar] Lbar => τ z))
    (hz_int : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, IsIntegral (Polynomial Kbar) (τ z))
    (hz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z))
    (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar))
    (hPz : Polynomial.eval z (P.map (algebraMap (Polynomial Kbar) Lbar)) = 0)
    (hΔ_ne : Δ ≠ 0)
    (hP_dvd : ∀ G : Polynomial (Polynomial Kbar),
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G)
    (hP_sep : ∀ x₀ : Kbar, Δ.eval x₀ ≠ 0 → (P.map (Polynomial.evalRingHom x₀)).Separable)
    (hLagrange : ∀ (w : Lbar) (B : ℕ), IsIntegral (Polynomial Kbar) w →
      (∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ w = 0 ∨ -((e * B : ℕ) : ℤ) ≤ valOrd v (τ w)) →
      ∃ U : Polynomial (Polynomial Kbar),
        (∀ k ≥ Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar), U.coeff k = 0) ∧
        (∀ k, (U.coeff k).natDegree ≤
          B + Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) *
            (Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar) - 1) * D) ∧
        Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
          algebraMap (Polynomial Kbar) Lbar Δ * w)
    (ψ : Lbar ≃+* Lbar) (Q_ψ : Polynomial (Polynomial Kbar))
    (hψ_poly : ∀ g : Polynomial Kbar,
      ψ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map (frobQEquiv Kbar p).toRingHom))
    (hψz_int : IsIntegral (Polynomial Kbar) (ψ z))
    (hψz_val : ∀ τ : Lbar ≃ₐ[RatFunc Kbar] Lbar, τ (ψ z) = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ (ψ z)))
    (hQ_eval : Polynomial.eval z (Q_ψ.map (algebraMap (Polynomial Kbar) Lbar)) =
      algebraMap (Polynomial Kbar) Lbar Δ * ψ z)
    (S : Finset (Kbar × Kbar))
    (hS_fix : ∀ xy ∈ S, frobQEquiv Kbar p xy.1 = xy.1)
    (hS_Δ : ∀ xy ∈ S, Δ.eval xy.1 ≠ 0)
    (hS_P : ∀ xy ∈ S, (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)
    (hS_Q : ∀ xy ∈ S,
      Δ.eval xy.1 * (xy.2 ^ (p ^ 2)) = (Q_ψ.map (Polynomial.evalRingHom xy.1)).eval xy.2)
    (hp_large :
      let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
      let D₁ := (m - 1) * D
      2 * m * e * (D₁ + 2) + (m + 1) * D₁ + 2 ≤ p) :
    let m := Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar)
    let D₁ := (m - 1) * D
    let C₃ := 2 * e * (D₁ + 1) + 1
    S.card ≤ p ^ 2 + m * (1 + C₃ + D₁) * p := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨1⟩
  let D₁ : ℕ := (m - 1) * D
  let C₃ : ℕ := 2 * e * (D₁ + 1) + 1
  let n : ℕ := (p - 1) / (m * e) - D₁
  let M : ℕ := p / m + C₃
  let R : ℕ := p * n + M + (p + m + 1) * D₁
  let K_dim : ℕ := m * (M + 1)
  obtain ⟨hme_nD₁_lt, hdim_lt, hdeg_arith⟩ :=
    bombieri_param_bounds m e D p hm_pos he hp_large
  change m * e * (n + D₁) < p at hme_nD₁_lt
  change m * (R + 1) < K_dim * (n + 1) * m at hdim_lt
  change m * (n + D₁ + p * M + p * D₁) ≤ p ^ 2 + m * (1 + C₃ + D₁) * p at hdeg_arith
  have : CharP Lbar p :=
    charP_of_injective_algebraMap (algebraMap Kbar Lbar).injective p
  have hC_rat : ∀ c : Kbar,
      algebraMap Kbar Lbar c = algebraMap (RatFunc Kbar) Lbar (RatFunc.C c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Lbar]
    rfl
  let gen : ∀ r : ℕ, Fin (r + 1) × Fin m → Lbar := fun _ ij =>
    algebraMap (Polynomial Kbar) Lbar (Polynomial.X ^ (ij.1 : ℕ)) * z ^ (ij.2 : ℕ)
  let V : ℕ → Submodule Kbar Lbar := fun r => Submodule.span Kbar (Set.range (gen r))
  obtain ⟨⟨pb, hpb_gen, hpb_dim⟩, hgen_li, hV_finrank, hmem_of_poly, hpoly_of_mem,
      hval_lower_conj, hval_two_sided⟩ :=
    powerBasis_and_Vr_properties v e D hpoly_val z hz_inj hz_int hz_val
  have hv_const' : ∀ c : Kbar, c ≠ 0 → v (algebraMap Kbar Lbar c) = 1 := by
    intro c hc; rw [hC_rat]; exact hconst_val c hc
  have hv_res' : ∀ x y : Lbar, x ≠ 0 → y ≠ 0 → v x = v y →
      ∃ c : Kbar, v (x - algebraMap Kbar Lbar c * y) < v x := by
    intro x y hx hy hxy
    obtain ⟨c, hc⟩ := hres x y hx hy hxy
    exact ⟨c, by rwa [hC_rat]⟩
  have : FiniteDimensional Kbar (V M) :=
    Module.Finite.span_of_finite Kbar (Set.finite_range (gen M))
  obtain ⟨s, hs_mem, hs_inj⟩ :=
    exists_distinct_valOrd_of_subspace v hv_const' hv_res' K_dim (V M) (hV_finrank M)
  have hs_poly_ex : ∀ t : Fin K_dim, ∃ G : Polynomial (Polynomial Kbar),
      (∀ k ≥ m, G.coeff k = 0) ∧ (∀ k, (G.coeff k).natDegree ≤ M) ∧
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = s t :=
    fun t => hpoly_of_mem M (s t) (hs_mem t).1
  choose S_poly hS_deg hS_xdeg hS_eval using hs_poly_ex
  have hR_eq : p * n + p * D₁ + M + D₁ + m * (m - 1) * D = R := by
    dsimp only [R, D₁]; ring
  obtain ⟨B_poly, hB_deg, hB_xdeg, hb_exists_ne, hphi_zero⟩ :=
    bombieri_exists_auxiliary_polys p v e D n M R K_dim hpoly_val z hz_int hz_val Δ hΔ_ne
      hLagrange ψ hψ_poly hψz_int hψz_val s S_poly hS_deg hS_xdeg hS_eval
      (hgen_li n) (hV_finrank R) (hmem_of_poly R) hR_eq hdim_lt
  let b : Fin K_dim → Lbar := fun t =>
    Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))
  have hb_mem_Vn : ∀ t : Fin K_dim, b t ∈ V n := fun t =>
    hmem_of_poly n (B_poly t) (hB_deg t) (hB_xdeg t)
  have hΨ_ne : ∑ t : Fin K_dim, b t * (s t) ^ p ≠ 0 := by
    rcases hb_exists_ne with ⟨t₀, ht₀⟩
    apply sum_ne_zero_of_injOn_valOrd v Finset.univ (fun t : Fin K_dim => b t * (s t) ^ p)
    · refine ⟨t₀, Finset.mem_univ t₀, mul_ne_zero ht₀ (pow_ne_zero p (hs_mem t₀).2)⟩
    · intro t₁ _ t₂ _ h1_ne h2_ne hval_eq
      have hb1_ne : b t₁ ≠ 0 := left_ne_zero_of_mul h1_ne
      have hb2_ne : b t₂ ≠ 0 := left_ne_zero_of_mul h2_ne
      have hs1_ne : s t₁ ≠ 0 := (hs_mem t₁).2
      have hs2_ne : s t₂ ≠ 0 := (hs_mem t₂).2
      rw [valOrd_mul v hb1_ne (pow_ne_zero p hs1_ne), valOrd_pow v hs1_ne p,
        valOrd_mul v hb2_ne (pow_ne_zero p hs2_ne), valOrd_pow v hs2_ne p] at hval_eq
      have hbounds1 := hval_two_sided n (b t₁) (hb_mem_Vn t₁) hb1_ne
      have hbounds2 := hval_two_sided n (b t₂) (hb_mem_Vn t₂) hb2_ne
      have hdiff_eq : (p : ℤ) * (valOrd v (s t₁) - valOrd v (s t₂)) =
          valOrd v (b t₂) - valOrd v (b t₁) := by linarith
      have hm1 : (m - 1) * e * (n + D₁) + e * (n + D₁) = m * e * (n + D₁) := by
        have : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
        calc (m - 1) * e * (n + D₁) + e * (n + D₁)
            = ((m - 1) + 1) * e * (n + D₁) := by ring
          _ = m * e * (n + D₁) := by rw [this]
      have hdiff_le : valOrd v (b t₂) - valOrd v (b t₁) ≤ ((m * e * (n + D₁) : ℕ) : ℤ) := by
        have h1 : -((e * (n + D₁) : ℕ) : ℤ) ≤ valOrd v (b t₁) := hbounds1.1
        have h2 : valOrd v (b t₂) ≤ (((m - 1) * e * (n + D₁) : ℕ) : ℤ) := hbounds2.2
        omega
      have hdiff_ge : -((m * e * (n + D₁) : ℕ) : ℤ) ≤ valOrd v (b t₂) - valOrd v (b t₁) := by
        have h1 : valOrd v (b t₁) ≤ (((m - 1) * e * (n + D₁) : ℕ) : ℤ) := hbounds1.2
        have h2 : -((e * (n + D₁) : ℕ) : ℤ) ≤ valOrd v (b t₂) := hbounds2.1
        omega
      have hs_eq : valOrd v (s t₁) = valOrd v (s t₂) := by
        have hlt_p : ((m * e * (n + D₁) : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hme_nD₁_lt
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : valOrd v (s t₁) - valOrd v (s t₂) ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ valOrd v (s t₁) - valOrd v (s t₂) := by omega
          nlinarith
      exact hs_inj hs_eq
  have hphi_zero' : ∑ t : Fin K_dim,
      (Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar))) ^ p *
        ψ (Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))) = 0 := by
    simpa only [hS_eval] using hphi_zero
  have hSA := bombieri_specialize_vanishing p m K_dim hm_pos z P Δ hP_dvd ψ Q_ψ hψ_poly hQ_eval
    B_poly S_poly hS_deg hphi_zero' S hS_fix hS_Δ hS_P hS_Q
  have hΨ_ne' : ∑ t : Fin K_dim,
      Polynomial.eval z ((B_poly t).map (algebraMap (Polynomial Kbar) Lbar)) *
        (Polynomial.eval z ((S_poly t).map (algebraMap (Polynomial Kbar) Lbar))) ^ p ≠ 0 := by
    simpa only [hS_eval] using hΨ_ne
  exact bombieri_det_bound_and_card p v e D n M K_dim (p ^ 2 + m * (1 + C₃ + D₁) * p) he
    hpoly_val z pb hpb_gen hpb_dim P Δ hP_monic hP_deg hPz hP_sep hval_lower_conj
    B_poly S_poly hB_deg hB_xdeg hS_deg hS_xdeg hΨ_ne' S hS_Δ hS_P hSA hdeg_arith


/-
## Section 6: Coset Covering, Rationality Lifting, and Final Bombieri Lower Bound
-/

/-- In a splitting field `L / E` of a monic separable polynomial `f` of degree `d`,
the roots of `f` form a `Fin d`-indexed family `y` generating `L` over `E`
(so any automorphism fixing all `y i` is `1`), and `|Gal(L/E)| ≤ d!`. -/
private lemma splitting_roots_and_gal_card_le
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    (f : Polynomial E) (d : ℕ) (hf_monic : f.Monic) (hf_deg : f.natDegree = d)
    (hf_sep : f.Separable) [Polynomial.IsSplittingField E L f]
    [FiniteDimensional E L] [Fintype (L ≃ₐ[E] L)] :
    ∃ y : Fin d → L,
      (∀ i, Polynomial.aeval (y i) f = 0) ∧
      (∀ τ : L ≃ₐ[E] L, (∀ i, τ (y i) = y i) → τ = 1) ∧
      Fintype.card (L ≃ₐ[E] L) ≤ d.factorial := by
  classical
  let fL : Polynomial L := f.map (algebraMap E L)
  have hfL_monic : fL.Monic := hf_monic.map _
  have hfL_deg : fL.natDegree = d := by rw [hf_monic.natDegree_map, hf_deg]
  have hfL_sep : fL.Separable := hf_sep.map
  have hfL_splits : fL.Splits := Polynomial.IsSplittingField.splits L f
  have hroots_card : fL.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hfL_sep),
      ← hfL_splits.natDegree_eq_card_roots, hfL_deg]
  let e_fin : fL.roots.toFinset ≃ Fin d := Finset.equivFinOfCardEq hroots_card
  let y : Fin d → L := fun i => (e_fin.symm i).1
  have hy_root : ∀ i : Fin d, Polynomial.aeval (y i) f = 0 := by
    intro i
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots hfL_monic.ne_zero).mp (Multiset.mem_toFinset.mp (e_fin.symm i).2)
  have hy_inj : Function.Injective y := fun i₁ i₂ h => e_fin.symm.injective (Subtype.ext h)
  have hmem_roots : ∀ r : L, Polynomial.aeval r f = 0 → r ∈ fL.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL_monic.ne_zero]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hr
    exact hr
  have hy_surj : ∀ r : L, Polynomial.aeval r f = 0 → ∃ i : Fin d, y i = r := by
    intro r hr
    refine ⟨e_fin ⟨r, hmem_roots r hr⟩, ?_⟩
    simp [y]
  have hgen : ∀ τ : L ≃ₐ[E] L, (∀ i, τ (y i) = y i) → τ = 1 := by
    intro τ hτ
    let S : Subalgebra E L := AlgHom.equalizer τ.toAlgHom (AlgHom.id E L)
    have hsub : f.rootSet L ⊆ (S : Set L) := by
      intro r hr
      have hr0 : Polynomial.aeval r f = 0 :=
        (Polynomial.mem_rootSet_of_ne hf_monic.ne_zero).mp hr
      rcases hy_surj r hr0 with ⟨i, rfl⟩
      exact hτ i
    have htop : (⊤ : Subalgebra E L) ≤ S := by
      rw [← Polynomial.IsSplittingField.adjoin_rootSet L f]
      exact Algebra.adjoin_le hsub
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ S := htop (Algebra.mem_top)
    exact hx
  have hcard_le : Fintype.card (L ≃ₐ[E] L) ≤ d.factorial := by
    have hτ_root : ∀ (τ : L ≃ₐ[E] L) (i : Fin d), τ (y i) ∈ fL.roots.toFinset := by
      intro τ i
      apply hmem_roots
      have h1 := Polynomial.aeval_algHom_apply τ.toAlgHom (y i) f
      rw [hy_root i, map_zero] at h1
      exact h1
    let pfun : (L ≃ₐ[E] L) → Fin d → Fin d := fun τ i => e_fin ⟨τ (y i), hτ_root τ i⟩
    have hpfun_bij : ∀ τ : L ≃ₐ[E] L, Function.Bijective (pfun τ) := by
      intro τ
      rw [← Finite.injective_iff_bijective]
      intro i₁ i₂ h
      have h1 := congrArg Subtype.val (e_fin.injective h)
      exact hy_inj (τ.injective h1)
    let perm : (L ≃ₐ[E] L) → Equiv.Perm (Fin d) := fun τ => Equiv.ofBijective (pfun τ) (hpfun_bij τ)
    have hperm_inj : Function.Injective perm := by
      intro τ₁ τ₂ h
      have hfix : ∀ i : Fin d, (τ₂⁻¹ * τ₁) (y i) = y i := by
        intro i
        have hi : pfun τ₁ i = pfun τ₂ i := congrArg (fun σ : Equiv.Perm (Fin d) => σ i) h
        have h1 : τ₁ (y i) = τ₂ (y i) := congrArg Subtype.val (e_fin.injective hi)
        change τ₂.symm (τ₁ (y i)) = y i
        rw [h1, τ₂.symm_apply_apply]
      have hmul1 : τ₂⁻¹ * τ₁ = 1 := hgen (τ₂⁻¹ * τ₁) hfix
      calc τ₁ = τ₂ * (τ₂⁻¹ * τ₁) := by group
        _ = τ₂ * 1 := by rw [hmul1]
        _ = τ₂ := mul_one _
    calc Fintype.card (L ≃ₐ[E] L)
        ≤ Fintype.card (Equiv.Perm (Fin d)) := Fintype.card_le_of_injective perm hperm_inj
      _ = d.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  exact ⟨y, hy_root, hgen, hcard_le⟩

/-- Good `x₀ ∈ K` cardinality and coset covering:
if `P.map _ = ∏ τ, (X - C (τ z))` and `Q σ` lifts `Δ * σ (φ z)` for every `σ : Gal(Lbar/RatFunc Kbar)`,
then the `m * goodX.card` good pairs `(algebraMap K Kbar a₀, z₀)` are covered by the cosets `S_coset σ`. -/
private lemma coset_covering_and_goodX_card
    {K Kbar Lbar : Type*} [Field K] [Fintype K] [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar]
    [Algebra K Kbar] [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    [Fintype (Lbar ≃ₐ[RatFunc Kbar] Lbar)]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] (hcard : Fintype.card K = p ^ 2)
    (z : Lbar) (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = Fintype.card (Lbar ≃ₐ[RatFunc Kbar] Lbar))
    (hP_map : P.map (algebraMap (Polynomial Kbar) Lbar) =
      ∏ τ : (Lbar ≃ₐ[RatFunc Kbar] Lbar), (Polynomial.X - Polynomial.C (τ z)))
    (hΔ_ne : Δ ≠ 0)
    (hP_dvd : ∀ G : Polynomial (Polynomial Kbar),
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G)
    (hP_sep : ∀ x₀ : Kbar, Δ.eval x₀ ≠ 0 → (P.map (Polynomial.evalRingHom x₀)).Separable)
    (φ : Lbar ≃+* Lbar)
    (hφ_rat : ∀ r : RatFunc Kbar,
      φ (algebraMap (RatFunc Kbar) Lbar r) =
        algebraMap (RatFunc Kbar) Lbar (mapRatFuncEquiv (frobQEquiv Kbar p) r))
    (Q : (Lbar ≃ₐ[RatFunc Kbar] Lbar) → Polynomial (Polynomial Kbar))
    (hQ_eval : ∀ σ : Lbar ≃ₐ[RatFunc Kbar] Lbar,
      Polynomial.eval z ((Q σ).map (algebraMap (Polynomial Kbar) Lbar)) =
        algebraMap (Polynomial Kbar) Lbar Δ * σ (φ z)) :
    let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
    let m := Fintype.card N
    ∃ (allGood : Finset (Kbar × Kbar)) (S_coset : N → Finset (Kbar × Kbar)),
      m * p ^ 2 ≤ allGood.card + m * Δ.natDegree ∧
      allGood.card ≤ ∑ σ : N, (S_coset σ).card ∧
      (∀ σ : N, ∀ xy ∈ S_coset σ,
        (∃ a₀ : K, xy.1 = algebraMap K Kbar a₀) ∧
        frobQEquiv Kbar p xy.1 = xy.1 ∧
        Δ.eval xy.1 ≠ 0 ∧
        (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 ∧
        Δ.eval xy.1 * xy.2 ^ (p ^ 2) = ((Q σ).map (Polynomial.evalRingHom xy.1)).eval xy.2) := by
  classical
  let N := (Lbar ≃ₐ[RatFunc Kbar] Lbar)
  let m := Fintype.card N
  let frobQ : Kbar ≃+* Kbar := frobQEquiv Kbar p
  let frobQ_E : RatFunc Kbar ≃+* RatFunc Kbar := mapRatFuncEquiv frobQ
  let Δ_L : Lbar := algebraMap (Polynomial Kbar) Lbar Δ
  have hφ_poly : ∀ g : Polynomial Kbar,
      φ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map frobQ.toRingHom) := by
    intro g
    rw [IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar,
      hφ_rat, mapRatFuncEquiv_algebraMap,
      ← IsScalarTower.algebraMap_apply (Polynomial Kbar) (RatFunc Kbar) Lbar]
  have hφ_symm_rat : ∀ r : RatFunc Kbar,
      φ.symm (algebraMap (RatFunc Kbar) Lbar r) =
        algebraMap (RatFunc Kbar) Lbar (frobQ_E.symm r) := by
    intro r
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_rat, frobQ_E.apply_symm_apply]
  -- Define `goodX ⊆ K` and `allGood ⊆ Kbar × Kbar`.
  let goodX : Finset K := Finset.univ.filter (fun a₀ : K => Δ.eval (algebraMap K Kbar a₀) ≠ 0)
  let badX : Finset K := Finset.univ.filter (fun a₀ : K => Δ.eval (algebraMap K Kbar a₀) = 0)
  have hbad_card : badX.card ≤ Δ.natDegree := by
    have hsub : badX.image (algebraMap K Kbar) ⊆ Δ.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a₀, ha₀, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hΔ_ne]
      exact (Finset.mem_filter.mp ha₀).2
    calc badX.card = (badX.image (algebraMap K Kbar)).card :=
          (Finset.card_image_of_injective badX (algebraMap K Kbar).injective).symm
      _ ≤ Δ.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Δ.roots.card := Multiset.toFinset_card_le _
      _ ≤ Δ.natDegree := Polynomial.card_roots' Δ
  have hgood_card : p ^ 2 ≤ goodX.card + Δ.natDegree := by
    have hsplit : goodX.card + badX.card = Fintype.card K := by
      have hdisj : Disjoint goodX badX := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hunion : goodX ∪ badX = Finset.univ := by
        ext a
        simp only [goodX, badX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (em _).symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  let fiber : K → Finset (Kbar × Kbar) := fun a₀ =>
    ((P.map (Polynomial.evalRingHom (algebraMap K Kbar a₀))).roots.toFinset).image
      (fun z₀ => (algebraMap K Kbar a₀, z₀))
  let allGood : Finset (Kbar × Kbar) := goodX.biUnion fiber
  have hfiber_card : ∀ a₀ ∈ goodX, (fiber a₀).card = m := by
    intro a₀ ha₀
    let Px : Polynomial Kbar := P.map (Polynomial.evalRingHom (algebraMap K Kbar a₀))
    have hPx_monic : Px.Monic := hP_monic.map _
    have hPx_deg : Px.natDegree = m := by rw [hP_monic.natDegree_map, hP_deg]
    have hPx_sep : Px.Separable := hP_sep _ (Finset.mem_filter.mp ha₀).2
    have hPx_splits : Px.Splits := IsAlgClosed.splits Px
    have hinj : Function.Injective (fun z₀ : Kbar => (algebraMap K Kbar a₀, z₀)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [Finset.card_image_of_injective _ hinj,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPx_sep),
      ← hPx_splits.natDegree_eq_card_roots, hPx_deg]
  have hallGood_card : allGood.card = m * goodX.card := by
    have hdisj : Set.PairwiseDisjoint (goodX : Set K) fiber := by
      intro a₁ _ a₂ _ hne
      change Disjoint (fiber a₁) (fiber a₂)
      rw [Finset.disjoint_left]
      intro xy h1 h2
      rcases Finset.mem_image.mp h1 with ⟨z₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨z₂, _, heq⟩
      exact hne ((algebraMap K Kbar).injective (congrArg Prod.fst heq).symm)
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun a₀ ha₀ => hfiber_card a₀ ha₀),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hm_p2 : m * p ^ 2 ≤ allGood.card + m * Δ.natDegree := by
    rw [hallGood_card, ← Nat.mul_add]
    exact Nat.mul_le_mul_left m hgood_card
  have hallGood_props : ∀ xy ∈ allGood,
      (∃ a₀ : K, xy.1 = algebraMap K Kbar a₀) ∧
      frobQ xy.1 = xy.1 ∧
      Δ.eval xy.1 ≠ 0 ∧
      (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨a₀, ha₀, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨z₀, hz₀, rfl⟩
    refine ⟨⟨a₀, rfl⟩, frobQEquiv_algebraMap hcard a₀, (Finset.mem_filter.mp ha₀).2, ?_⟩
    have hmon : (P.map (Polynomial.evalRingHom (algebraMap K Kbar a₀))).Monic := hP_monic.map _
    exact (Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hz₀)
  -- Conjugation bijection `conjEquiv : N ≃ N` satisfying `(conjEquiv τ) (φ z) = φ (τ z)`.
  let conjTo : N → N := fun τ =>
    { toRingEquiv := φ.symm.trans (τ.toRingEquiv.trans φ)
      commutes' := fun r => by
        change φ (τ (φ.symm (algebraMap (RatFunc Kbar) Lbar r))) = algebraMap (RatFunc Kbar) Lbar r
        rw [hφ_symm_rat, τ.commutes, hφ_rat, frobQ_E.apply_symm_apply] }
  let conjInv : N → N := fun σ =>
    { toRingEquiv := φ.trans (σ.toRingEquiv.trans φ.symm)
      commutes' := fun r => by
        change φ.symm (σ (φ (algebraMap (RatFunc Kbar) Lbar r))) = algebraMap (RatFunc Kbar) Lbar r
        rw [hφ_rat, σ.commutes, hφ_symm_rat, frobQ_E.symm_apply_apply] }
  let conjEquiv : N ≃ N :=
    { toFun := conjTo
      invFun := conjInv
      left_inv := fun τ => by
        apply AlgEquiv.ext; intro x
        change φ.symm (φ (τ (φ.symm (φ x)))) = τ x
        rw [φ.symm_apply_apply, φ.symm_apply_apply]
      right_inv := fun σ => by
        apply AlgEquiv.ext; intro x
        change φ (φ.symm (σ (φ (φ.symm x)))) = σ x
        rw [φ.apply_symm_apply, φ.apply_symm_apply] }
  -- Polynomial identity `G_W` in `(Kbar[X][Z])[W]` vanishing when evaluated at `Z = z`.
  let P_q : Polynomial (Polynomial Kbar) := P.map (Polynomial.mapRingHom frobQ.toRingHom)
  let G_W : Polynomial (Polynomial (Polynomial Kbar)) :=
    Polynomial.C (Polynomial.C (Δ ^ m)) * P_q.map Polynomial.C -
      ∏ σ : N, (Polynomial.C (Polynomial.C Δ) * Polynomial.X - Polynomial.C (Q σ))
  let ev_z : Polynomial (Polynomial Kbar) →+* Lbar :=
    (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap (Polynomial Kbar) Lbar))
  have hev_z_C : ev_z.comp Polynomial.C = algebraMap (Polynomial Kbar) Lbar := by
    apply RingHom.ext
    intro g
    simp [ev_z]
  have hGW_z : G_W.map ev_z = 0 := by
    have hPq_L : P_q.map (algebraMap (Polynomial Kbar) Lbar) =
        ∏ σ : N, (Polynomial.X - Polynomial.C (σ (φ z))) := by
      have h1 : P_q.map (algebraMap (Polynomial Kbar) Lbar) =
          (P.map (algebraMap (Polynomial Kbar) Lbar)).map φ.toRingHom := by
        rw [Polynomial.map_map, Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro g
        exact (hφ_poly g).symm
      rw [h1, hP_map, Polynomial.map_prod]
      refine Fintype.prod_equiv conjEquiv _ _ (fun τ => ?_)
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X - Polynomial.C (φ (τ z)) =
        Polynomial.X - Polynomial.C (φ (τ (φ.symm (φ z))))
      rw [φ.symm_apply_apply]
    have hLHS : (Polynomial.C (Polynomial.C (Δ ^ m)) * P_q.map Polynomial.C).map ev_z =
        ∏ σ : N, (Polynomial.C Δ_L * Polynomial.X - Polynomial.C (Δ_L * σ (φ z))) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hev_z_C, hPq_L]
      have hC_Δm : ev_z (Polynomial.C (Δ ^ m)) = Δ_L ^ m := by
        change (ev_z.comp Polynomial.C) (Δ ^ m) = Δ_L ^ m
        rw [hev_z_C, map_pow]
      rw [hC_Δm]
      have hprod_C : Polynomial.C (Δ_L ^ m) = ∏ _σ : N, Polynomial.C Δ_L := by
        rw [Finset.prod_const, Finset.card_univ, map_pow]
      rw [hprod_C, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro σ _
      rw [mul_sub, ← map_mul]
    have hRHS : (∏ σ : N, (Polynomial.C (Polynomial.C Δ) * Polynomial.X - Polynomial.C (Q σ))).map ev_z =
        ∏ σ : N, (Polynomial.C Δ_L * Polynomial.X - Polynomial.C (Δ_L * σ (φ z))) := by
      rw [Polynomial.map_prod]
      apply Finset.prod_congr rfl
      intro σ _
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_C]
      have hCΔ : ev_z (Polynomial.C Δ) = Δ_L := by
        change (ev_z.comp Polynomial.C) Δ = Δ_L
        rw [hev_z_C]
      rw [hCΔ]
      congr 2
      exact hQ_eval σ
    rw [Polynomial.map_sub, hLHS, hRHS, sub_self]
  have hP_dvd_GW : ∀ k : ℕ, P ∣ G_W.coeff k := by
    intro k
    apply hP_dvd
    have hk : (G_W.map ev_z).coeff k = 0 := by rw [hGW_z, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hk
    exact hk
  -- Define coset subsets and prove `allGood ⊆ Finset.univ.biUnion S_coset`.
  let S_coset : N → Finset (Kbar × Kbar) := fun σ =>
    allGood.filter (fun xy =>
      Δ.eval xy.1 * xy.2 ^ (p ^ 2) = ((Q σ).map (Polynomial.evalRingHom xy.1)).eval xy.2)
  have hallGood_sub : allGood ⊆ Finset.univ.biUnion S_coset := by
    intro xy hxy
    obtain ⟨_, hfix, _, hPxy⟩ := hallGood_props xy hxy
    let ev_xy : Polynomial (Polynomial Kbar) →+* Kbar :=
      (Polynomial.evalRingHom xy.2).comp (Polynomial.mapRingHom (Polynomial.evalRingHom xy.1))
    have hev_xy_C : ev_xy.comp Polynomial.C = Polynomial.evalRingHom xy.1 := by
      apply RingHom.ext
      intro g
      simp [ev_xy]
    have hGW_xy : G_W.map ev_xy = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      rcases hP_dvd_GW k with ⟨R, hR⟩
      rw [hR, map_mul]
      have hP0 : ev_xy P = 0 := hPxy
      rw [hP0, zero_mul]
    have hPq_xy : (P_q.map (Polynomial.evalRingHom xy.1)).eval (xy.2 ^ (p ^ 2)) = 0 := by
      have hcomm : (Polynomial.evalRingHom xy.1).comp (Polynomial.mapRingHom frobQ.toRingHom) =
          frobQ.toRingHom.comp (Polynomial.evalRingHom xy.1) := by
        apply RingHom.ext
        intro g
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
        have h1 := Polynomial.eval_map_apply frobQ.toRingHom xy.1 (p := g)
        rw [show frobQ.toRingHom xy.1 = xy.1 from hfix] at h1
        exact h1
      have hmap : P_q.map (Polynomial.evalRingHom xy.1) =
          (P.map (Polynomial.evalRingHom xy.1)).map frobQ.toRingHom := by
        rw [Polynomial.map_map, hcomm, ← Polynomial.map_map]
      rw [hmap, ← frobQEquiv_apply (Kbar := Kbar) p xy.2, show frobQEquiv Kbar p = frobQ from rfl]
      change ((P.map (Polynomial.evalRingHom xy.1)).map frobQ.toRingHom).eval (frobQ.toRingHom xy.2) = 0
      rw [Polynomial.eval_map_apply, hPxy, map_zero]
    have heval_zero : (G_W.map ev_xy).eval (xy.2 ^ (p ^ 2)) = 0 := by
      rw [hGW_xy, Polynomial.eval_zero]
    simp only [G_W, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      Polynomial.map_prod, Polynomial.map_X, hev_xy_C, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, hPq_xy, mul_zero, zero_sub,
      neg_eq_zero] at heval_zero
    rw [Finset.prod_eq_zero_iff] at heval_zero
    rcases heval_zero with ⟨σ, _, hσ⟩
    have hCΔ : ev_xy (Polynomial.C Δ) = Δ.eval xy.1 := by
      change (ev_xy.comp Polynomial.C) Δ = Δ.eval xy.1
      rw [hev_xy_C]
      rfl
    rw [hCΔ] at hσ
    rw [Finset.mem_biUnion]
    refine ⟨σ, Finset.mem_univ σ, Finset.mem_filter.mpr ⟨hxy, sub_eq_zero.mp hσ⟩⟩
  have hcover_card : allGood.card ≤ ∑ σ : N, (S_coset σ).card :=
    le_trans (Finset.card_le_card hallGood_sub) Finset.card_biUnion_le
  refine ⟨allGood, S_coset, hm_p2, hcover_card, ?_⟩
  intro σ xy hxy
  rcases Finset.mem_filter.mp hxy with ⟨hgood, hQxy⟩
  obtain ⟨ha₀, hfix, hΔxy, hPxy⟩ := hallGood_props xy hgood
  exact ⟨ha₀, hfix, hΔxy, hPxy, hQxy⟩

/-- Rationality lifting on the identity coset `S₁` (corresponding to `φ` fixing the root `y₀`):
every `(x₀, z₀) ∈ S₁` produces a `K`-rational affine point of `F(X, Y) = 0`, with fiber size `≤ m`. -/
private lemma coset_one_card_le_mul_curve_points
    {K Kbar Lbar : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field Kbar] [IsAlgClosed Kbar] [DecidableEq Kbar] [Algebra K Kbar]
    [Field Lbar] [Algebra (RatFunc Kbar) Lbar] [Algebra (Polynomial Kbar) Lbar]
    [IsScalarTower (Polynomial Kbar) (RatFunc Kbar) Lbar]
    (p : ℕ) [Fact p.Prime] [CharP Kbar p] (hcard : Fintype.card K = p ^ 2)
    (F : Polynomial (Polynomial K)) (hF_monic : F.Monic)
    (m : ℕ) (hm_pos : 1 ≤ m)
    (z y₀ : Lbar)
    (hy₀_root : Polynomial.aeval y₀
      ((F.map (Polynomial.mapRingHom (algebraMap K Kbar))).map
        (algebraMap (Polynomial Kbar) (RatFunc Kbar))) = 0)
    (P : Polynomial (Polynomial Kbar)) (Δ : Polynomial Kbar)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = m)
    (hP_dvd : ∀ G : Polynomial (Polynomial Kbar),
      Polynomial.eval z (G.map (algebraMap (Polynomial Kbar) Lbar)) = 0 → P ∣ G)
    (φ : Lbar ≃+* Lbar)
    (hφ_poly : ∀ g : Polynomial Kbar,
      φ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map (frobQEquiv Kbar p).toRingHom))
    (hφ_y₀ : φ y₀ = y₀)
    (Q₁ R_y : Polynomial (Polynomial Kbar))
    (hQ₁_eval : Polynomial.eval z (Q₁.map (algebraMap (Polynomial Kbar) Lbar)) =
      algebraMap (Polynomial Kbar) Lbar Δ * φ z)
    (hRy_deg : ∀ k ≥ m, R_y.coeff k = 0)
    (hRy_eval : Polynomial.eval z (R_y.map (algebraMap (Polynomial Kbar) Lbar)) =
      algebraMap (Polynomial Kbar) Lbar Δ * y₀)
    (S₁ : Finset (Kbar × Kbar))
    (hS₁ : ∀ xy ∈ S₁,
      (∃ a₀ : K, xy.1 = algebraMap K Kbar a₀) ∧
      frobQEquiv Kbar p xy.1 = xy.1 ∧
      Δ.eval xy.1 ≠ 0 ∧
      (P.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0 ∧
      Δ.eval xy.1 * xy.2 ^ (p ^ 2) = (Q₁.map (Polynomial.evalRingHom xy.1)).eval xy.2) :
    S₁.card ≤ m * (Finset.univ.filter (fun xy : K × K =>
      (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card := by
  classical
  let frobQ : Kbar ≃+* Kbar := frobQEquiv Kbar p
  let Δ_L : Lbar := algebraMap (Polynomial Kbar) Lbar Δ
  let F_Kbar : Polynomial (Polynomial Kbar) := F.map (Polynomial.mapRingHom (algebraMap K Kbar))
  let d : ℕ := F.natDegree
  have hFK_monic : F_Kbar.Monic := hF_monic.map _
  have hFK_deg : F_Kbar.natDegree = d := hF_monic.natDegree_map _
  have hy₀_eval : Polynomial.eval y₀ (F_Kbar.map (algebraMap (Polynomial Kbar) Lbar)) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq (Polynomial Kbar) (RatFunc Kbar) Lbar] at hy₀_root
    exact hy₀_root
  -- Polynomial `H_F` witnessing `F_Kbar(x₀, R_y(x₀, z₀) / Δ(x₀)) = 0`.
  let H_F : Polynomial (Polynomial Kbar) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (F_Kbar.coeff i * Δ ^ (d - i)) * R_y ^ i
  have hHF_z : Polynomial.eval z (H_F.map (algebraMap (Polynomial Kbar) Lbar)) = 0 := by
    have heval : Polynomial.eval z (H_F.map (algebraMap (Polynomial Kbar) Lbar)) =
        Δ_L ^ d * Polynomial.eval y₀ (F_Kbar.map (algebraMap (Polynomial Kbar) Lbar)) := by
      conv_rhs => rw [Polynomial.as_sum_range' F_Kbar (d + 1) (by omega)]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, H_F, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, hRy_eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_pow]
      have hpow : Δ_L ^ (d - i) * Δ_L ^ i = Δ_L ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      calc algebraMap (Polynomial Kbar) Lbar (F_Kbar.coeff i) * Δ_L ^ (d - i) *
            (Δ_L ^ i * y₀ ^ i)
          = (Δ_L ^ (d - i) * Δ_L ^ i) *
            (algebraMap (Polynomial Kbar) Lbar (F_Kbar.coeff i) * y₀ ^ i) := by ring
        _ = Δ_L ^ d * (algebraMap (Polynomial Kbar) Lbar (F_Kbar.coeff i) * y₀ ^ i) := by rw [hpow]
    rw [heval, hy₀_eval, mul_zero]
  have hP_dvd_HF : P ∣ H_F := hP_dvd H_F hHF_z
  -- Polynomial `H_rat` witnessing `(R_y(x₀, z₀) / Δ(x₀)) ^ (p ^ 2) = R_y(x₀, z₀) / Δ(x₀)`.
  let H_rat : Polynomial (Polynomial Kbar) :=
    (∑ l : Fin m,
        Polynomial.C (((R_y.coeff (l : ℕ)).map frobQ.toRingHom) * Δ ^ (m - 1 - (l : ℕ))) *
          Q₁ ^ (l : ℕ)) * Polynomial.C Δ -
      Polynomial.C (Δ.map frobQ.toRingHom * Δ ^ (m - 1)) * R_y
  have hHrat_z : Polynomial.eval z (H_rat.map (algebraMap (Polynomial Kbar) Lbar)) = 0 := by
    have hφ_Ry : φ (Polynomial.eval z (R_y.map (algebraMap (Polynomial Kbar) Lbar))) =
        ∑ l : Fin m,
          algebraMap (Polynomial Kbar) Lbar ((R_y.coeff (l : ℕ)).map frobQ.toRingHom) *
            (φ z) ^ (l : ℕ) := by
      conv_lhs => rw [poly_eq_sum_fin_of_coeff_eq_zero m R_y hRy_deg]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, hφ_poly]
      rfl
    have hfirst : Polynomial.eval z
        ((∑ l : Fin m,
            Polynomial.C (((R_y.coeff (l : ℕ)).map frobQ.toRingHom) * Δ ^ (m - 1 - (l : ℕ))) *
              Q₁ ^ (l : ℕ)).map (algebraMap (Polynomial Kbar) Lbar)) =
        Δ_L ^ (m - 1) * (algebraMap (Polynomial Kbar) Lbar (Δ.map frobQ.toRingHom) * y₀) := by
      have h1 : φ (Polynomial.eval z (R_y.map (algebraMap (Polynomial Kbar) Lbar))) =
          algebraMap (Polynomial Kbar) Lbar (Δ.map frobQ.toRingHom) * y₀ := by
        rw [hRy_eval, map_mul, hφ_poly, hφ_y₀]
      rw [← h1, hφ_Ry]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        map_mul, map_pow, hQ₁_eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hl_le : (l : ℕ) ≤ m - 1 := by omega
      have hpow : Δ_L ^ (m - 1 - (l : ℕ)) * Δ_L ^ (l : ℕ) = Δ_L ^ (m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hl_le]
      rw [mul_pow]
      calc algebraMap (Polynomial Kbar) Lbar ((R_y.coeff (l : ℕ)).map frobQ.toRingHom) *
            Δ_L ^ (m - 1 - (l : ℕ)) * (Δ_L ^ (l : ℕ) * (φ z) ^ (l : ℕ))
          = (Δ_L ^ (m - 1 - (l : ℕ)) * Δ_L ^ (l : ℕ)) *
            (algebraMap (Polynomial Kbar) Lbar ((R_y.coeff (l : ℕ)).map frobQ.toRingHom) *
              (φ z) ^ (l : ℕ)) := by ring
        _ = Δ_L ^ (m - 1) *
            (algebraMap (Polynomial Kbar) Lbar ((R_y.coeff (l : ℕ)).map frobQ.toRingHom) *
              (φ z) ^ (l : ℕ)) := by rw [hpow]
    dsimp only [H_rat]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, hfirst, map_mul, map_pow, hRy_eval]
    change Δ_L ^ (m - 1) * (algebraMap (Polynomial Kbar) Lbar (Δ.map frobQ.toRingHom) * y₀) * Δ_L -
        algebraMap (Polynomial Kbar) Lbar (Δ.map frobQ.toRingHom) * Δ_L ^ (m - 1) * (Δ_L * y₀) = 0
    ring
  have hP_dvd_Hrat : P ∣ H_rat := hP_dvd H_rat hHrat_z
  -- Lift each `xy ∈ S₁` to a `K`-rational point `(a₀, yK)` of `F`.
  let C_K : Finset (K × K) :=
    Finset.univ.filter (fun ab : K × K => (F.map (Polynomial.evalRingHom ab.1)).eval ab.2 = 0)
  have hpoint_ex : ∀ xy ∈ S₁, ∃ ab : K × K,
      xy.1 = algebraMap K Kbar ab.1 ∧ ab ∈ C_K := by
    intro xy hxy
    obtain ⟨⟨a₀, ha₀⟩, hfix, hΔxy, hPxy, hQxy⟩ := hS₁ xy hxy
    let ev := Polynomial.evalRingHom xy.1
    let Δ_v : Kbar := Δ.eval xy.1
    let Ry_v : Kbar := (R_y.map ev).eval xy.2
    let y_val : Kbar := Ry_v / Δ_v
    have hRy_eq : Ry_v = Δ_v * y_val := by
      dsimp only [y_val]; rw [mul_div_cancel₀ _ hΔxy]
    -- Step A: `F_Kbar(xy.1, y_val) = 0`.
    have hFy_zero : (F_Kbar.map ev).eval y_val = 0 := by
      have hHF_xy : (H_F.map ev).eval xy.2 = 0 := by
        rcases hP_dvd_HF with ⟨U, hU⟩
        rw [hU, Polynomial.map_mul, Polynomial.eval_mul, hPxy, zero_mul]
      have hHF_expand : (H_F.map ev).eval xy.2 = Δ_v ^ d * (F_Kbar.map ev).eval y_val := by
        conv_rhs => rw [Polynomial.as_sum_range' F_Kbar (d + 1) (by omega)]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, H_F, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          ev, Polynomial.coe_evalRingHom, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        change (F_Kbar.coeff i).eval xy.1 * Δ_v ^ (d - i) * Ry_v ^ i =
          Δ_v ^ d * ((F_Kbar.coeff i).eval xy.1 * y_val ^ i)
        rw [hRy_eq, mul_pow]
        have hpow : Δ_v ^ (d - i) * Δ_v ^ i = Δ_v ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hid]
        calc (F_Kbar.coeff i).eval xy.1 * Δ_v ^ (d - i) * (Δ_v ^ i * y_val ^ i)
            = (Δ_v ^ (d - i) * Δ_v ^ i) * ((F_Kbar.coeff i).eval xy.1 * y_val ^ i) := by ring
          _ = Δ_v ^ d * ((F_Kbar.coeff i).eval xy.1 * y_val ^ i) := by rw [hpow]
      rw [hHF_expand] at hHF_xy
      exact (mul_eq_zero.mp hHF_xy).resolve_left (pow_ne_zero d hΔxy)
    -- Step B: `y_val ^ (p ^ 2) = y_val`.
    have hy_powq : y_val ^ (p ^ 2) = y_val := by
      have hHrat_xy : (H_rat.map ev).eval xy.2 = 0 := by
        rcases hP_dvd_Hrat with ⟨U, hU⟩
        rw [hU, Polynomial.map_mul, Polynomial.eval_mul, hPxy, zero_mul]
      have hfrobQ_eval : ∀ g : Polynomial Kbar,
          (g.map frobQ.toRingHom).eval xy.1 = (g.eval xy.1) ^ (p ^ 2) := by
        intro g
        have h1 := Polynomial.eval_map_apply frobQ.toRingHom xy.1 (p := g)
        rw [show frobQ.toRingHom xy.1 = xy.1 from hfix] at h1
        rw [h1]
        exact frobQEquiv_apply p (g.eval xy.1)
      have hRy_powq :
          ∑ l : Fin m,
            ((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 * (xy.2 ^ (p ^ 2)) ^ (l : ℕ) =
          Ry_v ^ (p ^ 2) := by
        dsimp only [Ry_v]
        conv_rhs => rw [poly_eq_sum_fin_of_coeff_eq_zero m R_y hRy_deg]
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, ev, Polynomial.coe_evalRingHom]
        conv_rhs => rw [sq, pow_mul, sum_pow_char p, sum_pow_char p]
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← sq, hfrobQ_eval, ← pow_mul,
          mul_comm (p ^ 2), pow_mul, ← sq]
      have hHrat_expand : (H_rat.map ev).eval xy.2 =
          Δ_v ^ (m - 1) * (Ry_v ^ (p ^ 2) * Δ_v - Δ_v ^ (p ^ 2) * Ry_v) := by
        have hsum_eq :
            (∑ l : Fin m,
              (((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 * Δ_v ^ (m - 1 - (l : ℕ))) *
                ((Q₁.map ev).eval xy.2) ^ (l : ℕ)) =
            Δ_v ^ (m - 1) * Ry_v ^ (p ^ 2) := by
          rw [← hRy_powq, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          have hQxy' : (Q₁.map ev).eval xy.2 = Δ_v * xy.2 ^ (p ^ 2) := hQxy.symm
          rw [hQxy', mul_pow]
          have hl_le : (l : ℕ) ≤ m - 1 := by omega
          have hpow : Δ_v ^ (m - 1 - (l : ℕ)) * Δ_v ^ (l : ℕ) = Δ_v ^ (m - 1) := by
            rw [← pow_add, Nat.sub_add_cancel hl_le]
          calc ((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 * Δ_v ^ (m - 1 - (l : ℕ)) *
                (Δ_v ^ (l : ℕ) * (xy.2 ^ (p ^ 2)) ^ (l : ℕ))
              = (Δ_v ^ (m - 1 - (l : ℕ)) * Δ_v ^ (l : ℕ)) *
                (((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
                  (xy.2 ^ (p ^ 2)) ^ (l : ℕ)) := by ring
            _ = Δ_v ^ (m - 1) *
                (((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 *
                  (xy.2 ^ (p ^ 2)) ^ (l : ℕ)) := by rw [hpow]
        simp only [H_rat, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_sum, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow,
          ev, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow]
        change (∑ l : Fin m,
              ((R_y.coeff (l : ℕ)).map frobQ.toRingHom).eval xy.1 * Δ_v ^ (m - 1 - (l : ℕ)) *
                ((Q₁.map ev).eval xy.2) ^ (l : ℕ)) * Δ_v -
            ((Δ.map frobQ.toRingHom).eval xy.1 * Δ_v ^ (m - 1)) * Ry_v =
          Δ_v ^ (m - 1) * (Ry_v ^ (p ^ 2) * Δ_v - Δ_v ^ (p ^ 2) * Ry_v)
        rw [hsum_eq, hfrobQ_eval Δ]
        change Δ_v ^ (m - 1) * Ry_v ^ (p ^ 2) * Δ_v - Δ_v ^ (p ^ 2) * Δ_v ^ (m - 1) * Ry_v = _
        ring
      rw [hHrat_expand] at hHrat_xy
      have hdiff0 : Ry_v ^ (p ^ 2) * Δ_v - Δ_v ^ (p ^ 2) * Ry_v = 0 :=
        (mul_eq_zero.mp hHrat_xy).resolve_left (pow_ne_zero _ hΔxy)
      have heq_cross : Ry_v ^ (p ^ 2) * Δ_v = Ry_v * Δ_v ^ (p ^ 2) := by
        rw [mul_comm (Δ_v ^ (p ^ 2))] at hdiff0
        exact sub_eq_zero.mp hdiff0
      dsimp only [y_val]
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ hΔxy) hΔxy]
      exact heq_cross
    -- Step C: Lift `y_val` to `yK : K` and verify `(a₀, yK) ∈ C_K`.
    obtain ⟨yK, hyK⟩ := mem_range_algebraMap_of_pow_sq_eq (Fact.out : p.Prime) hcard hy_powq
    refine ⟨(a₀, yK), ha₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    apply (algebraMap K Kbar).injective
    rw [map_zero]
    have hcomm : (Polynomial.evalRingHom (algebraMap K Kbar a₀)).comp
        (Polynomial.mapRingHom (algebraMap K Kbar)) =
        (algebraMap K Kbar).comp (Polynomial.evalRingHom a₀) := by
      apply RingHom.ext
      intro g
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
      exact Polynomial.eval_map_apply (algebraMap K Kbar) a₀ (p := g)
    have hFmap : F_Kbar.map (Polynomial.evalRingHom (algebraMap K Kbar a₀)) =
        (F.map (Polynomial.evalRingHom a₀)).map (algebraMap K Kbar) := by
      dsimp only [F_Kbar]
      rw [Polynomial.map_map, hcomm, ← Polynomial.map_map]
    rw [← Polynomial.eval_map_apply (algebraMap K Kbar) yK, ← hFmap, ← ha₀, hyK]
    exact hFy_zero
  -- Define `proj : Kbar × Kbar → K × K` mapping `S₁` into `C_K` with fiber size `≤ m`.
  let proj : Kbar × Kbar → K × K := fun xy =>
    if h : xy ∈ S₁ then (hpoint_ex xy h).choose else (0, 0)
  have hproj : ∀ xy (h : xy ∈ S₁), xy.1 = algebraMap K Kbar (proj xy).1 ∧ proj xy ∈ C_K := by
    intro xy h
    simp only [proj, dif_pos h]
    exact (hpoint_ex xy h).choose_spec
  have himg_sub : S₁.image proj ⊆ C_K := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨xy, hxy, rfl⟩
    exact (hproj xy hxy).2
  have hfiber_le : ∀ ab ∈ S₁.image proj, (S₁.filter (fun xy => proj xy = ab)).card ≤ m := by
    intro ab _
    let Px : Polynomial Kbar := P.map (Polynomial.evalRingHom (algebraMap K Kbar ab.1))
    have hPx_monic : Px.Monic := hP_monic.map _
    have hPx_deg : Px.natDegree = m := by rw [hP_monic.natDegree_map, hP_deg]
    let fib := S₁.filter (fun xy => proj xy = ab)
    have hsnd_inj : Set.InjOn Prod.snd (fib : Set (Kbar × Kbar)) := by
      intro xy₁ h₁ xy₂ h₂ hsnd
      rcases Finset.mem_filter.mp h₁ with ⟨hxy₁, hp₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨hxy₂, hp₂⟩
      have hx₁ : xy₁.1 = algebraMap K Kbar ab.1 := by rw [← hp₁]; exact (hproj xy₁ hxy₁).1
      have hx₂ : xy₂.1 = algebraMap K Kbar ab.1 := by rw [← hp₂]; exact (hproj xy₂ hxy₂).1
      exact Prod.ext (hx₁.trans hx₂.symm) hsnd
    have hsnd_sub : fib.image Prod.snd ⊆ Px.roots.toFinset := by
      intro z₀ hz₀
      rcases Finset.mem_image.mp hz₀ with ⟨xy, hxy, rfl⟩
      rcases Finset.mem_filter.mp hxy with ⟨hS, hp⟩
      have hx : xy.1 = algebraMap K Kbar ab.1 := by rw [← hp]; exact (hproj xy hS).1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPx_monic.ne_zero]
      have hP0 := (hS₁ xy hS).2.2.2.1
      rwa [hx] at hP0
    calc fib.card = (fib.image Prod.snd).card := (Finset.card_image_of_injOn hsnd_inj).symm
      _ ≤ Px.roots.toFinset.card := Finset.card_le_card hsnd_sub
      _ ≤ Px.roots.card := Multiset.toFinset_card_le _
      _ ≤ Px.natDegree := Polynomial.card_roots' Px
      _ = m := hPx_deg
  calc S₁.card ≤ m * (S₁.image proj).card := Finset.card_le_mul_card_image S₁ m hfiber_le
    _ ≤ m * C_K.card := Nat.mul_le_mul_left m (Finset.card_le_card himg_sub)

/-- Core driver of the Zero-Riemann-Roch Bombieri plane curve lower bound,
parameterized over a splitting field `Lbar` of `F_Ebar / RatFunc Kbar`. -/
private lemma plane_curve_points_lower_bound_of_splitting
    (D p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hcard : Fintype.card K = p ^ 2)
    (F : Polynomial (Polynomial K))
    (hF_monic : F.Monic) (hF_deg_pos : 1 ≤ F.natDegree) (hF_deg_le : F.natDegree ≤ D)
    (hF_xdeg : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF_irred : Irreducible (F.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (Lbar : Type) [Field Lbar]
    [Algebra (RatFunc (AlgebraicClosure K)) Lbar]
    [Algebra (Polynomial (AlgebraicClosure K)) Lbar]
    [Algebra (AlgebraicClosure K) Lbar]
    [IsScalarTower (Polynomial (AlgebraicClosure K)) (RatFunc (AlgebraicClosure K)) Lbar]
    [IsScalarTower (AlgebraicClosure K) (RatFunc (AlgebraicClosure K)) Lbar]
    [Polynomial.IsSplittingField (RatFunc (AlgebraicClosure K)) Lbar
      ((F.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K)))).map
        (algebraMap (Polynomial (AlgebraicClosure K)) (RatFunc (AlgebraicClosure K))))]
    (hp_large :
      let M₀ := D.factorial
      let D_max := (M₀ - 1) * D
      2 * M₀ * M₀ * (D_max + 2) + (M₀ + 1) * D_max + M₀ + D + 2 ≤ p) :
    let M₀ := D.factorial
    let D_max := (M₀ - 1) * D
    let C₃_max := 2 * M₀ * (D_max + 1) + 1
    let C := M₀ * M₀ * (1 + C₃_max + D_max) + M₀ * M₀ * D_max
    p ^ 2 ≤ D.factorial *
      (Finset.univ.filter (fun xy : K × K =>
        (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card + C * p := by
  classical
  let Kbar := AlgebraicClosure K
  let Ebar := RatFunc Kbar
  let F_Kbar : Polynomial (Polynomial Kbar) := F.map (Polynomial.mapRingHom (algebraMap K Kbar))
  let F_Ebar : Polynomial Ebar := F_Kbar.map (algebraMap (Polynomial Kbar) Ebar)
  let d : ℕ := F.natDegree
  let M₀ : ℕ := D.factorial
  let D_max : ℕ := (M₀ - 1) * D
  let C₃_max : ℕ := 2 * M₀ * (D_max + 1) + 1
  let C : ℕ := M₀ * M₀ * (1 + C₃_max + D_max) + M₀ * M₀ * D_max
  change 2 * M₀ * M₀ * (D_max + 2) + (M₀ + 1) * D_max + M₀ + D + 2 ≤ p at hp_large
  -- Step 1: Characteristics, monicity, irreducibility, separability, Galois extension.
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_card_sq hp hcard
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have : CharP Ebar p := charP_of_injective_algebraMap (algebraMap Kbar Ebar).injective p
  have : CharP Lbar p := charP_of_injective_algebraMap (algebraMap Kbar Lbar).injective p
  have hFK_monic : F_Kbar.Monic := hF_monic.map _
  have hFK_deg : F_Kbar.natDegree = d := hF_monic.natDegree_map _
  have hFK_xdeg : ∀ i, (F_Kbar.coeff i).natDegree ≤ D := by
    intro i
    dsimp only [F_Kbar]
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K Kbar).injective]
    exact hF_xdeg i
  have hFE_monic : F_Ebar.Monic := hFK_monic.map _
  have hFE_deg : F_Ebar.natDegree = d := by rw [hFK_monic.natDegree_map, hFK_deg]
  have hFE_irred : Irreducible F_Ebar :=
    (hFK_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := Ebar)).mp hF_irred
  have hFE_sep : F_Ebar.Separable := by
    have hderiv_ne : F_Ebar.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : Polynomial Ebar => g.coeff (d - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hF_deg_pos] at hc
      have hlead : F_Ebar.coeff d = 1 := by
        rw [← hFE_deg, Polynomial.coeff_natDegree, hFE_monic.leadingCoeff]
      have hcast : ((d - 1 : ℕ) : Ebar) + 1 = (d : Ebar) := by
        have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel hF_deg_pos
        rw [show (1 : Ebar) = ((1 : ℕ) : Ebar) from Nat.cast_one.symm, ← Nat.cast_add, h1]
      rw [hlead, one_mul, hcast] at hc
      have hdvd : p ∣ d := (CharP.cast_eq_zero_iff Ebar p d).mp hc
      have hle : p ≤ d := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [Polynomial.Separable, hFE_irred.coprime_iff_not_dvd]
    intro hdvd
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have h2 := Polynomial.natDegree_derivative_lt (by rw [hFE_deg]; omega)
    omega
  have : FiniteDimensional Ebar Lbar := Polynomial.IsSplittingField.finiteDimensional Lbar F_Ebar
  have : IsGalois Ebar Lbar := IsGalois.of_separable_splitting_field hFE_sep
  have : Fintype (Lbar ≃ₐ[Ebar] Lbar) := AlgEquiv.fintype Ebar Lbar
  let N := (Lbar ≃ₐ[Ebar] Lbar)
  let m : ℕ := Fintype.card N
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨1⟩
  -- Step 2: Roots `y : Fin d → Lbar`, `m ≤ d! ≤ D!`, valuation `v` at infinity, Frobenius lift `φ`.
  obtain ⟨y, hy_root, hy_gen, hm_le_dfac⟩ :=
    splitting_roots_and_gal_card_le (L := Lbar) F_Ebar d hFE_monic hFE_deg hFE_sep
  have hm_le_M₀ : m ≤ M₀ := le_trans hm_le_dfac (Nat.factorial_le hF_deg_le)
  have hm_eq_finrank : m = Module.finrank Ebar Lbar := by
    dsimp only [m]
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank Ebar Lbar
  obtain ⟨v, e, he_pos, he_le_finrank, _, hpoly_val, hconst_val, hroot_val, hres⟩ :=
    exists_valuation_at_inf (Kbar := Kbar) (Lbar := Lbar)
  have he_le_m : e ≤ m := by
    change e ≤ Module.finrank Ebar Lbar at he_le_finrank
    omega
  have he_le_M₀ : e ≤ M₀ := le_trans he_le_m hm_le_M₀
  let frobQ : Kbar ≃+* Kbar := frobQEquiv Kbar p
  let frobQ_E : Ebar ≃+* Ebar := mapRatFuncEquiv frobQ
  have hFE_fix : F_Ebar.map frobQ_E.toRingHom = F_Ebar := by
    have hFK_fix : F_Kbar.map (Polynomial.mapRingHom frobQ.toRingHom) = F_Kbar := by
      dsimp only [F_Kbar]
      rw [Polynomial.map_map]
      have hcomp : (Polynomial.mapRingHom frobQ.toRingHom).comp
          (Polynomial.mapRingHom (algebraMap K Kbar)) =
          Polynomial.mapRingHom (algebraMap K Kbar) := by
        apply RingHom.ext
        intro a
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
        exact Polynomial.ext (fun k => by
          simp only [Polynomial.coeff_map]
          exact frobQEquiv_algebraMap hcard (a.coeff k))
      rw [hcomp]
    have hcomp_E : frobQ_E.toRingHom.comp (algebraMap (Polynomial Kbar) Ebar) =
        (algebraMap (Polynomial Kbar) Ebar).comp (Polynomial.mapRingHom frobQ.toRingHom) := by
      apply RingHom.ext
      intro g
      exact mapRatFuncEquiv_algebraMap frobQ g
    dsimp only [F_Ebar]
    rw [Polynomial.map_map, hcomp_E, ← Polynomial.map_map, hFK_fix]
  let y₀ : Lbar := y ⟨0, by omega⟩
  have hy₀_root : Polynomial.aeval y₀ F_Ebar = 0 := hy_root ⟨0, by omega⟩
  obtain ⟨φ, hφ_rat, hφ_y₀⟩ :=
    exists_frob_lift_fixing_root frobQ_E F_Ebar hFE_irred hFE_fix y₀ hy₀_root
  have hφ_poly : ∀ g : Polynomial Kbar,
      φ (algebraMap (Polynomial Kbar) Lbar g) =
        algebraMap (Polynomial Kbar) Lbar (g.map frobQ.toRingHom) := by
    intro g
    rw [IsScalarTower.algebraMap_apply (Polynomial Kbar) Ebar Lbar, hφ_rat,
      mapRatFuncEquiv_algebraMap, ← IsScalarTower.algebraMap_apply (Polynomial Kbar) Ebar Lbar]
  -- Step 3: Primitive element `z = ∑ (c i : Lbar) * y i`, integrality, valuation bounds.
  obtain ⟨c_vec, hz_inj⟩ :=
    exists_primitive_elem_from_generators p d hF_deg_pos (show m ≤ p by omega) y hy_gen
  let z : Lbar := ∑ i : Fin d, ((c_vec i).val : Lbar) * y i
  have hroot_int : ∀ r : Lbar, Polynomial.aeval r F_Ebar = 0 → IsIntegral (Polynomial Kbar) r := by
    intro r hr
    refine ⟨F_Kbar, hFK_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq (Polynomial Kbar) Ebar Lbar] at hr
    exact hr
  have hC_rat : ∀ a : Kbar, algebraMap Kbar Lbar a = algebraMap Ebar Lbar (RatFunc.C a) := by
    intro a; rw [IsScalarTower.algebraMap_apply Kbar Ebar Lbar]; rfl
  have hlin_int_val : ∀ (r : Fin d → Lbar), (∀ i, Polynomial.aeval (r i) F_Ebar = 0) →
      IsIntegral (Polynomial Kbar) (∑ i : Fin d, ((c_vec i).val : Lbar) * r i) ∧
      ((∑ i : Fin d, ((c_vec i).val : Lbar) * r i) = 0 ∨
        -((e * D : ℕ) : ℤ) ≤ valOrd v (∑ i : Fin d, ((c_vec i).val : Lbar) * r i)) := by
    intro r hr
    constructor
    · refine IsIntegral.sum _ (fun i _ => ?_)
      have hcast : ((c_vec i).val : Lbar) =
          algebraMap (Polynomial Kbar) Lbar (Polynomial.C ((c_vec i).val : Kbar)) := by
        rw [Polynomial.C_eq_natCast, map_natCast]
      rw [hcast]
      exact isIntegral_algebraMap.mul (hroot_int (r i) (hr i))
    · by_cases h0 : (∑ i : Fin d, ((c_vec i).val : Lbar) * r i) = 0
      · exact Or.inl h0
      · right
        apply le_valOrd_sum v _ _ _ h0
        intro i _ hi_ne
        have hc_ne : ((c_vec i).val : Lbar) ≠ 0 := left_ne_zero_of_mul hi_ne
        have hr_ne : r i ≠ 0 := right_ne_zero_of_mul hi_ne
        rw [valOrd_mul v hc_ne hr_ne]
        have hc_eq : ((c_vec i).val : Lbar) = algebraMap Ebar Lbar (RatFunc.C ((c_vec i).val : Kbar)) := by
          rw [← hC_rat, map_natCast]
        have hcK_ne : ((c_vec i).val : Kbar) ≠ 0 := by
          intro h; apply hc_ne; rw [hc_eq, h, map_zero, map_zero]
        have hc_ord : valOrd v ((c_vec i).val : Lbar) = 0 := by
          rw [valOrd_eq_iff v hc_ne, hc_eq, hconst_val _ hcK_ne]
          rfl
        rw [hc_ord, zero_add]
        exact hroot_val F_Kbar D hFK_monic hFK_xdeg (r i) hr_ne (hr i)
  have hτ_root : ∀ (τ : N) (r : Lbar), Polynomial.aeval r F_Ebar = 0 →
      Polynomial.aeval (τ r) F_Ebar = 0 := by
    intro τ r hr
    have h1 := Polynomial.aeval_algHom_apply τ.toAlgHom r F_Ebar
    rw [hr, map_zero] at h1
    exact h1
  have hφ_root : ∀ r : Lbar, Polynomial.aeval r F_Ebar = 0 →
      Polynomial.aeval (φ r) F_Ebar = 0 := by
    intro r hr
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hr ⊢
    have h1 := Polynomial.eval_map_apply φ.toRingHom r (p := F_Ebar.map (algebraMap Ebar Lbar))
    rw [hr, map_zero, Polynomial.map_map] at h1
    have hcomp : φ.toRingHom.comp (algebraMap Ebar Lbar) = (algebraMap Ebar Lbar).comp frobQ_E.toRingHom := by
      ext a; exact hφ_rat a
    rw [hcomp, ← Polynomial.map_map, hFE_fix] at h1
    exact h1
  have hz_int : ∀ τ : N, IsIntegral (Polynomial Kbar) (τ z) := by
    intro τ
    have hτz : τ z = ∑ i : Fin d, ((c_vec i).val : Lbar) * τ (y i) := by
      simp [z, map_sum, map_mul, map_natCast]
    rw [hτz]
    exact (hlin_int_val (fun i => τ (y i)) (fun i => hτ_root τ (y i) (hy_root i))).1
  have hz_val : ∀ τ : N, τ z = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ z) := by
    intro τ
    have hτz : τ z = ∑ i : Fin d, ((c_vec i).val : Lbar) * τ (y i) := by
      simp [z, map_sum, map_mul, map_natCast]
    rw [hτz]
    exact (hlin_int_val (fun i => τ (y i)) (fun i => hτ_root τ (y i) (hy_root i))).2
  -- Step 4: Minimal polynomial `P`, discriminant `Δ`, Lagrange lifts `Q σ` and `R_y`.
  obtain ⟨P, Δ, hP_monic, hP_deg, _, hP_map, hΔ_ne, hΔ_deg, _, hP_dvd, hP_sep, hLagrange⟩ :=
    exists_minpoly_disc_and_lagrange v e D he_pos hpoly_val z hz_inj hz_int hz_val
  have hPz : Polynomial.eval z (P.map (algebraMap (Polynomial Kbar) Lbar)) = 0 := by
    rw [hP_map, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : N)) (by simp)
  have hψz_props : ∀ σ : N,
      IsIntegral (Polynomial Kbar) (σ (φ z)) ∧
      (∀ τ : N, τ (σ (φ z)) = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ (σ (φ z)))) := by
    intro σ
    constructor
    · have h1 : σ (φ z) = ∑ i : Fin d, ((c_vec i).val : Lbar) * σ (φ (y i)) := by
        simp [z, map_sum, map_mul, map_natCast]
      rw [h1]
      exact (hlin_int_val (fun i => σ (φ (y i)))
        (fun i => hτ_root σ _ (hφ_root _ (hy_root i)))).1
    · intro τ
      have h1 : τ (σ (φ z)) = ∑ i : Fin d, ((c_vec i).val : Lbar) * τ (σ (φ (y i))) := by
        simp [z, map_sum, map_mul, map_natCast]
      rw [h1]
      exact (hlin_int_val (fun i => τ (σ (φ (y i))))
        (fun i => hτ_root τ _ (hτ_root σ _ (hφ_root _ (hy_root i))))).2
  have hQ_ex : ∀ σ : N, ∃ U : Polynomial (Polynomial Kbar),
      Polynomial.eval z (U.map (algebraMap (Polynomial Kbar) Lbar)) =
        algebraMap (Polynomial Kbar) Lbar Δ * σ (φ z) := by
    intro σ
    obtain ⟨U, _, _, hU_eval⟩ := hLagrange (σ (φ z)) D (hψz_props σ).1 (hψz_props σ).2
    exact ⟨U, hU_eval⟩
  choose Q hQ_eval using hQ_ex
  have hy₀_int : IsIntegral (Polynomial Kbar) y₀ := hroot_int y₀ hy₀_root
  have hy₀_val : ∀ τ : N, τ y₀ = 0 ∨ -((e * D : ℕ) : ℤ) ≤ valOrd v (τ y₀) := by
    intro τ
    by_cases h0 : τ y₀ = 0
    · exact Or.inl h0
    · exact Or.inr (hroot_val F_Kbar D hFK_monic hFK_xdeg (τ y₀) h0 (hτ_root τ y₀ hy₀_root))
  obtain ⟨R_y, hRy_deg, _, hRy_eval⟩ := hLagrange y₀ D hy₀_int hy₀_val
  -- Step 5: Coset covering + Bombieri upper bound on `σ ≠ 1` + rationality lift on `σ = 1`.
  obtain ⟨allGood, S_coset, hm_p2, hcover_card, hS_props⟩ :=
    coset_covering_and_goodX_card p hcard z P Δ hP_monic hP_deg hP_map hΔ_ne hP_dvd hP_sep
      φ hφ_rat Q hQ_eval
  let D₁ : ℕ := (m - 1) * D
  let C₃ : ℕ := 2 * e * (D₁ + 1) + 1
  have hD₁_le : D₁ ≤ D_max := Nat.mul_le_mul_right D (Nat.sub_le_sub_right hm_le_M₀ 1)
  have hC₃_le : C₃ ≤ C₃_max := by
    dsimp only [C₃, C₃_max]
    have h1 : e * (D₁ + 1) ≤ M₀ * (D_max + 1) := Nat.mul_le_mul he_le_M₀ (by omega)
    linarith
  have hp_bombieri : 2 * m * e * (D₁ + 2) + (m + 1) * D₁ + 2 ≤ p := by
    have h1 : m * e ≤ M₀ * M₀ := Nat.mul_le_mul hm_le_M₀ he_le_M₀
    have h2 : 2 * m * e * (D₁ + 2) ≤ 2 * M₀ * M₀ * (D_max + 2) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) (show D₁ + 2 ≤ D_max + 2 by omega)
      linarith
    have h3 : (m + 1) * D₁ ≤ (M₀ + 1) * D_max := Nat.mul_le_mul (by omega) hD₁_le
    omega
  have hS_upper : ∀ σ : N, (S_coset σ).card ≤ p ^ 2 + m * (1 + C₃ + D₁) * p := by
    intro σ
    let ψ : Lbar ≃+* Lbar := φ.trans σ.toRingEquiv
    have hψ_poly : ∀ g : Polynomial Kbar,
        ψ (algebraMap (Polynomial Kbar) Lbar g) =
          algebraMap (Polynomial Kbar) Lbar (g.map frobQ.toRingHom) := by
      intro g
      change σ (φ (algebraMap (Polynomial Kbar) Lbar g)) = _
      rw [hφ_poly g, IsScalarTower.algebraMap_apply (Polynomial Kbar) Ebar Lbar, σ.commutes]
    exact bombieri_coset_upper_bound p v e D he_pos hpoly_val hconst_val hres
      z hz_inj hz_int hz_val P Δ hP_monic hP_deg hPz hΔ_ne hP_dvd hP_sep hLagrange
      ψ (Q σ) hψ_poly (hψz_props σ).1 (hψz_props σ).2 (hQ_eval σ)
      (S_coset σ)
      (fun xy hxy => (hS_props σ xy hxy).2.1)
      (fun xy hxy => (hS_props σ xy hxy).2.2.1)
      (fun xy hxy => (hS_props σ xy hxy).2.2.2.1)
      (fun xy hxy => (hS_props σ xy hxy).2.2.2.2)
      hp_bombieri
  have hS₁_le : (S_coset 1).card ≤ m * (Finset.univ.filter (fun xy : K × K =>
      (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card := by
    exact coset_one_card_le_mul_curve_points p hcard F hF_monic m hm_pos z y₀ hy₀_root
      P Δ hP_monic hP_deg hP_dvd φ hφ_poly hφ_y₀ (Q 1) R_y (hQ_eval 1) hRy_deg hRy_eval
      (S_coset 1) (hS_props 1)
  -- Step 6: Subtract `(m - 1)` coset upper bounds from `m * p ^ 2 ≤ allGood.card + m * deg Δ`.
  have hsum_split : ∑ σ : N, (S_coset σ).card =
      (S_coset 1).card + ∑ σ ∈ Finset.univ.erase (1 : N), (S_coset σ).card :=
    (Finset.add_sum_erase Finset.univ (fun σ : N => (S_coset σ).card) (Finset.mem_univ (1 : N))).symm
  have hrest_le : ∑ σ ∈ Finset.univ.erase (1 : N), (S_coset σ).card ≤
      (m - 1) * (p ^ 2 + m * (1 + C₃ + D₁) * p) := by
    calc ∑ σ ∈ Finset.univ.erase (1 : N), (S_coset σ).card
        ≤ ∑ _σ ∈ Finset.univ.erase (1 : N), (p ^ 2 + m * (1 + C₃ + D₁) * p) :=
          Finset.sum_le_sum (fun σ _ => hS_upper σ)
      _ = (m - 1) * (p ^ 2 + m * (1 + C₃ + D₁) * p) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : N)),
            Finset.card_univ, smul_eq_mul]
  have hm_split : m * p ^ 2 = p ^ 2 + (m - 1) * p ^ 2 := by
    have : 1 + (m - 1) = m := by omega
    calc m * p ^ 2 = (1 + (m - 1)) * p ^ 2 := by rw [this]
      _ = p ^ 2 + (m - 1) * p ^ 2 := by ring
  have hΔ_le : m * Δ.natDegree ≤ M₀ * M₀ * D_max * p := by
    have h1 : Δ.natDegree ≤ m * D₁ := by
      have := hΔ_deg
      dsimp only [D₁]
      simpa only [mul_assoc] using this
    have h2 : m * Δ.natDegree ≤ m * (m * D₁) := Nat.mul_le_mul_left m h1
    have h3 : m * (m * D₁) ≤ M₀ * (M₀ * D_max) :=
      Nat.mul_le_mul hm_le_M₀ (Nat.mul_le_mul hm_le_M₀ hD₁_le)
    have hp1 : 1 ≤ p := hp.one_le
    calc m * Δ.natDegree ≤ M₀ * (M₀ * D_max) := le_trans h2 h3
      _ = M₀ * M₀ * D_max * 1 := by ring
      _ ≤ M₀ * M₀ * D_max * p := Nat.mul_le_mul_left _ hp1
  have herr_le : (m - 1) * (m * (1 + C₃ + D₁) * p) ≤ M₀ * M₀ * (1 + C₃_max + D_max) * p := by
    have h1 : (m - 1) * m ≤ M₀ * M₀ := Nat.mul_le_mul (by omega) hm_le_M₀
    have h2 : 1 + C₃ + D₁ ≤ 1 + C₃_max + D_max := by omega
    have h3 : (m - 1) * m * (1 + C₃ + D₁) ≤ M₀ * M₀ * (1 + C₃_max + D_max) :=
      Nat.mul_le_mul h1 h2
    calc (m - 1) * (m * (1 + C₃ + D₁) * p)
        = (m - 1) * m * (1 + C₃ + D₁) * p := by ring
      _ ≤ M₀ * M₀ * (1 + C₃_max + D_max) * p := Nat.mul_le_mul_right p h3
  have hpts_le : (S_coset 1).card ≤ M₀ * (Finset.univ.filter (fun xy : K × K =>
      (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card :=
    le_trans hS₁_le (Nat.mul_le_mul_right _ hm_le_M₀)
  have hC_expand : C * p = M₀ * M₀ * (1 + C₃_max + D_max) * p + M₀ * M₀ * D_max * p := by
    dsimp only [C]; ring
  have hrest_expand : (m - 1) * (p ^ 2 + m * (1 + C₃ + D₁) * p) =
      (m - 1) * p ^ 2 + (m - 1) * (m * (1 + C₃ + D₁) * p) := by ring
  change m * p ^ 2 ≤ allGood.card + m * Δ.natDegree at hm_p2
  change allGood.card ≤ ∑ σ : N, (S_coset σ).card at hcover_card
  change p ^ 2 ≤ M₀ * (Finset.univ.filter (fun xy : K × K =>
    (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card + C * p
  omega

end CurveBound

open Classical in
/-- **Zero-Riemann-Roch Bombieri Plane Curve Lower Bound** over prime-square finite fields `𝔽_{p^2}`:
for every degree bound `D`, there exist effective constants `C` and `p₀` such that every monic
absolutely irreducible plane curve `F(X, Y) = 0` over `𝔽_{p^2}` (with `p ≥ p₀` prime and
`1 ≤ deg_Y F ≤ D`, `deg_X(coeff_i F) ≤ D`) satisfies `p ^ 2 ≤ D! * |C(𝔽_{p^2})| + C * p`. -/
theorem plane_curve_points_lower_bound (D : ℕ) :
    ∃ (C p₀ : ℕ), ∀ (p : ℕ), p.Prime → p₀ ≤ p →
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ 2 →
      ∀ (F : Polynomial (Polynomial K)),
        F.Monic → 1 ≤ F.natDegree → F.natDegree ≤ D →
        (∀ i, (F.coeff i).natDegree ≤ D) →
        Irreducible (F.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K)))) →
        p ^ 2 ≤ D.factorial *
          (Finset.univ.filter (fun xy : K × K =>
            (F.map (Polynomial.evalRingHom xy.1)).eval xy.2 = 0)).card + C * p := by
  let M₀ : ℕ := D.factorial
  let D_max : ℕ := (M₀ - 1) * D
  let C₃_max : ℕ := 2 * M₀ * (D_max + 1) + 1
  let C : ℕ := M₀ * M₀ * (1 + C₃_max + D_max) + M₀ * M₀ * D_max
  let p₀ : ℕ := 2 * M₀ * M₀ * (D_max + 2) + (M₀ + 1) * D_max + M₀ + D + 2
  refine ⟨C, p₀, ?_⟩
  intro p hp hp₀ K _ _ hcard F hF_monic hF_deg_pos hF_deg_le hF_xdeg hF_irred
  exact CurveBound.plane_curve_points_lower_bound_of_splitting D p hp K hcard F
    hF_monic hF_deg_pos hF_deg_le hF_xdeg hF_irred
    ((F.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K)))).map
      (algebraMap (Polynomial (AlgebraicClosure K)) (RatFunc (AlgebraicClosure K)))).SplittingField
    hp₀

end Erdos571
