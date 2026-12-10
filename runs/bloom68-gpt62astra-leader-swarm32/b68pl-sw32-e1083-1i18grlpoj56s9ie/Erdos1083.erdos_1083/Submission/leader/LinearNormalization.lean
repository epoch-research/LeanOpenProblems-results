import Mathlib

/-!
# Linear Noether normalization, uniformly in the homogenizing coordinate

For a finite tuple in a nonzero algebra over an infinite field, find algebraically independent
linear combinations that make the original tuple integral. The same projection works *after
scaling* in any extension: to the base algebra containing the homogenizing coordinate `u`
one need only adjoin `u * y_j`, where `y_j` are the chosen parameters, in order to make all
`u * x_i` integral. In particular the assertions on the affine and infinite charts use exactly
the same linear parameters.
-/

namespace Erdos1083.LinearNormalization

open scoped BigOperators
open Polynomial

/-- The coefficient of the product at the total of degree bounds is the product
of the top coefficients, including over rings with zero divisors. -/
private theorem coeff_prod_top {S ι : Type*} [CommRing S] (s : Finset ι)
    (P : ι → Polynomial S) (d : ι → ℕ) (h : ∀ i ∈ s, (P i).natDegree ≤ d i) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).natDegree ≤ d i := fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_add_eq_of_natDegree_le (h _ (Finset.mem_insert_self _ _))
      ((natDegree_prod_le s P).trans (Finset.sum_le_sum hs)), ih hs]

section Homogenization
variable {K σ S : Type*} [CommRing K] [Fintype σ] [CommRing S]
  (ι : K →+* S) (f : MvPolynomial σ K) (v : σ → K) (b : σ → S) (u : S)

/-- The homogeneous version of `f`, with homogenizing variable specialized at `u`,
restricted to the affine parameter line `Z ↦ b + v Z`. -/
noncomputable def onLine : Polynomial S :=
  ∑ m ∈ f.support, Polynomial.C (ι (f.coeff m) * u ^ (f.totalDegree - m.degree)) *
    ∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i

private lemma nd_linear (a b : S) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans <| max_le (by simp)
    ((natDegree_C_mul_le ..).trans (natDegree_X_le))

private theorem prod_linear_natDegree (m : σ →₀ ℕ) :
    (∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i).natDegree ≤
      m.degree := by
  rw [Finsupp.degree_eq_sum]
  exact (natDegree_prod_le ..).trans <| Finset.sum_le_sum fun i _ ↦
    (natDegree_pow_le).trans (by simpa only [mul_one] using (Nat.mul_le_mul_left (m i) (nd_linear (b i) (ι (v i)))))

private theorem prod_linear_coeff (m : σ →₀ ℕ) :
    (∏ i, (Polynomial.C (b i) + Polynomial.C (ι (v i)) * Polynomial.X) ^ m i).coeff m.degree =
      ∏ i, ι (v i) ^ m i := by
  rw [Finsupp.degree_eq_sum, coeff_prod_top _ _ m]
  · apply Finset.prod_congr rfl; intro i _
    have h := coeff_pow_of_natDegree_le (m := m i) (nd_linear (b i) (ι (v i)))
    simpa [coeff_C_mul_X] using h
  · intro i _
    exact (natDegree_pow_le).trans (by simpa only [mul_one] using (Nat.mul_le_mul_left (m i) (nd_linear (b i) (ι (v i)))))

/-- The homogenized line restriction has degree at most the total degree of the equation. -/
theorem onLine_natDegree : (onLine ι f v b u).natDegree ≤ f.totalDegree := by
  apply natDegree_sum_le_of_forall_le; intro m hm
  exact (natDegree_C_mul_le ..).trans <|
    (prod_linear_natDegree ι v b m).trans (MvPolynomial.le_totalDegree hm)

/-- The top coefficient of the restriction is independent of the offset and scaling. -/
theorem onLine_coeff : (onLine ι f v b u).coeff f.totalDegree =
    ι (MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f)) := by
  classical
  simp only [onLine, finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro m hm
  by_cases hd : m.degree = f.totalDegree
  · rw [if_pos hd, ← hd, coeff_C_mul, Nat.sub_self, pow_zero, mul_one,
      prod_linear_coeff, MvPolynomial.eval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp only [map_pow]
  · rw [if_neg hd, map_zero, map_zero, coeff_eq_zero_of_natDegree_lt]
    exact ((natDegree_C_mul_le ..).trans (prod_linear_natDegree ι v b m)).trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree hm) hd)

/-- Evaluating the homogenized line equation recovers the original equation
provided the affine line coordinates agree with the scaled point. -/
theorem eval₂_onLine {B : Type*} [CommRing B] (j : S →+* B) (p : B) (x : σ → B)
    (h : ∀ i, j (b i) + j (ι (v i)) * p = j u * x i) :
    (onLine ι f v b u).eval₂ j p =
      (j u) ^ f.totalDegree * f.eval₂ (j.comp ι) x := by
  classical
  rw [onLine, eval₂_finsetSum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  simp only [eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow, eval₂_add, eval₂_X, h,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    map_mul, map_pow, RingHom.comp_apply]
  have hd : m.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
  rw [show j (ι (f.coeff m)) * j u ^ (f.totalDegree - m.degree) *
        (j u ^ m.degree * ∏ i, x i ^ m i) =
      (j u ^ (f.totalDegree - m.degree) * j u ^ m.degree) *
        (j (ι (f.coeff m)) * ∏ i, x i ^ m i) by ring, ← pow_add,
    Nat.sub_add_cancel hd]

end Homogenization

section Elimination
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- An infinite field has directions off the zero locus of the top form,
with nonzero first coordinate. -/
private theorem exists_direction [Infinite K] {n : ℕ} {f : MvPolynomial (Fin (n+1)) K} (hf : f ≠ 0) :
    ∃ v : Fin (n+1) → K, v 0 ≠ 0 ∧
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0 := by
  classical
  let H := MvPolynomial.homogeneousComponent f.totalDegree f
  have ht : H ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.mpr hf) (fun m ↦ m.degree)
    have hd : f.totalDegree = m.degree := hdeg
    intro he
    have := congrArg (MvPolynomial.coeff m) he
    simp only [H, MvPolynomial.coeff_homogeneousComponent, hd, if_true, MvPolynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this
  have hprod : MvPolynomial.X (0 : Fin (n+1)) * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) ht
  by_contra! h
  apply hprod
  apply MvPolynomial.funext; intro v
  simp only [map_zero, map_mul, MvPolynomial.eval_X, mul_eq_zero]
  exact or_iff_not_imp_left.mpr (h v)

/-- For a fixed admissible direction, the homogenized line equation can be
made monic using a scalar factor independent of the offset and parameters. -/
private theorem monic_onLine {σ S : Type*} [Fintype σ] [CommRing S]
    (ι : K →+* S) (f : MvPolynomial σ K) (v : σ → K) (b : σ → S) (u : S)
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0) :
    (Polynomial.C (ι (MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f))⁻¹) *
      onLine ι f v b u).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one f.totalDegree
  · exact (natDegree_C_mul_le ..).trans (onLine_natDegree ..)
  · rw [coeff_C_mul, onLine_coeff, ← map_mul, inv_mul_cancel₀ hv, map_one]

/-- The lower-dimensional tuple obtained by taking the quotient by a direction. -/
private def shear {n : ℕ} (v : Fin (n+1) → K) (x : Fin (n+1) → A) (j : Fin n) : A :=
  x j.succ - (v j.succ / v 0) • x 0

/-- If a tuple satisfies a relation whose top form is nonzero in the direction `v`,
the image of every scaled coordinate is integral over any base over which the projected,
scaled coordinates are integral. -/
private theorem integral_of_shear {n : ℕ} {f : MvPolynomial (Fin (n+1)) K}
    {x : Fin (n+1) → A} (hf : MvPolynomial.aeval x f = 0)
    {v : Fin (n+1) → K} (h0 : v 0 ≠ 0)
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0)
    {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B)
    (S : Subalgebra K B) (hu : u ∈ S)
    (hs : ∀ j, IsIntegral S (u * φ (shear v x j))) :
    ∀ i, IsIntegral S (u * φ (x i)) := by
  let T := integralClosure S B
  let ι : K →+* T := (algebraMap S T).comp (algebraMap K S)
  have hι : ∀ c, algebraMap T B (ι c) = algebraMap K B c := fun c ↦ by
    dsimp only [ι, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let U : T := ⟨u, isIntegral_algebraMap (x := (⟨u, hu⟩ : S))⟩
  let z := algebraMap K B (v 0)⁻¹ * (u * φ (x 0))
  let b : Fin (n+1) → T := Fin.cases 0 (fun j ↦ ⟨u * φ (shear v x j), hs j⟩)
  have hb (i : Fin (n+1)) : algebraMap T B (b i) + algebraMap K B (v i) * z = u * φ (x i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [b, z, Fin.cases_zero, map_zero, zero_add, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
    | succ i =>
      change u * φ (x i.succ - (v i.succ / v 0) • x 0) +
        algebraMap K B (v i.succ) * (algebraMap K B (v 0)⁻¹ * (u * φ (x 0))) = _
      simp only [map_sub, Algebra.smul_def, div_eq_mul_inv, map_mul, φ.commutes]
      ring
  have hzT : IsIntegral T z := by
    refine ⟨_, monic_onLine ι f v b U hv, ?_⟩
    rw [eval₂_mul, eval₂_onLine ι f v b U (algebraMap T B) z (fun i ↦ φ (x i))
      (fun i ↦ by rw [hι]; exact hb i)]
    have hcomp : (algebraMap T B).comp ι = φ.toRingHom.comp (algebraMap K A) := by
      ext c; exact (hι c).trans (φ.commutes c).symm
    have he : f.eval₂ (φ.toRingHom.comp (algebraMap K A)) (fun i ↦ φ (x i)) =
        φ (MvPolynomial.aeval x f) := (MvPolynomial.hom_eval₂ f _ φ.toRingHom x).symm
    rw [hcomp, he, hf, map_zero, mul_zero, mul_zero]
  have hz : IsIntegral S z := isIntegral_trans z hzT
  intro i
  rw [← hb i, ← Algebra.smul_def]
  exact (b i).property.add (hz.smul (v i))

end Elimination

section Main
universe w
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]

/-- **Linear Noether normalization** for a tuple over an infinite field, uniform in the
homogenizing variable. Integrality of the scaled images of `y` implies integrality of
all scaled images of `x`, over any base containing the scaling factor. No reducedness or
dimension hypotheses on `A` are needed. -/
theorem exists_scaled_parameters {d : ℕ} (x : Fin d → A) :
    ∃ k ≤ d, ∃ y : Fin k → A,
      (∀ j, y j ∈ Submodule.span K (Set.range x)) ∧
      AlgebraicIndependent K y ∧
      ∀ {B : Type w} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B)
        (S : Subalgebra K B), u ∈ S →
        (∀ j, IsIntegral S (u * φ (y j))) → ∀ i, IsIntegral S (u * φ (x i)) := by
  classical
  induction d with
  | zero =>
    exact ⟨0, le_rfl, x, fun i ↦ Submodule.subset_span ⟨i, rfl⟩,
      algebraicIndependent_empty_type_iff.mpr (algebraMap K A).injective,
      fun _ _ _ _ h ↦ h⟩
  | succ d ih =>
    by_cases hx : AlgebraicIndependent K x
    · exact ⟨d+1, le_rfl, x, fun i ↦ Submodule.subset_span ⟨i, rfl⟩, hx, fun _ _ _ _ h ↦ h⟩
    rw [algebraicIndependent_iff] at hx
    push Not at hx
    obtain ⟨f, hf, fne⟩ := hx
    obtain ⟨v, h0, hv⟩ := exists_direction fne
    obtain ⟨k, hk, y, hy, halg, hc⟩ := ih (shear v x)
    have hspan : Submodule.span K (Set.range (shear v x)) ≤ Submodule.span K (Set.range x) := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    refine ⟨k, hk.trans (Nat.le_succ _), y, fun i ↦ hspan (hy i), halg, ?_⟩
    intro B _ _ φ u S hu hparam
    exact integral_of_shear hf h0 hv φ u S hu (hc φ u S hu hparam)

/-- The parameter algebra on a chart with local scaling factor `u`. -/
abbrev scaledAdjoin {K B ι : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (u : B) (y : ι → B) : Subalgebra K B :=
  Algebra.adjoin K (insert u (Set.range fun j ↦ u * y j))

/-- An explicit matrix form of linear normalization. Taking `u=1` gives the ordinary
finite projection. Taking `u` to be the reciprocal of one of the linear parameters
controls the chart at infinity with the same coefficients `c`. -/
theorem exists_scaled_normalization {d : ℕ} (x : Fin d → A) :
    ∃ k ≤ d, ∃ c : Fin k → Fin d → K,
      AlgebraicIndependent K (fun j ↦ ∑ i, c j i • x i) ∧
      ∀ {B : Type w} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (u : B) (i : Fin d),
        IsIntegral (scaledAdjoin (K := K) u (fun j ↦ ∑ l, c j l • φ (x l))) (u * φ (x i)) := by
  classical
  obtain ⟨k, hk, y, hy, halg, hc⟩ := exists_scaled_parameters x (K := K)
  choose c he using fun j ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hy j)
  refine ⟨k, hk, c, ?_, ?_⟩
  · simpa only [he] using halg
  · intro B _ _ φ u
    let S := scaledAdjoin (K := K) u (fun j ↦ ∑ l, c j l • φ (x l))
    apply hc φ u S (Algebra.subset_adjoin (Set.mem_insert u _))
    intro j
    have hu : u * φ (y j) ∈ S := by
      apply Algebra.subset_adjoin
      exact Set.mem_insert_of_mem u ⟨j, by rw [← he j, map_sum]; simp only [map_smul]⟩
    exact isIntegral_algebraMap (x := (⟨_, hu⟩ : S))

end Main

end Erdos1083.LinearNormalization
