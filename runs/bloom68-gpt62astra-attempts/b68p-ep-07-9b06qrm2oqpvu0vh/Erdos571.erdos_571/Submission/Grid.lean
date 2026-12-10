import Mathlib

/-! Polynomial engine for a bounded rooted fiber. This file does not assert the graph theorem.
The field `k` is fixed (one can take `ZMod 2`); constants work over all its field extensions.
Each polynomial chart outputs `s` marked coordinates and `h` coefficients. -/

namespace RootedFiberGrid
open MvPolynomial
open scoped Matrix

/-- A polynomial map with fewer inputs than outputs satisfies a nontrivial identity. -/
lemma dependence {k : Type} [Field k] {V : Type} [Fintype V] {n : ℕ}
    (f : V → MvPolynomial (Fin n) k) (hn : n < Fintype.card V) :
    ∃ P : MvPolynomial V k, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  have hnot : ¬ AlgebraicIndependent k f := by
    intro h
    have H := h.cardinalMk_le_trdeg
    simp [Cardinal.mk_fintype] at H
    omega
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨P, he, hnz⟩ := hnot
  exact ⟨P, hnz, he⟩

/-- A degree-one polynomial separating two distinct vector labels. -/
lemma separator {K V : Type} [Field K] {u v : V → K} (hne : u ≠ v) :
    ∃ f : MvPolynomial V K, f.totalDegree ≤ 1 ∧ eval u f = 1 ∧ eval v f = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hd : u i - v i ≠ 0 := sub_ne_zero.mpr hi
  refine ⟨C (u i - v i)⁻¹ * (X i - C (v i)), ?_, ?_, ?_⟩
  · have t := totalDegree_sub_C_le (X i : MvPolynomial V K) (v i)
    have b := totalDegree_mul (C (u i - v i)⁻¹) (X i - C (v i))
    simp only [totalDegree_X] at t
    simpa using b.trans (Nat.add_le_add_left t _)
  · simp [hd]
  · simp

/-- Delta function on any `m` distinct input points, using degree at most `m-1`.
Hence the evaluation matrix on all monomials of that degree has full row rank. -/
lemma interpolate_point {K V I : Type} [Field K] [Fintype I]
    (u : I → V → K) (hu : Function.Injective u) (i : I) :
    ∃ p : MvPolynomial V K, p.totalDegree ≤ Fintype.card I - 1 ∧
      eval (u i) p = 1 ∧ ∀ j, j ≠ i → eval (u j) p = 0 := by
  classical
  have h (j : I) : ∃ f : MvPolynomial V K, f.totalDegree ≤ 1 ∧
      eval (u i) f = 1 ∧ (j ≠ i → eval (u j) f = 0) := by
    by_cases hji : j = i
    · exact ⟨1, by simp, by simp, fun hn ↦ (hn hji).elim⟩
    obtain ⟨f, hf, h1, h0⟩ := separator (hu.ne (Ne.symm hji))
    exact ⟨f, hf, h1, fun _ ↦ h0⟩
  choose f hf h1 h0 using h
  let S := Finset.univ.erase i
  refine ⟨∏ j ∈ S, f j, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ S, (f j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ ↦ hf j
      _ = _ := by simp [S]
  · simp [h1]
  · intro j hj
    rw [map_prod]
    exact Finset.prod_eq_zero (by simp [S, hj] : j ∈ S) (h0 j hj)

/-- The homogeneous linear incidence chart: scale the free block by the pivot determinant.
The right hand sides (as functions of matrices and `w`) are polynomial, not rational. -/
lemma kernel_chart {K : Type} [Field K] {n l : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin l) K) (x : Fin n → K) (y : Fin l → K)
    (hn : A.det ≠ 0) (he : A *ᵥ x + B *ᵥ y = 0) :
    ∃ w, y = A.det • w ∧ x = -(A.adjugate *ᵥ (B *ᵥ w)) := by
  refine ⟨A.det⁻¹ • y, ?_, ?_⟩
  · simp [smul_smul, hn]
  have ha : A *ᵥ x = -(B *ᵥ y) := eq_neg_of_add_eq_zero_left he
  have hb : A.det • x = -(A.adjugate *ᵥ (B *ᵥ y)) := by
    simpa [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec]
      using congrArg (fun v ↦ A.adjugate *ᵥ v) ha
  simpa [smul_smul, hn, Matrix.mulVec_smul] using congrArg (fun v ↦ A.det⁻¹ • v) hb

private lemma eval_split {k K : Type} [Field k] [Field K] [Algebra k K]
    {s h : ℕ} (P : MvPolynomial (Fin s ⊕ Fin h) k) (c : Fin h → K) (z : Fin s → K) :
    eval z (MvPolynomial.map (aeval c : MvPolynomial (Fin h) k →ₐ[k] K).toRingHom
      (sumRingEquiv k (Fin s) (Fin h) P)) = aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    cases j <;> simp

/-- For coefficient lists off one fixed polynomial zero set, a union of finitely many
polynomial chart images cannot cover the points of `{c} × S^s` off a fixed
nonzero polynomial mask for large `S`, uniformly in the field.
The order of the coordinate blocks in `f` is marked values first, coefficients second. -/
theorem generic_grid_bound_masked {k : Type} [Field k] {I : Type} [Fintype I] {h s : ℕ}
    (n : I → ℕ) (f : (i : I) → (Fin s ⊕ Fin h) → MvPolynomial (Fin (n i)) k)
    (hdim : ∀ i, n i < s+h) (mask : MvPolynomial (Fin s) k) (hmask : mask ≠ 0) :
    ∃ (B : MvPolynomial (Fin h) k) (D : ℕ), B ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin h → K), aeval c B ≠ 0 →
        ∀ (S : Finset K),
          (∀ z : Fin s → K, (∀ j, z j ∈ S) → aeval z mask ≠ 0 → ∃ (i : I) (u : Fin (n i) → K),
            ∀ v, Sum.elim z c v = aeval u (f i v)) → S.card ≤ D := by
  classical
  choose Q hQ hrel using fun i ↦ dependence (f i) (by simpa using hdim i)
  let P₀ := ∏ i, Q i
  let P := P₀ * rename (Sum.inl : Fin s → Fin s ⊕ Fin h) mask
  have hP₀ : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQ i
  have hP : P ≠ 0 := by
    apply mul_ne_zero hP₀
    simpa only [map_zero] using (rename_injective (R := k) (Sum.inl : Fin s → Fin s ⊕ Fin h)
      Sum.inl_injective).ne hmask
  have hvan (i : I) : aeval (f i) P = 0 := by
    simp only [P, P₀, map_mul, map_prod]
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hrel i)
  let T := sumRingEquiv k (Fin s) (Fin h) P
  have hT : T ≠ 0 := by simpa [T] using hP
  obtain ⟨m, hm⟩ := support_nonempty.mpr hT
  refine ⟨T.coeff m, T.totalDegree, mem_support_iff.mp hm, ?_⟩
  intro K _ _ c hc S hcover
  let g := (aeval c : MvPolynomial (Fin h) k →ₐ[k] K).toRingHom
  let p := MvPolynomial.map g T
  have hp : p ≠ 0 := by
    intro he
    have H := congrArg (coeff m) he
    apply hc
    simpa [p, g, coeff_map] using H
  have hdeg : p.totalDegree ≤ T.totalDegree :=
    Finset.sup_mono (support_map_subset g T)
  by_contra! hlarge
  apply hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ ↦ S)
    (fun i ↦ ((degreeOf_le_totalDegree p i).trans hdeg).trans_lt hlarge) ?_)
  intro z hz
  by_cases hmaskz : aeval z mask = 0
  · rw [show eval z p = aeval (Sum.elim z c) P from eval_split P c z]
    simp [P, aeval_rename, Function.comp_def, hmaskz]
  obtain ⟨i, u, he⟩ := hcover z hz hmaskz
  calc
    eval z p = aeval (Sum.elim z c) P := eval_split P c z
    _ = aeval u (aeval (f i) P) := by rw [comp_aeval_apply, funext he]
    _ = 0 := by rw [hvan, map_zero]

/-- All samples, repetitions allowed (balanced overlap method). -/
theorem generic_grid_bound {k : Type} [Field k] {I : Type} [Fintype I] {h s : ℕ}
    (n : I → ℕ) (f : (i : I) → (Fin s ⊕ Fin h) → MvPolynomial (Fin (n i)) k)
    (hdim : ∀ i, n i < s+h) :
    ∃ (B : MvPolynomial (Fin h) k) (D : ℕ), B ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin h → K), aeval c B ≠ 0 →
        ∀ (S : Finset K),
          (∀ z : Fin s → K, (∀ j, z j ∈ S) → ∃ (i : I) (u : Fin (n i) → K),
            ∀ v, Sum.elim z c v = aeval u (f i v)) → S.card ≤ D := by
  obtain ⟨B,D,hB,h⟩ := generic_grid_bound_masked n f hdim 1 one_ne_zero
  exact ⟨B,D,hB,fun K _ _ c hc S hcov ↦ h K c hc S fun z hz _ ↦ hcov z hz⟩

/-- Only samples of distinct marks need chart coverage (disjoint packing method). -/
theorem generic_injective_grid_bound {k : Type} [Field k] {I : Type} [Fintype I] {h s : ℕ}
    (n : I → ℕ) (f : (i : I) → (Fin s ⊕ Fin h) → MvPolynomial (Fin (n i)) k)
    (hdim : ∀ i, n i < s+h) :
    ∃ (B : MvPolynomial (Fin h) k) (D : ℕ), B ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin h → K), aeval c B ≠ 0 →
        ∀ (S : Finset K),
          (∀ z : Fin s → K, (∀ j, z j ∈ S) → Function.Injective z →
            ∃ (i : I) (u : Fin (n i) → K), ∀ v, Sum.elim z c v = aeval u (f i v)) →
          S.card ≤ D := by
  classical
  let T := (Finset.univ : Finset (Fin s × Fin s)).filter fun ij ↦ ij.1 ≠ ij.2
  let mask : MvPolynomial (Fin s) k := ∏ ij ∈ T, (X ij.1 - X ij.2)
  have hm : mask ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij hij ↦
    sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hij).2)
  obtain ⟨B,D,hB,h⟩ := generic_grid_bound_masked n f hdim mask hm
  refine ⟨B,D,hB,?_⟩
  intro K _ _ c hc S hcov
  apply h K c hc S
  intro z hz hmaskz
  apply hcov z hz
  intro i j he
  by_contra hne
  apply hmaskz
  simp only [mask, map_prod]
  exact Finset.prod_eq_zero (by simp [T, hne] : (i,j) ∈ T) (by simp [he])

end RootedFiberGrid
