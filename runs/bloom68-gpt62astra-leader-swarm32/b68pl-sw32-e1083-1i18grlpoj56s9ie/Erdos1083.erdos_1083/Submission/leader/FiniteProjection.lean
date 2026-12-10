import Submission.ProjectionCone

/-!
# Finite projection from a center avoiding infinity

The homogeneous Nullstellensatz and cancellation of top-degree terms show that a prescribed
linear projection, whose center is disjoint from the projective closure, is module-finite on
all affine charts. The module criterion does not require that the coordinate ring be reduced.
-/
namespace Erdos1083.ProjectionCone
open scoped BigOperators
open MvPolynomial

section PowerReduction
variable {R E σ : Type*} [CommRing R] [CommRing E] [Algebra R E] [Fintype σ]

/-- A collection of relations reducing each pure power to terms of *strictly smaller total
degree* gives module finiteness, without a Gröbner basis or any bound on mixed powers. -/
theorem fg_adjoin_of_power_reductions (z : σ → E) (d : σ → ℕ)
    (red : ∀ i, ∃ q : MvPolynomial σ R, q.totalDegree < d i ∧ aeval z q = z i ^ d i) :
    (Algebra.adjoin R (Set.range z)).toSubmodule.FG := by
  classical
  let mon (e : σ → ℕ) := ∏ i, z i ^ e i
  let G (a : (i : σ) → Fin (d i)) := mon (fun i ↦ a i)
  let M := Submodule.span R (Set.range G)
  have hmon (e : σ → ℕ) : mon e ∈ M := by
    generalize he : ∑ i, e i = n
    induction n using Nat.strong_induction_on generalizing e with
    | h n ih =>
      by_cases h : ∀ i, e i < d i
      · exact Submodule.subset_span ⟨fun i ↦ ⟨e i, h i⟩, rfl⟩
      push Not at h
      obtain ⟨i, hi⟩ := h
      let δ := fun j ↦ if i = j then d i else 0
      let e' := fun j ↦ e j - δ j
      have hd j : δ j ≤ e j := by
        by_cases h : i=j
        · subst j; simpa [δ] using hi
        · simp [δ, h]
      have ha j : e' j + δ j = e j := Nat.sub_add_cancel (hd j)
      have hds : ∑ j, δ j = d i := by simp [δ]
      have htot : (∑ j, e' j) + d i = n := by
        rw [← hds, ← Finset.sum_add_distrib]; simpa only [ha] using he
      have hδ : mon δ = z i ^ d i := by
        simp only [mon, δ]; simp
      have hm : mon e = mon δ * mon e' := by
        rw [mul_comm]; change _ = (∏ j, z j ^ e' j) * ∏ j, z j ^ δ j
        rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl
        intro j _; rw [← pow_add, ha]
      obtain ⟨q, hdeg, hq⟩ := red i
      rw [hm, hδ, ← hq, aeval_def, eval₂_eq', Finset.sum_mul]
      apply M.sum_mem; intro m hm'
      have hmd : m.degree < d i := (le_totalDegree hm').trans_lt hdeg
      have hlow : mon (fun j ↦ m j + e' j) ∈ M := by
        apply ih _ _ _ rfl
        rw [Finset.sum_add_distrib, ← Finsupp.degree_eq_sum]; omega
      simpa only [mon, pow_add, Finset.prod_mul_distrib, Algebra.smul_def, mul_assoc] using
        (M.smul_mem (q.coeff m) hlow)
  have hM : (Algebra.adjoin R (Set.range z)).toSubmodule = M := by
    apply le_antisymm
    · intro b hb
      obtain ⟨p, rfl⟩ : ∃ p : MvPolynomial σ R, aeval z p = b :=
        (Algebra.adjoin_range_eq_range_aeval R z).le hb
      rw [aeval_def, eval₂_eq']; apply M.sum_mem; intro m _
      simpa [Algebra.smul_def,mon] using M.smul_mem (p.coeff m) (hmon m)
    · apply Submodule.span_le.mpr; rintro _ ⟨a, rfl⟩
      change (∏ i, z i ^ (a i : ℕ)) ∈ Algebra.adjoin R (Set.range z)
      apply Subalgebra.prod_mem; intro i _
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  rw [hM]
  exact Submodule.fg_span (Set.finite_range G)

end PowerReduction
section FiniteProjection
variable {K A B Ω σ τ : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Fintype σ] [Fintype τ]

/-- Linear form in ambient projective coordinates. -/
noncomputable def lin (c : σ → K) : MvPolynomial σ K := ∑ i, C (c i) * X i

@[simp] lemma aeval_lin (z : σ → B) (c : σ → K) : aeval z (lin c) = ∑ i, c i • z i := by
  simp [lin, Algebra.smul_def]

@[simp] lemma coneMap_lin (z : σ → B) (c : σ → K) :
    coneMap K z (lin c) = Polynomial.C (∑ i, c i • z i) * Polynomial.X := by
  simp [coneMap,lin,Algebra.smul_def, Finset.sum_mul, Polynomial.algebraMap_apply, mul_assoc]

omit [Fintype σ] in
/-- The cone ideal is functorial under scalar multiplication and homomorphic image. -/
theorem ker_coneMap_le_scaled (x : σ → A) (φ : A →ₐ[K] B) (u : B) :
    RingHom.ker (coneMap K x).toRingHom ≤
      RingHom.ker (coneMap K fun i ↦ u * φ (x i)).toRingHom := by
  let F := Polynomial.aevalTower (Polynomial.CAlgHom.comp φ) (Polynomial.C u * Polynomial.X)
  have he : F.comp (coneMap K x) = coneMap K (fun i ↦ u * φ (x i)) := by
    ext i
    rw [AlgHom.comp_apply, coneMap_X, coneMap_X, map_mul]
    simp only [F, Polynomial.aevalTower_C, Polynomial.aevalTower_X, AlgHom.comp_apply,
      Polynomial.CAlgHom_apply, map_mul]
    ac_rfl
  intro p hp
  change coneMap K (fun i ↦ u * φ (x i)) p = 0
  rw [← he, AlgHom.comp_apply, show coneMap K x p = 0 from hp, map_zero]

/-- If the linear forms have no common nonzero zero on the homogeneous cone, then the
projection by these specific forms makes any tuple `z` on the cone module-finite over
any base subalgebra containing its projected coordinates. -/
theorem fg_of_no_center (x : σ → A) (c : τ → σ → K) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω]
    (hnc : ∀ w : σ → Ω, w ∈ zeroLocus Ω (RingHom.ker (coneMap K x).toRingHom) →
      (∀ j, (∑ i, c j i • w i) = 0) → w = 0)
    (z : σ → B) (hz : RingHom.ker (coneMap K x).toRingHom ≤ RingHom.ker (coneMap K z).toRingHom)
    (S : Subalgebra K B) (hs : ∀ j, (∑ i, c j i • z i) ∈ S) :
    (Algebra.adjoin S (Set.range z)).toSubmodule.FG := by
  classical
  let I := RingHom.ker (coneMap K x).toRingHom
  let L := Ideal.span (Set.range fun j ↦ lin (c j))
  let J := I ⊔ L
  have hrad (i : σ) : X i ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
    intro w hw
    have h : w = 0 := hnc w (zeroLocus_anti_mono (show I ≤ J from le_sup_left) hw) fun j ↦ by
      simpa only [aeval_lin] using hw (lin (c j))
        ((show L ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_range_self j)))
    simp [h]
  choose m hm using fun i ↦ Ideal.mem_radical_iff.mp (hrad i)
  apply fg_adjoin_of_power_reductions z (fun i ↦ m i + 1)
  intro i
  have hp : (X i)^(m i + 1) ∈ J := by rw [pow_succ']; exact J.mul_mem_left _ (hm i)
  obtain ⟨f, hf, g, hg, he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp hg
  let s (j : τ) : S := ⟨∑ k, c j k • z k, hs j⟩
  let P (j : τ) := MvPolynomial.map (algebraMap K S) (homogeneousComponent (m i) (a j))
  refine ⟨∑ j, C (s j) * P j, Nat.lt_succ_of_le (totalDegree_finsetSum_le fun j _ ↦ ?_), ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact ((homogeneousComponent_isHomogeneous (m i) (a j)).map _).totalDegree_le
  · have hlin : ∀ j, coneMap K z (a j * lin (c j)) =
        (Polynomial.C (∑ l, c j l • z l) * coneMap K z (a j)) * Polynomial.X := fun j ↦ by
      rw [map_mul, coneMap_lin]; ac_rfl
    have hP j : aeval z (P j) = aeval z (homogeneousComponent (m i) (a j)) := by
      simp only [P, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K S B]
    have he' : (coneMap K z) (f + ∑ j, a j * lin (c j)) = coneMap K z (X i ^ (m i+1)) :=
      congrArg _ (by simpa only [smul_eq_mul, ← ha] using he)
    have h0 : coneMap K z f = 0 := hz hf
    have hxp : coneMap K z (X i ^ (m i + 1)) =
          Polynomial.C (z i ^ (m i+1)) * Polynomial.X ^ (m i+1) := by
      rw [map_pow, coneMap_X, mul_pow, map_pow]
    rw [map_add, h0, zero_add, map_sum, hxp] at he'
    simp only [hlin] at he' 
    have hh := congrArg (fun p : Polynomial B ↦ p.coeff (m i + 1)) he'
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
      coeff_coneMap, Polynomial.coeff_X_pow, if_true, mul_one] at hh
    simp only [map_sum, map_mul, aeval_C, hP]
    exact hh

/-- Center-avoidance form for an affine tuple. On any chart containing `u` and its
scaled projected coordinates, all scaled original coordinates are integral. Coefficients
of the projection need not be generic or be a basis. -/
theorem scaled_integral_of_no_infinite_center (x : σ → A) (c : τ → σ → K) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω]
    (hnc : ∀ w : σ → Ω, IsAtInfinity (K:=K) x w →
      (∀ j, (∑ i, c j i • w i) = 0) → w = 0)
    (φ : A →ₐ[K] B) (u : B) (S : Subalgebra K B) (hu : u ∈ S)
    (hs : ∀ j, u * (∑ i, c j i • φ (x i)) ∈ S) (i : σ) : IsIntegral S (u * φ (x i)) := by
  classical
  let cc (j : Option τ) (l : Option σ) : K :=
    j.elim (l.elim 1 (fun _ ↦ 0)) (fun j ↦ l.elim 0 (c j))
  let x' := fun l : Option σ ↦ l.elim (1:A) x
  let z := fun l : Option σ ↦ u * φ (x' l)
  have hnull : ∀ w : Option σ → Ω, w ∈ zeroLocus Ω (RingHom.ker (coneMap K x').toRingHom) →
      (∀ j, (∑ k, cc j k • w k) = 0) → w = 0 := by
    intro w hw hj
    have h0 : w none = 0 := by simpa [cc, Fintype.sum_option] using hj none
    let v := fun l : σ ↦ w (some l)
    have he : w = fun o : Option σ ↦ o.elim 0 v := by
      funext o; cases o with
      | none => exact h0
      | some _ => rfl
    have hinfty : IsAtInfinity (K:=K) x v := by
      change (fun o : Option σ ↦ o.elim 0 v) ∈ _
      rw [← he]; exact hw
    have hv := hnc v hinfty (fun j ↦ by simpa [cc, Fintype.sum_option, v] using hj (some j))
    ext o; cases o with
    | none => exact h0
    | some j => exact congrFun hv j
  have hmem : ∀ j, (∑ k, cc j k • z k) ∈ S := by
    intro j; cases j with
    | none => simpa [cc,z,x', Fintype.sum_option] using hu
    | some j =>
      simpa [cc,z,x', Fintype.sum_option, Finset.mul_sum, Algebra.smul_def, mul_left_comm] using hs j
  have hfg := fg_of_no_center x' cc Ω hnull z (ker_coneMap_le_scaled x' φ u) S hmem
  exact IsIntegral.of_mem_of_fg _ hfg _ (Algebra.subset_adjoin (Set.mem_range_self (some i)))

omit [Fintype τ] [IsAlgClosed Ω] in
/-- Scalar multiples of a point at infinity are still points at infinity. In particular
one can require a specified nonzero coordinate to be normalized to 1 when testing centers. -/
theorem IsAtInfinity.scale {x : σ → A} {w : σ → Ω} (hw : IsAtInfinity (K:=K) x w) (r : Ω) :
    IsAtInfinity (K:=K) x (fun i ↦ r * w i) := by
  let a := fun l : Option σ ↦ l.elim (1 : A) x
  let b := fun l : Option σ ↦ l.elim (0 : Ω) w
  let b' := fun l : Option σ ↦ l.elim (0 : Ω) (fun i ↦ r * w i)
  have he : b' = fun l ↦ r * AlgHom.id K Ω (b l) := by funext l; cases l <;> simp [b', b]
  have hker : RingHom.ker (coneMap K a).toRingHom ≤ RingHom.ker (coneMap K b').toRingHom := by
    rw [he]; exact (ker_coneMap_le hw).trans (ker_coneMap_le_scaled b (AlgHom.id K Ω) r)
  have hev : (Polynomial.aevalTower (AlgHom.id K Ω) (1:Ω)).comp (coneMap K b') = aeval b' := by
    ext l; simp
  intro p hp
  change aeval b' p = 0
  rw [← hev, AlgHom.comp_apply, show coneMap K b' p = 0 from hker hp, map_zero]

end FiniteProjection
section BaseChange
variable {K F A A' Ω σ : Type*} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A'] [Algebra F A'] [IsScalarTower K F A']
  [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]

/-- Forgetting some coefficients only enlarges the zero loci of the cone equations. The
coordinate-algebra map `φ` need not be injective. -/
theorem IsAtInfinity.restrictScalars (φ : A →ₐ[K] A') {x : σ → A} {w : σ → Ω}
    (hw : IsAtInfinity (K:=F) (fun i ↦ φ (x i)) w) : IsAtInfinity (K:=K) x w := by
  let a := fun i : Option σ ↦ i.elim (1:A) x
  let a' := fun i : Option σ ↦ i.elim (1:A') (fun j ↦ φ (x j))
  let b := fun i : Option σ ↦ i.elim (0:Ω) w
  let M := MvPolynomial.mapAlgHom (σ := Option σ) (Algebra.ofId K F)
  have he : (Polynomial.mapAlgHom φ).comp (coneMap K a) =
      ((coneMap F a').restrictScalars K).comp M := by
    ext j; cases j <;>
      simp [M, a, a', Polynomial.mapAlgHom]
  intro p hp
  have h0 : coneMap K a p = 0 := hp
  have h1 : coneMap F a' (M p) = 0 := by
    change (((coneMap F a').restrictScalars K).comp M) p = 0
    rw [← he, AlgHom.comp_apply, h0, map_zero]
  have hh : aeval b (M p) = 0 := hw _ h1
  change (MvPolynomial.map (algebraMap K F) p).eval₂ (algebraMap F Ω) b = 0 at hh
  rw [eval₂_map, ← IsScalarTower.algebraMap_eq K F Ω] at hh
  exact hh

end BaseChange

section LowRank
universe v
variable {K F : Type*} {A Ω : Type v} {A' B σ τ : Type*}
  [Field K] [Field F] [Algebra K F] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing A'] [Algebra K A'] [Algebra F A'] [IsScalarTower K F A']
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
  [CommRing B] [Algebra F B] [Fintype σ] [Fintype τ]

/-- A projection over `F` whose center avoids projective tuples of small transcendence
degree over the *constant* field `K` normalizes an affine tuple from a domain `A/K`.
The output holds on every scaled chart after any coefficient extension or specialization. -/
theorem scaled_integral_of_center_trdeg (x : σ → A) (c : τ → σ → F)
    (avoid : ∀ w : σ → Ω, (∃ i, w i = 1) → (∀ j, (∑ i, c j i • w i) = 0) →
      ¬ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) + 1 ≤ Algebra.trdeg K A))
    (φ : A →ₐ[K] A') (ψ : A' →ₐ[F] B) (u : B) (S : Subalgebra F B) (hu : u ∈ S)
    (hs : ∀ j, u * (∑ i, c j i • ψ (φ (x i))) ∈ S) (i : σ) :
    IsIntegral S (u * ψ (φ (x i))) := by
  apply scaled_integral_of_no_infinite_center (fun i ↦ φ (x i)) c Ω _ ψ u S hu hs i
  intro w hw hc
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by contrapose! h; ext j; exact h j
  let r := (w j)⁻¹
  let w' := fun i ↦ r * w i
  have h1 : w' j = 1 := inv_mul_cancel₀ hj
  apply avoid w' ⟨j,h1⟩ _ (atInfinity_trdeg_add_one_le ((hw.scale r).restrictScalars φ) h1)
  intro l; have hh := congrArg (fun z ↦ r * z) (hc l)
  simpa only [Finset.mul_sum, Algebra.smul_def, w', mul_zero, mul_left_comm] using hh

end LowRank
end Erdos1083.ProjectionCone
