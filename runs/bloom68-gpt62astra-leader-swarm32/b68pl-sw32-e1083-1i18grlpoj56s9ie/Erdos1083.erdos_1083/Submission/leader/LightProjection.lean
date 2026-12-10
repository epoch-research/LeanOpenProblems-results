import Submission.FiniteProjection
import Submission.SimultaneousNormalization

/-!
# Compression of a prescribed finite projection to a basis of light linear parameters

The center-avoidance argument supplies integrality over *all* visible coordinates. We apply
linear Noether normalization to the visible coordinates only, composing the two all-chart
integrality statements. This retains the sharp degree of a finite projection and produces
pure light linear forms, not forms involving hidden coordinates.
-/

namespace Erdos1083.LightProjection
open scoped BigOperators
open MvPolynomial LinearNormalization NormField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Coordinate-ring version of `NormField.FiniteProjection` permitting arbitrary indexing
of the given generators, and exposing the parameters as a separate finite tuple. -/
structure Parameters {σ ι : Type*} (x : σ → L) (b : ι → L) : Prop where
  basis : IsTranscendenceBasis F b
  finite : FiniteDimensional (base F b) L
  scaled : ∀ (u : L) i, IsIntegral (scaledAdjoin (K:=F) u b) (u * x i)

variable {σ : Type*} {d r : ℕ}

/-- Starting with a finite prescribed projection, compress its coordinates to purely light
linear parameters without changing the scaled integrality of any original generator. -/
theorem exists_light_projection [Infinite F] [Finite σ] (x : σ → L) (vis : Fin d → L)
    (hx : base F x = ⊤)
    (hproj : ∀ (u : L) (S : Subalgebra F L), u ∈ S → (∀ j, u * vis j ∈ S) →
      ∀ i, IsIntegral S (u * x i)) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → F, Parameters (F:=F) x (linParam c vis) := by
  classical
  obtain ⟨r, hr, c, hli, hscale⟩ := exists_scaled_normalization (K:=F) vis
  let b := linParam c vis
  have hscaled (u : L) (i : σ) : IsIntegral (scaledAdjoin (K:=F) u b) (u * x i) := by
    let S := scaledAdjoin (K:=F) u b
    let T := integralClosure S L
    have hu : u ∈ S := Algebra.subset_adjoin (Set.mem_insert u _)
    have hU : u ∈ T.restrictScalars F := isIntegral_algebraMap (x := (⟨u,hu⟩ : S))
    have hV (j) : u * vis j ∈ T.restrictScalars F := hscale (AlgHom.id F L) u j
    have ht : IsIntegral (integralClosure S L) (u * x i) := hproj u _ hU hV i
    exact isIntegral_trans (R:=S) (A:=integralClosure S L) _ ht
  let B := base F b
  have hfin : FiniteDimensional B L := by
    apply finiteDimensional_of_generators F x hx
    let S := scaledAdjoin (K:=F) (1 : L) b
    have hSB : S ≤ B.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact one_mem _
      · change 1 * b j ∈ base F b
        rw [one_mul]
        exact IntermediateField.subset_adjoin F _ (Set.mem_range_self j)
    intro i
    have hi : IsIntegral S (x i) := by simpa only [one_mul] using hscaled 1 i
    exact hi.map_of_comp_eq (T:=B) (Subalgebra.inclusion hSB) (RingHom.id _) rfl
  exact ⟨r, hr, c, transcendenceBasis F b hli, hfin, hscaled⟩

/-- Ordinary finite projection by a composition of the two light matrices, exactly in the
format required by `FiniteProjection.quotient_hilbert_upper`. -/
lemma exists_light_finiteProjection [Infinite F] {m : ℕ} (x : Fin m → L) (p : Fin d → Fin m → F)
    (hx : base F x = ⊤)
    (hproj : ∀ (u : L) (S : Subalgebra F L), u ∈ S →
      (∀ j, u * linParam p x j ∈ S) → ∀ i, IsIntegral S (u * x i)) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → F,
      NormField.FiniteProjection (fun j i ↦ ∑ k, c j k * p k i) x := by
  obtain ⟨r, hr, c, h⟩ := exists_light_projection x (linParam p x) hx hproj
  have he : linParam c (linParam p x) = linParam (fun j i ↦ ∑ k, c j k * p k i) x := by
    ext j
    simp only [linParam, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [he] at h
  exact ⟨r, hr, c, h.basis, h.finite, h.scaled⟩

/-- Arbitrarily reindexing the coordinates does not change a set of parameters. -/
lemma Parameters.comp {ι τ : Type*} {x : σ → L} {b : ι → L} (h : Parameters (F:=F) x b)
    (f : τ → σ) : Parameters (F:=F) (x ∘ f) b :=
  ⟨h.basis, h.finite, fun u i ↦ h.scaled u (f i)⟩

/-- The number of light parameters is the actual field dimension (no constant-field
assumption in this equality). -/
lemma Parameters.dimension {x : σ → L} {b : Fin r → L} (h : Parameters (F:=F) x b) :
    (Algebra.trdeg F L).toNat = r := by
  have hd := h.basis.lift_cardinalMk_eq_trdeg
  simpa using (congrArg Cardinal.toNat hd).symm

/-- Linear polynomials only in the light (left) variables of the split chart. -/
noncomputable def light {τ : Type*} (c : Fin r → Fin d → F) (j : Fin r) :
    MvPolynomial (Fin d ⊕ τ) F := ∑ i, C (c j i) * X (.inl i)

@[simp] lemma aeval_light {τ : Type*} (x : Fin d ⊕ τ → L) (c : Fin r → Fin d → F) (j : Fin r) :
    aeval x (light c j) = linParam c (x ∘ .inl) j := by simp [light, linParam, Algebra.smul_def]

/-- Under any power-coordinate lift acting identically on the light variables, the light
polynomials still have ordinary degree at most one. -/
lemma totalDegree_light_lift {τ μ : Type*} (iLight : Fin d → μ)
    (κ : MvPolynomial (Fin d ⊕ τ) F →ₐ[F] MvPolynomial μ F)
    (hk : ∀ j, κ (X (.inl j)) = X (iLight j)) (c : Fin r → Fin d → F) (j : Fin r) :
    (κ (light c j)).totalDegree ≤ 1 := by
  rw [light, map_sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [map_mul, hk, algHom_C]
  exact (totalDegree_mul _ _).trans (by simp)

section Chart
variable {τ : Type*} [Fintype τ]

/-- Original physical coordinates as functions of the visible (`t`) and hidden (`y`)
variables: `a=y+c`, `b=t+M(y+c)`. The shift can be zero or a generic off-branch shift. -/
noncomputable def intrinsic {B : Type*} [CommRing B] [Algebra F B]
    (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → B) : Fin d ⊕ τ → B :=
  Sum.elim (fun j ↦ x (.inl j) + ∑ i, M j i • (x (.inr i) + algebraMap F B (c i)))
    (fun i ↦ x (.inr i) + algebraMap F B (c i))

/-- Pullback of a polynomial from intrinsic coordinates to the shifted chart. -/
noncomputable def shear (M : Fin d → τ → F) (c : τ → F) :
    MvPolynomial (Fin d ⊕ τ) F →ₐ[F] MvPolynomial (Fin d ⊕ τ) F := aeval (intrinsic M c X)

lemma eval_shear (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → L)
    (p : MvPolynomial (Fin d ⊕ τ) F) : aeval x (shear M c p) = aeval (intrinsic M c x) p := by
  have he : (aeval x : MvPolynomial (Fin d ⊕ τ) F →ₐ[F] L).comp (shear M c) =
      aeval (intrinsic M c x) := by
    rw [shear, comp_aeval]
    congr 1
    funext j
    cases j <;> simp [intrinsic]
  exact DFunLike.congr_fun he p

/-- The visible projection matrix on the *intrinsic* coordinates, with coefficient order
`[I | -M]`. -/
noncomputable def rows (M : Fin d → τ → F) (j : Fin d) : Fin d ⊕ τ → F :=
  Sum.elim (fun k ↦ if k = j then 1 else 0) (fun i ↦ - M j i)

lemma apply_rows (M : Fin d → τ → F) (x : Fin d ⊕ τ → L) (j : Fin d) :
    ∑ i, rows M j i • x i = x (.inl j) - ∑ i, M j i • x (.inr i) := by
  simp only [Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma apply_rows_intrinsic (M : Fin d → τ → F) (c : τ → F) (x : Fin d ⊕ τ → L) (j : Fin d) :
    ∑ i, rows M j i • intrinsic M c x i = x (.inl j) := by
  rw [apply_rows]; simp [intrinsic]

end Chart
section FixedLocus
universe v
variable {k F Ω τ : Type v} [Field k] [Field F] [Infinite F] [Algebra k F]
  [Field Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosed Ω] [Fintype τ]

/-- Function-field version accepting vanishing of the descended intrinsic ideal directly. -/
theorem exists_chart_parameters_of_eval {L : Type*} [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (M : Fin d → τ → F) (c : τ → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ τ) k)) [J.IsPrime]
    (x : Fin d ⊕ τ → L) (hx : base F x = ⊤)
    (hker : ∀ f ∈ J, aeval (intrinsic M c x) f = 0)
    (avoid : ∀ w : Fin d ⊕ τ → Ω, (∃ i, w i = 1) →
      (∀ j, w (.inl j) = ∑ i, M j i • w (.inr i)) →
      ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤
        Algebra.trdeg k (MvPolynomial (Fin d ⊕ τ) k ⧸ J))) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      Parameters (F:=F) x (fun j ↦ aeval x (light b j)) := by
  let q := quotCoord k J
  let z := intrinsic M c x
  let φ := Ideal.Quotient.liftₐ J (aeval z) hker
  have hφ (i) : φ (q i) = z i := by
    change aeval z (X i : MvPolynomial _ k) = _
    exact aeval_X ..
  have hav (w : Fin d ⊕ τ → Ω) (hw : ∃ i, w i = 1) (hr : ∀ j, (∑ i, rows M j i • w i) = 0) :=
    avoid w hw fun j ↦ sub_eq_zero.mp ((apply_rows M w j).symm.trans (hr j))
  have hproj (u : L) (S : Subalgebra F L) (hu : u ∈ S)
      (hs : ∀ j, u * (x ∘ Sum.inl) j ∈ S) (i : Fin d ⊕ τ) : IsIntegral S (u * x i) := by
    have hv (j) : u * (∑ l, rows M j l • (AlgHom.id F L) (φ (q l))) ∈ S := by
      simpa only [AlgHom.id_apply, hφ, z, apply_rows_intrinsic, Function.comp_apply] using hs j
    cases i with
    | inl j => exact isIntegral_algebraMap (x:= (⟨_, hs j⟩ : S))
    | inr i =>
      have hh : IsIntegral S (u * (x (.inr i) + algebraMap F L (c i))) := by
        simpa only [AlgHom.id_apply, hφ, z, intrinsic, Sum.elim_inr] using
          ProjectionCone.scaled_integral_of_center_trdeg q (rows M) hav φ (AlgHom.id F L)
            u S hu hv (.inr i)
      have hC : u * algebraMap F L (c i) ∈ S := S.mul_mem hu (S.algebraMap_mem _)
      have hval := hh.sub (isIntegral_algebraMap (x := (⟨_, hC⟩ : S)))
      change IsIntegral S (u * (x (.inr i) + algebraMap F L (c i)) - u * algebraMap F L (c i)) at hval
      simpa only [mul_add, add_sub_cancel_right] using hval
  obtain ⟨r, hr, b, hp⟩ := exists_light_projection x (x ∘ Sum.inl) hx hproj
  exact ⟨r, hr, b, by simpa only [aeval_light] using hp⟩


/-- A directly usable stationary-component theorem. A physical `k`-ideal cuts out
intrinsic coordinates; a frame-field prime in the actual shifted chart contains its
pullback. If the prescribed center misses all normalized tuples of sufficiently small
transcendence degree over `k`, then the function field of the chart component has a
scale-respecting normalization by *linear combinations of the visible chart variables*.
This also allows higher-codimension specializations of the original physical component. -/
theorem exists_chart_parameters (M : Fin d → τ → F) (c : τ → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ τ) k)) [J.IsPrime]
    (P : Ideal (MvPolynomial (Fin d ⊕ τ) F)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k F))).map (shear M c) ≤ P)
    (avoid : ∀ w : Fin d ⊕ τ → Ω, (∃ i, w i = 1) →
      (∀ j, w (.inl j) = ∑ i, M j i • w (.inr i)) →
      ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤
        Algebra.trdeg k (MvPolynomial (Fin d ⊕ τ) k ⧸ J))) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      Parameters (F:=F) (fracCoord F P) fun j ↦ aeval (fracCoord F P) (light b j) := by
  apply exists_chart_parameters_of_eval M c J _ (fracCoord_gen F P) _ avoid
  intro f hf
  have hh := (fracCoord_eval_eq_zero F P _).mpr
    (hJ (Ideal.mem_map_of_mem (shear M c) (Ideal.mem_map_of_mem (MvPolynomial.map _) hf)))
  rw [eval_shear, aeval_map_algebraMap] at hh
  exact hh

end FixedLocus
end Erdos1083.LightProjection
