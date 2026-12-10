import FormalConjecturesUtil

/-!
# Two graph extensions for the real split form

A null subspace of `E × E` pairs its first coordinates isometrically with its second
coordinates. In dimension `finrank ℝ E - 1` there are two ways to extend this pairing:
after making one orthogonal extension, precompose it with reflection in the source
hyperplane to obtain the other one.
-/

namespace Erdos1083.Split

open Module Submodule
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The split bilinear form on `E × E`, with the second summand negative. -/
def splitForm : LinearMap.BilinForm ℝ (E × E) :=
  (innerₗ E).compl₁₂ (LinearMap.fst ℝ E E) (LinearMap.fst ℝ E E) -
    (innerₗ E).compl₁₂ (LinearMap.snd ℝ E E) (LinearMap.snd ℝ E E)

@[simp] theorem splitForm_apply (p q : E × E) :
    splitForm E p q = ⟪p.1, q.1⟫ - ⟪p.2, q.2⟫ := rfl

/-- Pointwise criterion for split perpendicularity, with the test point in the first slot. -/
theorem mem_splitOrthogonal_iff (V : Submodule ℝ (E × E)) (p : E × E) :
    p ∈ (splitForm E).orthogonal V ↔ ∀ q ∈ V, ⟪p.1, q.1⟫ = ⟪p.2, q.2⟫ := by
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, splitForm_apply, sub_eq_zero,
    real_inner_comm p.1, real_inner_comm p.2]

/-- Being null for the split form is equality of the two coordinate norms. -/
theorem splitForm_self_eq_zero_iff (p : E × E) :
    splitForm E p p = 0 ↔ ‖p.1‖ = ‖p.2‖ := by
  rw [splitForm_apply, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Every vector of the subspace is null for the split form. -/
def IsNull (V : Submodule ℝ (E × E)) : Prop := ∀ p ∈ V, ‖p.1‖ = ‖p.2‖

-- On a null subspace the product (max) norm equals the norm of either coordinate.
private def fstIsometry (V : Submodule ℝ (E × E)) (hV : IsNull V) : V →ₗᵢ[ℝ] E where
  toLinearMap := (LinearMap.fst ℝ E E).domRestrict V
  norm_map' v := by
    change ‖v.val.1‖ = max ‖v.val.1‖ ‖v.val.2‖
    rw [hV v v.property, max_self]

/-- The first projection preserves the dimension of a null subspace. -/
theorem finrank_fst (V : Submodule ℝ (E × E)) (hV : IsNull V) :
    finrank ℝ (V.map (LinearMap.fst ℝ E E)) = finrank ℝ V := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fstIsometry V hV).injective

variable [FiniteDimensional ℝ E]

/-- Without any codimension assumption, a null subspace is contained in the graph
of a full linear isometry. -/
theorem exists_extension (V : Submodule ℝ (E × E)) (hV : IsNull V) :
    ∃ T : E ≃ₗᵢ[ℝ] E, V ≤ T.toLinearMap.graph := by
  let A := fstIsometry V hV
  let B : V →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.snd ℝ E E).domRestrict V
      norm_map' := fun v => by
        change ‖v.val.2‖ = max ‖v.val.1‖ ‖v.val.2‖
        rw [hV v v.property, max_self] }
  -- Use the same vector of V to recover the second coordinate from the first.
  let L := B.comp A.equivRange.symm.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
  intro p hp
  let v : V := ⟨p, hp⟩
  change B v = L.extend (A.equivRange v : E)
  rw [L.extend_apply]
  change B v = B (A.equivRange.symm (A.equivRange v))
  rw [A.equivRange.symm_apply_apply]

private theorem le_reflected_graph (V : Submodule ℝ (E × E)) (T : E ≃ₗᵢ[ℝ] E)
    (hT : V ≤ T.toLinearMap.graph) :
    V ≤ ((V.map (LinearMap.fst ℝ E E)).reflection.trans T).toLinearMap.graph := by
  intro p hp
  have hm : p.1 ∈ V.map (LinearMap.fst ℝ E E) := ⟨p, hp, rfl⟩
  change p.2 = T ((V.map (LinearMap.fst ℝ E E)).reflection p.1)
  rw [reflection_mem_subspace_eq_self hm]
  exact hT hp

private theorem ne_reflected_extension (T : E ≃ₗᵢ[ℝ] E) (K : Submodule ℝ E)
    (hK : finrank ℝ K + 1 = finrank ℝ E) : T ≠ K.reflection.trans T := by
  intro he
  have htop : K = ⊤ := by
    apply top_unique
    intro x _
    apply (reflection_eq_self_iff x).mp
    exact T.injective (congrArg (fun S : E ≃ₗᵢ[ℝ] E => S x) he).symm
  rw [htop, finrank_top] at hK
  omega

-- Two equal-norm vectors whose difference is normal to a hyperplane are either
-- equal or exchanged by its reflection. In the latter case the difference spans the normal.
private theorem eq_or_eq_reflection (K : Submodule ℝ E) (hK : finrank ℝ Kᗮ = 1)
    {x y : E} (hn : ‖x‖ = ‖y‖) (ho : x - y ∈ Kᗮ) : y = x ∨ y = K.reflection x := by
  by_cases h : x = y
  · exact Or.inl h.symm
  · right
    have hs := eq_span_singleton_of_mem_of_finrank_eq_one hK ho (sub_ne_zero.mpr h)
    simpa only [← hs, Submodule.orthogonal_orthogonal] using (reflection_sub hn).symm

/-- A null subspace one dimension short of `E` has exactly two isometric graph extensions.
Every null point in its split orthogonal complement lies on one of the two graphs;
for a null *subspace* in that complement one graph works for the whole subspace. -/
theorem exists_two_extensions (V : Submodule ℝ (E × E)) (hV : IsNull V)
    (hdim : finrank ℝ V + 1 = finrank ℝ E) :
    ∃ T U : E ≃ₗᵢ[ℝ] E, T ≠ U ∧ V ≤ T.toLinearMap.graph ∧ V ≤ U.toLinearMap.graph ∧
      (∀ p ∈ (splitForm E).orthogonal V, ‖p.1‖ = ‖p.2‖ → p.2 = T p.1 ∨ p.2 = U p.1) ∧
      (∀ W : Submodule ℝ (E × E), IsNull W → W ≤ (splitForm E).orthogonal V →
        W ≤ T.toLinearMap.graph ∨ W ≤ U.toLinearMap.graph) ∧
      (∀ S : E ≃ₗᵢ[ℝ] E, V ≤ S.toLinearMap.graph → S = T ∨ S = U) := by
  let K := V.map (LinearMap.fst ℝ E E)
  have hK : finrank ℝ K + 1 = finrank ℝ E := by rwa [finrank_fst V hV]
  obtain ⟨T, hT⟩ := exists_extension V hV
  let U := K.reflection.trans T
  have points (p : E × E) (hp : p ∈ (splitForm E).orthogonal V) (hn : ‖p.1‖ = ‖p.2‖) :
      p.2 = T p.1 ∨ p.2 = U p.1 := by
    -- Pull the target coordinate back along T. Split perpendicularity now says
    -- that the difference of the two source vectors is normal to K.
    have ho : p.1 - T.symm p.2 ∈ Kᗮ := by
      rintro _ ⟨q, hq, rfl⟩
      change ⟪q.1, p.1 - T.symm p.2⟫ = 0
      rw [inner_sub_right, ← T.inner_map_eq_flip, ← (show q.2 = T q.1 from hT hq)]
      exact hp q hq
    have hn' := hn.trans (T.symm.norm_map p.2).symm
    exact (eq_or_eq_reflection K (finrank_add_finrank_orthogonal' hK) hn' ho).imp
      T.symm_apply_eq.mp T.symm_apply_eq.mp
  have subspaces (W : Submodule ℝ (E × E)) (hW : IsNull W)
      (ho : W ≤ (splitForm E).orthogonal V) :
      W ≤ T.toLinearMap.graph ∨ W ≤ U.toLinearMap.graph :=
    AddSubgroupClass.subset_union.mp fun p hp => points p (ho hp) (hW p hp)
  refine ⟨T, U, ne_reflected_extension T K hK, hT, le_reflected_graph V T hT,
    points, subspaces, ?_⟩
  intro S hS
  have hn : IsNull S.toLinearMap.graph := by
    intro p hp
    rw [(show p.2 = S p.1 from hp), S.norm_map]
  have ho : S.toLinearMap.graph ≤ (splitForm E).orthogonal V := by
    intro p hp q hq
    rw [splitForm_apply, (show q.2 = S q.1 from hS hq), (show p.2 = S p.1 from hp),
      S.inner_map_map, sub_self]
  have heq (R : E ≃ₗᵢ[ℝ] E) (hle : S.toLinearMap.graph ≤ R.toLinearMap.graph) : S = R := by
    ext x
    exact hle (show (x, S x) ∈ S.toLinearMap.graph from rfl)
  exact (subspaces _ hn ho).imp (heq T) (heq U)

end

end Erdos1083.Split
