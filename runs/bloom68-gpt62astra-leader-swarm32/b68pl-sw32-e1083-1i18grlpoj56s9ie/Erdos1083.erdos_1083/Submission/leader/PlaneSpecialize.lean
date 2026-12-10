import Submission.WittPivot
import Submission.NullOrthogonality

/-! # Specialization of a generic complex null plane to an actual Euclidean motion -/

namespace Erdos1083.WittPivot.Plane

open MvPolynomial

section Specialize

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

private noncomputable def xVars : ι → MvPolynomial (ι ⊕ ι) k := fun i => X (.inl i)
private noncomputable def yVars : ι → MvPolynomial (ι ⊕ ι) k := fun i => X (.inr i)

/-- The affine-linear polynomials of a Witt plane in paired coordinate variables. -/
noncomputable def equation (W : Plane k ι) (j : ι) : MvPolynomial (ι ⊕ ι) k :=
  let x := xVars (k := k) (ι := ι)
  let y := yVars (k := k) (ι := ι)
  W.s.piecewise (x - y) (x + y) j - (C (W.b j) + ∑ i, W.s.piecewise (x + y) (x - y) i * C (W.U i j))

/-- Vanishing of the coordinate polynomials is exactly membership in the plane. -/
theorem eqn_aeval {F : Type*} [Field F] [Algebra k F] (W : Plane k ι) (x y : ι → F) (j : ι) :
    aeval (Sum.elim x y) (W.equation j) =
    W.q x y j - (algebraMap k F (W.b j) + ∑ i, W.p x y i * algebraMap k F (W.U i j)) := by
  classical
  have h₁ (i : ι) : aeval (Sum.elim x y) (W.s.piecewise (xVars + yVars) (xVars - yVars) i : MvPolynomial _ k) = W.p x y i := by
    by_cases hi : i ∈ W.s <;> simp [Finset.piecewise, hi, p, xVars, yVars]
  have h₂ (i : ι) : aeval (Sum.elim x y) (W.s.piecewise (xVars - yVars) (xVars + yVars) i : MvPolynomial _ k) = W.q x y i := by
    by_cases hi : i ∈ W.s <;> simp [Finset.piecewise, hi, q, xVars, yVars]
  simp only [equation, map_sum, map_add, map_mul, map_sub, aeval_C, h₁, h₂]

theorem rel_iff_common_zero {F : Type*} [Field F] [Algebra k F] (W : Plane k ι) (x y : ι → F) :
    W.Rel x y ↔ ∀ j, aeval (Sum.elim x y) (W.equation j) = 0 := by
  simp only [Rel, eqn_aeval, sub_eq_zero]

/-- No nonsingularity or real-density hypothesis: membership in the plane
passes to any specialization whose vanishing ideal contains the generic one. -/
theorem specialize {F E : Type*} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (W : Plane k ι) {x y : ι → F} {v w : ι → E} (h : W.Rel x y)
    (hs : RingHom.ker (aeval (R := k) (Sum.elim x y)).toRingHom ≤
      RingHom.ker (aeval (R := k) (Sum.elim v w)).toRingHom) : W.Rel v w :=
  (W.rel_iff_common_zero _ _).mpr fun j => hs ((W.rel_iff_common_zero _ _).mp h j)

end Specialize

end Erdos1083.WittPivot.Plane

namespace Erdos1083.NullPairs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A (possibly infinite or degenerate) family of source-target pairs lies on the
    graph of one real affine isometry whenever all its segments preserve lengths. -/
theorem exists_motion {A : Set (V × V)} (h : ∀ x ∈ A, ∀ y ∈ A, EqualDist x y) :
    ∃ g : V ≃ᵃⁱ[ℝ] V, ∀ p ∈ A, g p.1 = p.2 := by
  classical
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let S := vectorSpan ℝ A
    have hS := vectorSpan_le_orthogonal h
    have hnorm (z : S) : ‖z.val.1‖ = ‖z.val.2‖ := by
      have hz := LinearMap.BilinForm.mem_orthogonal_iff.mp (hS z.property) z.val z.property
      simpa only [splitForm_apply, real_inner_self_eq_norm_sq, sub_eq_zero,
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hz
    let f := (LinearMap.fst ℝ V V).domRestrict S
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      change z.val.1 = 0 at hz
      apply Subtype.ext
      apply Prod.ext
      · exact hz
      · apply norm_eq_zero.mp
        simp [← hnorm, hz]
    let e := LinearEquiv.ofInjective f hf
    let L : f.range →ₗ[ℝ] V := ((LinearMap.snd ℝ V V).domRestrict S).comp e.symm.toLinearMap
    let T : f.range →ₗᵢ[ℝ] V := { L with
      norm_map' := by
        intro u
        change ‖(e.symm u).val.2‖ = ‖u.val‖
        rw [← hnorm]
        exact congrArg norm (LinearEquiv.ofInjective_symm_apply f u) }
    let Q := T.extend.toLinearIsometryEquiv rfl
    have hQ (z : S) : Q z.val.1 = z.val.2 := by
      change T.extend (e z).val = z.val.2
      rw [LinearIsometry.extend_apply]
      change (e.symm (e z)).val.2 = z.val.2
      rw [e.symm_apply_apply]
    refine ⟨(AffineIsometryEquiv.constVAdd ℝ V (-a.1)).trans
      (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V a.2)), ?_⟩
    intro p hp
    change a.2 + Q (-a.1 + p.1) = p.2
    rw [neg_add_eq_sub]
    have he := hQ ⟨p - a, vsub_mem_vectorSpan ℝ hp ha⟩
    change Q (p.1-a.1) = p.2 - a.2 at he
    rw [he]; abel
  · exact ⟨AffineIsometryEquiv.refl ℝ V, fun p hp => (hn ⟨p,hp⟩).elim⟩

end Erdos1083.NullPairs

namespace Erdos1083.WittPivot.Plane

open NullPairs

variable {k ι : Type*} [Field k] [CharZero k] [Algebra k ℂ] [Fintype ι] [DecidableEq ι]

/-- The complex representative of a real Euclidean label. -/
noncomputable def realTuple (v : EuclideanSpace ℝ ι) : ι → ℂ := fun i => v i

/-- Two actual real labels on the same complex plane have equal lengths in the original metric. -/
theorem equalDist (W : Plane k ι) {p p' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (h : W.Rel (realTuple p.1) (realTuple p.2)) (h' : W.Rel (realTuple p'.1) (realTuple p'.2)) :
    EqualDist p p' := by
  have he := W.eq_sum_sq h h'
  have hs : ∑ j, (p.1 j - p'.1 j)^2 = ∑ j, (p.2 j - p'.2 j)^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs] using hs

/-- All actual real labels on the same maximal tangent-null component are
    matched simultaneously by one real Euclidean motion, even if they all lie
    in a non-Zariski-dense subset of its singular locus. -/
theorem exists_real_motion (W : Plane k ι) {A : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hA : ∀ p ∈ A, W.Rel (realTuple p.1) (realTuple p.2)) :
    ∃ g : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] EuclideanSpace ℝ ι, ∀ p ∈ A, g p.1 = p.2 :=
  exists_motion fun _ hp _ hq => W.equalDist (hA _ hp) (hA _ hq)

/-- When the common component contains the origin, all its real angular labels
    are matched by one *linear* orthogonal map. -/
theorem exists_real_orthogonal (W : Plane k ι) (h₀ : W.Rel (0 : ι → ℂ) 0)
    {A : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hA : ∀ p ∈ A, W.Rel (realTuple p.1) (realTuple p.2)) :
    ∃ Q : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, ∀ p ∈ A, Q p.1 = p.2 := by
  have hR : ∀ p ∈ insert 0 A, W.Rel (realTuple p.1) (realTuple p.2) := by
    intro p hp
    rcases hp with rfl | hp
    · change W.Rel (realTuple (0 : EuclideanSpace ℝ ι)) (realTuple 0)
      have e : realTuple (0 : EuclideanSpace ℝ ι) = 0 := funext fun i => by simp [realTuple]
      rw [e]; exact h₀
    · exact hA _ hp
  obtain ⟨g,hg⟩ := W.exists_real_motion hR
  have hg0 : g 0 = 0 := hg 0 (Set.mem_insert _ _)
  refine ⟨g.linearIsometryEquiv, fun p hp => ?_⟩
  have h := g.map_vsub p.1 0
  simpa only [vsub_eq_sub, hg0, sub_zero, hg p (Set.mem_insert_of_mem _ hp)] using h

end Erdos1083.WittPivot.Plane
